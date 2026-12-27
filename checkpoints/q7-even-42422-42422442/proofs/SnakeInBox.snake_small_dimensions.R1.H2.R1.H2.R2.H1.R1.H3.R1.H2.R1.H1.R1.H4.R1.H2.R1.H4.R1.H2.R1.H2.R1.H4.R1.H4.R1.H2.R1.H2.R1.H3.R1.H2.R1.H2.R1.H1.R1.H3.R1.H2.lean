import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s36948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 7674737329858134196246) (lf 57349)) (node (lf 6715398561535624495238) (lf 6715389541134645952528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912455614601) (lf 9298275998224501112872) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 9150593972437638709312) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 22541129293831) (lf 3383707) (lf 7674728341350577111096) (lf 22541129293831)) (node (lf 96218744414351) (lf 9150539902853831098384) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 8265105209906579554348) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 139654620758136) (lf 1974385) (lf 1974385))) (node (node (lf 1225023080250851340) (lf 1008900885470511148) (lf 134155988795496) (lf 1225023080250851340)) (node (lf 3825655847) (lf 8264961087021922041886) (lf 3825655847) (lf 3825655847)) (node (lf 1728715) (lf 9150593962542034059310) (lf 1728715) (lf 1728715)) (node (lf 69827109511223) (lf 9002893888271801679880) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1220745) (lf 1135019267223158860) (lf 1220745) (lf 1220745)) (node (lf 450591) (lf 9150359772062875484200) (lf 450591) (lf 450591)) (node (lf 7315726437) (lf 9298023804341949300790) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 135249326424076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3178833) (lf 8707610890496253411364) (lf 1597579)) (node (lf 10920940896786378440740) (lf 9371729694952907980816) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15772246155) (lf 7822230229749414133804) (lf 15772246155) (lf 15772246155)) (node (lf 1071986469458493610) (lf 139651399532616) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 110512261177481) (lf 1008895936393117712) (lf 1507384) (lf 110512261177481)) (node (lf 16174653609) (lf 92369580261406) (lf 16174653609) (lf 16174653609)) (node (lf 14430134419) (lf 9297969756748374245422) (lf 14430134419) (lf 14430134419)) (node (lf 16175177937) (lf 9150666047623862812768) (lf 16175177937) (lf 16175177937))) (node (node (lf 14026940553) (lf 1080971124630487086) (lf 14026940553) (lf 14026940553)) (node (lf 1107986125593821334) (lf 8855337962174994251806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353237) (lf 7379562419573154644020) (lf 16980353237) (lf 16980353237)) (node (lf 140204310323415) (lf 8781713103371979554824) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302673) (lf 16913031292) (lf 1302673) (lf 1302673)) (node (lf 1728707) (lf 7527082322370501181480) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 116560447045686) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 91268994875406) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 8707908128071660404772) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 8855256889685120040976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713566560397) (lf 9371765739143089799212) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 8855392030659290234956) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5167521805) (lf 10940039198) (lf 134153572876356) (lf 5167521805)) (node (lf 12282388627) (lf 7895981169550786134046) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 8265006131814288850990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867061) (lf 76974940848136) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117110136283283) (lf 12215148598) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 138549069316126) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457348688) (lf 8265060178308352278580) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988130267192) (lf 8559955859918876213260) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 55528894341157) (lf 1135039058432458864) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 7379562412976084877352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 9298276005921082507318) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 127552879132686) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3539313) (lf 108862791794726) (lf 4764852231)) (node (lf 12684992677) (lf 9371846788543219826704) (lf 12684992677) (lf 12684992677)) (node (lf 62127843418185) (lf 7822338316140471222316) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 136353669906516) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 25840603766799) (lf 819747502097350696) (lf 129755660517446) (lf 25840603766799)) (node (lf 134702322573477) (lf 9297942726354516951070) (lf 134702322573477) (lf 134702322573477)) (node (lf 999917328870719638) (lf 116559910174766) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641205973) (lf 9002749773083725561864) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671546503) (lf 954870336271843392) (lf 10671546503) (lf 10671546503)) (node (lf 1548467) (lf 9150666011339979096094) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 9150593965840568942644) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 7674674273965792755724) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526040113556504708) (lf 9297870661063897497616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9371864816135868874792) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 9371864829330008408128) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 127553281785876) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 8560226081394077073430) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 7822194185559232315408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 7379481350381815316524) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 9372026958916594040896) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 40134926016521) (lf 878296495001272336) (lf 108863999754296) (lf 40134926016521)) (node (lf 11745468585) (lf 9298167898639304491024) (lf 11745468585) (lf 11745468585)) (node (lf 1080987069898653896) (lf 9150593961442522431532) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510992464) (lf 9298167936022699835476) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 1135001675037114412) (lf 135255768875116) (lf 9731956877)) (node (lf 101717107957927) (lf 9371765731446508404766) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 9298239972726016966702) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672243) (lf 108860778528776) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 19059081228) (lf 14362001475) (lf 19059081228) (lf 19059081228)) (node (lf 1040415) (lf 7084333443002902364200) (lf 1040415) (lf 1040415)) (node (lf 7315693637) (lf 7896107283534492270646) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 130851279847436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3424597) (lf 8560118002699601379364) (lf 1089541)) (node (lf 128104447402149) (lf 7527082309176361648144) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 9150395803058917769260) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930661) (lf 9371954905720602493000) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1006739467) (lf 1116999919636250640) (lf 130854232637496) (lf 1006739467)) (node (lf 12953395345) (lf 8855193846986918133790) (lf 12953395345) (lf 12953395345)) (node (lf 64327135043605) (lf 7527091332868290822190) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 9372063005305799114848) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 864790095440904244) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 112160789856286) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338135) (lf 8265006135112823734324) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968363734) (lf 5460875833932270125068) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1843345) (lf 963886879429279828) (lf 1843345) (lf 1843345)) (node (lf 97926681079912863791333380) (lf 8855247895680004816936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 136351656640566) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 101164599672846) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 129753378816036) (lf 13221601413)) (node (lf 11745452171) (lf 7527136352371890192400) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 7822284272944942678060) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 8855401037858544992332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000834017446539126980612) (lf 954870333990141982) (lf 129755526299716) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 9297933719155262193694) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 9371810776238875213870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187077582258228) (lf 8559928836122088685576) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 117110136283269) (lf 954870335600754742) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639145) (lf 8855392005370522796062) (lf 12416639145) (lf 12416639145)) (node (lf 193520556818512) (lf 117659824472116) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905641238713) (lf 6125057699778824273932) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99517413531813) (lf 6198817656675055681552) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 8265006128515753967656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 109964048269376) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 135249460641806) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3342711) (lf 127554489745446) (lf 9597689991)) (node (lf 15906349229) (lf 8855355968876922372112) (lf 15906349229) (lf 15906349229)) (node (lf 62127843418129) (lf 9298077842039919706156) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735787) (lf 131955757547606) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6420178585566483398790) (lf 954870334661230632) (lf 129756331606096) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 98966650126366) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 136351119769646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 91268592222216) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642887) (lf 13423370312) (lf 14429642887) (lf 14429642887)) (node (lf 12953559221) (lf 9372062969021915398174) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 9298239976024551850036) (lf 1925351) (lf 1925351)) (node (lf 139104597278908) (lf 9002839847275296391180) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 88858040197222780681601030) (lf 6715371526736136437776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 136350717116456) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404841) (lf 131954281152576) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522861) (lf 135249863294996) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 130851950936086) (lf 1335429)) (node (lf 57727112241189) (lf 6641611572038928285712) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 9150368781461153497132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 112163608428616) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205152083120300038) (lf 819734301515366416) (lf 8707800052675719594040) (lf 9740205152083120300038)) (node (lf 12953444521) (lf 9372080975723843518480) (lf 12953444521) (lf 12953444521)) (node (lf 1080987069898621072) (lf 9372026947921477763116) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192107241) (lf 9372026969911710318676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026940559) (lf 819750794189783086) (lf 135256305746036) (lf 14026940559)) (node (lf 100617327796375) (lf 8855301933377975222302) (lf 100617327796375) (lf 100617327796375)) (node (lf 761941) (lf 7379517383576880857140) (lf 761941) (lf 761941)) (node (lf 140204444672215) (lf 114358336749576) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 156136825323532) (lf 15033983072) (lf 156136825323532) (lf 156136825323532)) (node (lf 1581241) (lf 7895990182247599030312) (lf 1581241) (lf 1581241)) (node (lf 6778560549) (lf 9371846809433940754486) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 6125057700878335901710) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 107763145932836) (lf 1409392645)) (node (lf 128104447402121) (lf 9150395787665754980368) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 7379517379178834346028) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 116561923440716) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 878296495940796446) (lf 108864805060676) (lf 11476787339)) (node (lf 864786797510852752) (lf 6420241643651337650206) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 102762974726246480931749908) (lf 8264961095818015064110) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880243) (lf 9372081032898448162936) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 954862087988478004) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 9150503881753393463326) (lf 35737953542185) (lf 35737953542185)) (node (lf 6376054815) (lf 9371810779537410097204) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957162926262) (lf 78074720927756) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 319523) (lf 1080980471888609364) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 7379517376979811090472) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 9298113876334496874550) (lf 7986864231) (lf 7986864231)) (node (lf 3195157) (lf 108861181181966) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 101166210285606) (lf 7231862348606289805445)) (node (lf 1417261) (lf 9150449830861283524624) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 9298023798844391161900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 9371954907919625748556) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 774698310208405636) (lf 1116982328389730334) (lf 9002947965552190685254) (lf 774698310208405636)) (node (lf 1387139475112755220) (lf 7379481342685233922078) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12618104422856248672278) (lf 9371846805035894243374) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641320661) (lf 82472499068936) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10256632915856606773254) (lf 1135007172595253302) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416622761) (lf 8265105202209998159902) (lf 12416622761) (lf 12416622761)) (node (lf 123709958095056) (lf 138550545711156) (lf 123709958095056) (lf 123709958095056)) (node (lf 1121531563521933496) (lf 8707601870102859120652) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99517413499013) (lf 6715326490739862650896) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 109962437656616) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 9298059838636526469184) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 8707601874500905631764) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 1359910) (lf 10134610055)) (node (lf 1433647) (lf 116557896908816) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 123156845821996) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735727) (lf 131956428636256) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 783713206245908614) (lf 878301994438541356) (lf 1704016) (lf 783713206245908614)) (node (lf 134702322458773) (lf 8855247890182446678046) (lf 134702322458773) (lf 134702322458773)) (node (lf 778315) (lf 9150539919346505515054) (lf 778315) (lf 778315)) (node (lf 9298276040563618513076) (lf 91268592222216) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118209782145171) (lf 13690830915) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091061) (lf 7084324435803647606824) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 9372080995515052818484) (lf 1990891) (lf 1990891)) (node (lf 1720444884563640414) (lf 9002893890470824935436) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100617059377319) (lf 92368640737296) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 9150539916047970631720) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803301) (lf 8265096213702441074752) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211577) (lf 91269531746326) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 134150485868566) (lf 1335431)) (node (lf 31338833158153) (lf 95667175669776) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 7084360466799689891884) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 123158724870216) (lf 15906726059) (lf 15906726059))) (node (node (lf 110512261111943) (lf 10939924496) (lf 129754720993336) (lf 110512261111943)) (node (lf 16174817455) (lf 6715371534432717832222) (lf 16174817455) (lf 16174817455)) (node (lf 14430150867) (lf 98967723868206) (lf 14430150867) (lf 14430150867)) (node (lf 16175194345) (lf 8855446079352376918102) (lf 16175194345) (lf 16175194345))) (node (node (lf 14026940557) (lf 13087653934) (lf 134156257230956) (lf 14026940557)) (node (lf 828762948696850582) (lf 7527172388865490616350) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305045) (lf 7896026217641687826484) (lf 15101305045) (lf 15101305045)) (node (lf 136905775308983) (lf 1114120) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671546511) (lf 16643981379) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 9371729708147047514152) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 8855355989767643299894) (lf 15638241445) (lf 15638241445)) (node (lf 3383707) (lf 8707601871202370748430) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 127554355527716) (lf 4630683653)) (node (lf 128104447385737) (lf 7379517363785671557136) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 7896026213243641315372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091627) (lf 136353133035596) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140957195) (lf 878301993499017246) (lf 114362363281476) (lf 1140957195)) (node (lf 1080969475229286544) (lf 7379472335485979164702) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 134705007206597) (lf 9371765740242601426990) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306159669) (lf 6124949611188743929864) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5704687637) (lf 1116991674574110772) (lf 5704687637) (lf 5704687637)) (node (lf 11511308765289750364200) (lf 117658348077086) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 17114587351) (lf 9298059832039456702516) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393785) (lf 6124985642184786214924) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1466531) (lf 1135024764781297750) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 8855256902879259574312) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 9150593966940080570422) (lf 7986798631) (lf 7986798631)) (node (lf 3277079) (lf 129751902421006) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 107763280150566) (lf 2617319431)) (node (lf 1351139264859242508) (lf 109960827043856) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8707854107422429315212) (lf 8265042159511796252716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 9372081008709192351820) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891648401540) (lf 1144021518340046878) (lf 130855172161606) (lf 918828891648401540)) (node (lf 11363716797751741415444) (lf 7895990176750040891422) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 135804653068487) (lf 8265060175009817395246) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706483601589) (lf 7305649318299359805448) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777044239291965446) (lf 12885426211) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136902151184553) (lf 9371909846634584522782) (lf 136902151184553) (lf 136902151184553)) (node (lf 827427) (lf 9298113875234985246772) (lf 827427) (lf 827427)) (node (lf 1711436585663037532) (lf 91268860657676) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 6641602578041397330052) (lf 86871082516496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963880284776317062) (lf 112161460944936) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642281) (lf 8265060184905422045248) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 107762072190996) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 129753513033766) (lf 13355901063)) (node (lf 16040452267) (lf 136349106503696) (lf 16040452267) (lf 16040452267)) (node (lf 132505178579145) (lf 139649520484396) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796782) (lf 136355548954736) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 44531361898509) (lf 11544059948) (lf 134154378182736) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 7084369466302363254814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 9150548926545760272430) (lf 1810643) (lf 1810643)) (node (lf 9298276040562678857908) (lf 8560117987306438590472) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7896026205551422750854) (lf 1008918479804039244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532527) (lf 7822194198753371848744) (lf 532527) (lf 532527)) (node (lf 1990819) (lf 7822284278442500816950) (lf 1990819) (lf 1990819)) (node (lf 17114775774) (lf 114358605185036) (lf 17114775774) (lf 17114775774))) (node (node (lf 127005875314855) (lf 9297915697060171284496) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 9298167911833444024360) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899561) (lf 9371900858127027437632) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506497) (lf 7305793441184017317910) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 108861718052886) (lf 155655)) (node (lf 8486322024707362447522) (lf 7084324422609508073488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595147913) (lf 6641611587432091074604) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 9298167925027583557696) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 40133315338247) (lf 3506559) (lf 107764488110136) (lf 40133315338247)) (node (lf 131403384971407) (lf 9298113855443775946768) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085524113) (lf 9150548925446248644652) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946281) (lf 139654889193596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851336) (lf 1008913530458210348) (lf 135255500439656) (lf 1225023080250851336)) (node (lf 31339772698647) (lf 8855256897381701435422) (lf 31339772698647) (lf 31339772698647)) (node (lf 122060556353738) (lf 9298167915131978907694) (lf 122060556353738) (lf 122060556353738)) (node (lf 66528440148023) (lf 107761266884616) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1515669) (lf 1144026468625399884) (lf 1515669) (lf 1515669)) (node (lf 1040439) (lf 9297933724652820332584) (lf 1040439) (lf 1040439)) (node (lf 7047258181) (lf 9371810780636921724982) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 1146892) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3244369) (lf 9002758795676143108132) (lf 1335443)) (node (lf 10920940896786378424328) (lf 6715425569931664982032) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1053954476615417994) (lf 7896017206044386557996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 8855392028460266979400) (lf 1941613) (lf 1941613))) (node (node (lf 13490266249) (lf 1008913528579162128) (lf 9003056044246666379320) (lf 13490266249)) (node (lf 12953428113) (lf 7822176178857304195102) (lf 12953428113) (lf 12953428113)) (node (lf 8929188018558074372242) (lf 9371756733043346669614) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175145169) (lf 9298240000213807661152) (lf 16175145169) (lf 16175145169))) (node (node (lf 1712273) (lf 1135014320159031342) (lf 1712273) (lf 1712273)) (node (lf 1515577) (lf 9150485867354883948574) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 7527136372163099492404) (lf 16980353229) (lf 16980353229)) (node (lf 140204310323383) (lf 129751499767816) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1581215) (lf 17046986878) (lf 1581215) (lf 1581215)) (node (lf 1613893) (lf 98967321215016) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 117659958689846) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 8560036925811680657422) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 9003056033251550101540) (lf 13221568645)) (node (lf 11745468587) (lf 9150404794865009737744) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 7379562415175108132908) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 9150539935839179931724) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217707533) (lf 10603749406) (lf 135253084520516) (lf 42334217707533)) (node (lf 16308953267) (lf 8264916051025648255006) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 8855301942174068244526) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306044981) (lf 6051171642093026263048) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12147925125) (lf 12214362166) (lf 12147925125) (lf 12147925125)) (node (lf 136901614297269) (lf 139648580960286) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585320401457348688) (lf 8855355988668131672116) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554793) (lf 8707529812508821061644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88255274378863047984037892) (lf 1135043456478969976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 7527136365566029725736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 9372062982216054931510) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 129751902421006) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3195253) (lf 114360350015526) (lf 2617434119)) (node (lf 11611185293) (lf 112159850332176) (lf 11611185293) (lf 11611185293)) (node (lf 44535388905489) (lf 7896125292435443646508) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007367613317292) (lf 138552693194836) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9961448974183116652550) (lf 864783498371137576) (lf 130855172161606) (lf 9961448974183116652550)) (node (lf 134702322573461) (lf 9371729702649489375262) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951382) (lf 117659421818926) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641205941) (lf 90169080578056) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12282224791) (lf 963877535526600768) (lf 12282224791) (lf 12282224791)) (node (lf 1548459) (lf 9298239963929923944478) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 9298167918430513791028) (lf 1990885) (lf 1990885)) (node (lf 139104664527037) (lf 101164465455116) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368103) (lf 9371657637358869921808) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 116559507521576) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 116561118134336) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440941) (lf 129752305074196) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 114359276273686) (lf 1106053)) (node (lf 1384489) (lf 9150359758868735950864) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 95669054717996) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 9298276011418640646208) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9740061023700435124228) (lf 878297594512916496) (lf 108863999754296) (lf 9740061023700435124228)) (node (lf 12953444525) (lf 9298239956233342550032) (lf 12953444525) (lf 12953444525)) (node (lf 1008921229187940496) (lf 9371954890327439704108) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1657386792662171728) (lf 9371954912317672259668) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9731956877) (lf 1135014320024813612) (lf 1933420) (lf 9731956877)) (node (lf 101717107957911) (lf 7527136360068471586846) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 9372026949020989390894) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538391) (lf 114358336749576) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 156136825323532) (lf 14362894422) (lf 156136825323532) (lf 156136825323532)) (node (lf 1581121) (lf 7527055300772736909352) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 8265042165009354391606) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 134149814779916) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3539285) (lf 9002839860469435924516) (lf 872488965)) (node (lf 12416524455) (lf 98965710602256) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162629) (lf 9297969755648862617644) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 9298239987019668127816) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 1135014318145765392) (lf 134152767569976) (lf 9597722763)) (node (lf 16174817449) (lf 9150341752166807830558) (lf 16174817449) (lf 16174817449)) (node (lf 12544308438262509879364) (lf 100067235512366) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662547) (lf 9372081019704308629600) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 900827139937992756) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 7822338308443889827870) (lf 35737953558569) (lf 35737953558569)) (node (lf 8523620447) (lf 8855301945472603127860) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363702) (lf 6051171644292049518604) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1843393) (lf 963886881576763476) (lf 1843393) (lf 1843393)) (node (lf 97926681115941660810297348) (lf 9150395800859894513704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 138550679928886) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 8560117990604973473806) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 130852890460196) (lf 11074183301)) (node (lf 15772016811) (lf 105562780467216) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 8265006130714777223212) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 9371909871923351961676) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552835723) (lf 963877533244899358) (lf 134153572876356) (lf 112711552835723)) (node (lf 64325255864357) (lf 9371720695450234617886) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 109962840309806) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434528969722038816768052) (lf 8707502788712033533960) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 954862087049461892) (lf 1008906383028650038) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297257) (lf 9150539910550412492830) (lf 136901614297257) (lf 136901614297257)) (node (lf 193520556802128) (lf 123157382692916) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905708437736) (lf 6789140486433576091660) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 125905692598437) (lf 6346391609265000529936) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 8855301938875533361192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 7822320312737077985344) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 82473304375316) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 129753513033766) (lf 10134560903)) (node (lf 15906218125) (lf 9150503874056812068880) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192777) (lf 9371864818334892130348) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 136353804124246) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 711647915559436422) (lf 963877533915988008) (lf 130855843250256) (lf 711647915559436422)) (node (lf 103915996881045) (lf 7822230222052832739358) (lf 103915996881045) (lf 103915996881045)) (node (lf 778333) (lf 138550143057966) (lf 778333) (lf 778333)) (node (lf 139104664330421) (lf 8560036922513145774088) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429905047) (lf 954873085252239432) (lf 14429905047) (lf 14429905047)) (node (lf 12953559213) (lf 9372080983420424912926) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 9372026952319524274228) (lf 1990887) (lf 1990887)) (node (lf 139104060407996) (lf 101164465455116) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 88859811084653856798556166) (lf 7084306408210998558736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 138549740404776) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 136352327729216) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391797) (lf 1212436) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 134150485868566) (lf 1597573)) (node (lf 31338833174537) (lf 6715398548333900709904) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044945627757707400) (lf 9297942734051098345516) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742795) (lf 7822338331533634011208) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740205152083120300036) (lf 878301992559493136) (lf 9002947957855609290808) (lf 9740205152083120300036)) (node (lf 11745435793) (lf 6346436652957855711262) (lf 11745435793) (lf 11745435793)) (node (lf 8855446076609772716176) (lf 9372062976718496792620) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107217) (lf 9298276022413756923988) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731940489) (lf 878301994572759086) (lf 1998964) (lf 9731940489)) (node (lf 135801968418983) (lf 9150449838557864919070) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369933) (lf 7527091336166825705524) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672183) (lf 127552476479496) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 8264925063722461151272) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 112162400469046) (lf 15906709733) (lf 15906709733)) (node (lf 3482023) (lf 6789140487533087719438) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 108862657576996) (lf 2483134469)) (node (lf 12416524453) (lf 9297969740255699828752) (lf 12416524453) (lf 12416524453)) (node (lf 100344237589254090412032012) (lf 7527091331768779194412) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 117661435084876) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 783715955963707422) (lf 114362363281476) (lf 13624270987)) (node (lf 1080959579624636560) (lf 6641602572536254922782) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 134704470319301) (lf 8855256906177794457646) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 5239505895649074839560) (lf 16309182643) (lf 16309182643))) (node (node (lf 3556941843) (lf 963869287243235380) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023605) (lf 9298077834343338311710) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101321431) (lf 7527172400960118521908) (lf 15101321431) (lf 15101321431)) (node (lf 9372058511608756486326) (lf 8559928838321111941132) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351843) (lf 1117009266760155220) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 7527091329569755938856) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 9371900852629469298742) (lf 7449927751) (lf 7449927751)) (node (lf 3277077) (lf 114358739402766) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3195245) (lf 8560118003799113007142) (lf 1105927)) (node (lf 59926403915789) (lf 9298023783451228373008) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 9371810775139363586092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 9298239989218691383372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918813498284261508) (lf 1116999920575774750) (lf 114362497499206) (lf 918813498284261508)) (node (lf 1387172460663054372) (lf 7527055295275178770462) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 135804116164807) (lf 112161863598126) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320629) (lf 9002686722688942260232) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10256777031044682629126) (lf 1144014369366392867) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136901614280873) (lf 8855401012569777553438) (lf 136901614280873) (lf 136901614280873)) (node (lf 843877) (lf 139650057355316) (lf 843877) (lf 843877)) (node (lf 136905708339384) (lf 9002749775282748817420) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 125906229502117) (lf 7084261372214724771856) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 8855337967672552390696) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 112163071557696) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 91269397528596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 8707908129171172032550) (lf 11208351879)) (node (lf 61026049777679) (lf 117657408552976) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078755400) (lf 131952938975276) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773485231) (lf 136354475212896) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783713206178758790) (lf 900827139401121836) (lf 127557308317776) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 9150395795362336374814) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 680011) (lf 9371900848231422787630) (lf 680011) (lf 680011)) (node (lf 9298276040563618382004) (lf 7305739390291907379208) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 100615985488007) (lf 13691805772) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091053) (lf 7379472340983537303592) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 7379562420672666271798) (lf 1925315) (lf 1925315)) (node (lf 140204310388959) (lf 107761535320076) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 96218610196615) (lf 7822176171160722800656) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259970569) (lf 9298113868637915480104) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 8855392024062220468288) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 91269531746326) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3440973) (lf 6789149506826970382372) (lf 1597575)) (node (lf 57728185999397) (lf 8855220860888101011472) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328511995280900106) (lf 7379508371979579588652) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943819) (lf 131954818023496) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520453) (lf 9664225296) (lf 130854232637496) (lf 11342520453)) (node (lf 16174669969) (lf 7084306415907579953182) (lf 16174669969) (lf 16174669969)) (node (lf 16309199059) (lf 7896017207143898185774) (lf 16309199059) (lf 16309199059)) (node (lf 16175194321) (lf 9150593984532266614870) (lf 16175194321) (lf 16175194321))) (node (node (lf 14026940557) (lf 954858784151683107) (lf 135255903092846) (lf 14026940557)) (node (lf 1107986675685277862) (lf 109961766567966) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305037) (lf 8264961099116549947444) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421719) (lf 8707908112678497615880) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14966579351) (lf 16644595832) (lf 14966579351) (lf 14966579351)) (node (lf 1614019) (lf 6715425583125804515368) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 9150503894947532996662) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 90169483231246) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 129753378816036) (lf 4630814725)) (node (lf 12416524425) (lf 7527091316375616405520) (lf 12416524425) (lf 12416524425)) (node (lf 114912724082885) (lf 8264961094718503436332) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873101) (lf 138552156323916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3020005387) (lf 878307491057238046) (lf 127556503011396) (lf 3020005387)) (node (lf 12282405043) (lf 7527046288075924013086) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 7527136368864564609070) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415253) (lf 6789032397843495747592) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981059645083369476) (lf 1135006073083625524) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511308769138242388008) (lf 123155906297886) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14967038111) (lf 9371846808334429126708) (lf 14967038111) (lf 14967038111)) (node (lf 66528440295481) (lf 6789068428839538032652) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351717) (lf 1144031966183538774) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 9150404808059149271080) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 9371954895824997842998) (lf 6912794663) (lf 6912794663)) (node (lf 3293463) (lf 134149948997646) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 8560172046994641551398) (lf 4764803079)) (node (lf 11611234469) (lf 7822320286348798918672) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898083468) (lf 8855337969871575646252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 117661971955796) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 878296496611885096) (lf 134153707094086) (lf 1171471)) (node (lf 101716973740197) (lf 8264925058224903012382) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 8855355985369596788782) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104933028069) (lf 90169080578056) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671546515) (lf 12886237248) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 8855446048566051340318) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 9371900851529957670964) (lf 942183) (lf 942183)) (node (lf 208915598835804) (lf 8560036924712169029644) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 8412526040113757855906) (lf 7822131135164449013776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035937878814244998) (lf 8265060171711282511912) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129453998121) (lf 8855355995265201438784) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 108861583835156) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 130853024677926) (lf 13356032135)) (node (lf 11745419407) (lf 138548129792016) (lf 11745419407) (lf 11745419407)) (node (lf 114912724066449) (lf 8265096202707324796972) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144046262788374702) (lf 138554572243056) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 44531361898505) (lf 11543273516) (lf 135253889826896) (lf 44531361898505)) (node (lf 9002857884217955877012) (lf 7527091324072197799966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 9298122879135705120814) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 9002839845076273135624) (lf 2023543) (lf 2023543))) (node (node (lf 1237141) (lf 1080976071694614604) (lf 1237141) (lf 1237141)) (node (lf 532511) (lf 7895981175048344272936) (lf 532511) (lf 532511)) (node (lf 1597603) (lf 8265006136212335362102) (lf 1597603) (lf 1597603)) (node (lf 17114710238) (lf 127552744914956) (lf 17114710238) (lf 17114710238))) (node (node (lf 100617059360903) (lf 9371702673355143708688) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 9371954888128416448552) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 8855401031261475225664) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522881) (lf 7674728322658879438870) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286727) (lf 3293509) (lf 8560181045397803286550) (lf 286727)) (node (lf 8486285992611741450374) (lf 7379472327789397770256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035269) (lf 6715398563727063498796) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 9371954901322555981888) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 40134925950983) (lf 878288798419763216) (lf 8707746009480191049784) (lf 40134925950983)) (node (lf 131403384938639) (lf 9371900831738748370960) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178546321) (lf 9371909854331165917228) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946257) (lf 8855446078252865290324) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250834952) (lf 1080958479508570156) (lf 1900648) (lf 1225023080250834952)) (node (lf 65424767508519) (lf 9150404802561591132190) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 9371954891426951331886) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 108860778528776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1515657) (lf 14227767363) (lf 1515657) (lf 1515657)) (node (lf 385055) (lf 9371720700947792756776) (lf 385055) (lf 385055)) (node (lf 7047258149) (lf 7527172402059630149686) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 127552744914956) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3342673) (lf 91270471270436) (lf 1597587)) (node (lf 11342766245) (lf 7084360451406527102992) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 8264952087519248678956) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 9371900862525073948744) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7379454313395251101828) (lf 1080953530431176720) (lf 127555697705016) (lf 7379454313395251101828)) (node (lf 16174817453) (lf 7895963155152276619294) (lf 16174817453) (lf 16174817453)) (node (lf 1744981) (lf 7084369475098456277038) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 9372026976508780085344) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 1144021519413788718) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 9298059819944828796958) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135030266232471756) (lf 105565196386356) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140204310192311) (lf 130851011411976) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1843359) (lf 17046683715) (lf 1843359) (lf 1843359)) (node (lf 46734412161093) (lf 7822230227550390878248) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 123157516910646) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 91268994875406) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 127554355527716) (lf 10000375941)) (node (lf 11611234443) (lf 9297978747454954586128) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 7527136367765052981292) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091621) (lf 9298113888429124780108) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3020005381) (lf 13087522846) (lf 1605700) (lf 3020005381)) (node (lf 8929043885775664726162) (lf 8855211861385427648542) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 9150449847353957941294) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528305913909) (lf 6124958618387998687240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295408773) (lf 13087719478) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 7896161313535881281566) (lf 12953526455) (lf 12953526455)) (node (lf 193520556818524) (lf 9150503893848021368884) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775554745) (lf 8781316788803793485836) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88255274414891845003001860) (lf 1144052854756982908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 105564391079976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 9372080996614564446262) (lf 16577847527) (lf 16577847527)) (node (lf 3490077) (lf 130851414065166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 8560226090190170095654) (lf 4764917767)) (node (lf 15906218149) (lf 7822338300747308433424) (lf 15906218149) (lf 15906218149)) (node (lf 62128917192781) (lf 8265060173910305767468) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 139652204838996) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 11275624488) (lf 134153707094086) (lf 96217938911371)) (node (lf 103916265447589) (lf 7379508364282998194206) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 123156980039726) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641074869) (lf 6789149491433807593480) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14429708439) (lf 1135014321366990912) (lf 14429708439) (lf 14429708439)) (node (lf 1466539) (lf 9372026940224896368670) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 9371954894725486215220) (lf 1876163) (lf 1876163)) (node (lf 139104597410012) (lf 8560117989505461846028) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 30239724216359) (lf 6346436645261274316816) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 123156577386536) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 117660629778496) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457325) (lf 130851816718356) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 127553416003606) (lf 1138821)) (node (lf 31338833174565) (lf 9297933711458680799248) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249747652) (lf 7895990184446622285868) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150666052579047833768) (lf 9372062987713613070400) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 79791760605864921497911300) (lf 810727102260609040) (lf 114361557975096) (lf 79791760605864921497911300)) (node (lf 11745468561) (lf 9298275985030361579536) (lf 11745468561) (lf 11745468561)) (node (lf 1080978823225868432) (lf 9150666019036560490540) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1657386792662138960) (lf 9150666041026793046100) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956873) (lf 1144021519279570988) (lf 135255903092846) (lf 9731956873)) (node (lf 135802102669491) (lf 105563719991326) (lf 135802102669491) (lf 135802102669491)) (node (lf 794717) (lf 9372062977818008420398) (lf 794717) (lf 794717)) (node (lf 136905775538359) (lf 8560226073697495678984) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 19059671060) (lf 15033720928) (lf 19059671060) (lf 19059671060)) (node (lf 21475369016) (lf 95668786282536) (lf 21475369016) (lf 21475369016)) (node (lf 7852564549) (lf 8855337975369133785142) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 81373390077966) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 101166076067876) (lf 2483101701)) (node (lf 11342766217) (lf 7822230214356251344912) (lf 11342766217) (lf 11342766217)) (node (lf 44535388872717) (lf 9371756731943835041836) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 9372026963314640552008) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 1144021517400522768) (lf 108864805060676) (lf 11476770955)) (node (lf 16174620817) (lf 9297915704756752678942) (lf 16174620817) (lf 16174620817)) (node (lf 12544200348022960848916) (lf 7822239238048180518958) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662515) (lf 9298276037806919712880) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 12080930868) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 7896125284738862252062) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510338079) (lf 9150449850652492824628) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957968232630) (lf 6124958620587021942796) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 123158188507280) (lf 1008922875703066708) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926681115943859833552900) (lf 9297969753449839362088) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 139650191573046) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 101164599672846) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 134151425392676) (lf 13221666949)) (node (lf 15771984011) (lf 7822284257551779889168) (lf 15771984011) (lf 15771984011)) (node (lf 121509793800333) (lf 8855301941074556616748) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 8855446073854818779212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552868493) (lf 1008913529518686238) (lf 135253084520516) (lf 112711552868493)) (node (lf 64325255864341) (lf 6641611579735509680158) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 7896107279136445759534) (lf 1761367) (lf 1761367)) (node (lf 112434676557187076642734132) (lf 78074452492296) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9298113863140357341214) (lf 16711622839) (lf 16711622839)) (node (lf 15101321425) (lf 131953475846196) (lf 15101321425) (lf 15101321425)) (node (lf 1121531563521933496) (lf 7231862344203410636812) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99517145063557) (lf 6420178585559972954128) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 9298023796645367906344) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 8265042170506912530496) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 6789140490831622602772) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 130853024677926) (lf 11208302727)) (node (lf 130303739076749) (lf 9298077826646756917264) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 116559775957036) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 138552827412566) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 783705509597364358) (lf 878297596391964716) (lf 134154378182736) (lf 783705509597364358)) (node (lf 134702859460773) (lf 7896017198347805163550) (lf 134702859460773) (lf 134702859460773)) (node (lf 761931) (lf 139649654702126) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 8707610875103090622472) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488019) (lf 963880284506996808) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980123837) (lf 6641602578033813061672) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 9298276004821570879540) (lf 1892547) (lf 1892547)) (node (lf 1139544861982818492) (lf 107761535320076) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88859811120682653817520134) (lf 7379454313390888255504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 139649252048936) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 138551351017536) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424565) (lf 134150351650836) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 135249997512726) (lf 1138823)) (node (lf 57728185999399) (lf 7084333429808762830864) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044949476249747592) (lf 9371729710346070769708) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 8855355999663247949896) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520455) (lf 878307490117713936) (lf 114361557975096) (lf 11342520455)) (node (lf 16174669993) (lf 6420223629252828135454) (lf 16174669993) (lf 16174669993)) (node (lf 1728595) (lf 9372080991117006307372) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 9372062998708729348180) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 11678277678) (lf 2015350) (lf 9731940489)) (node (lf 135801968418967) (lf 9298023791147809767454) (lf 135801968418967) (lf 135801968418967)) (node (lf 761933) (lf 100067638165556) (lf 761933) (lf 761933)) (node (lf 136905775440087) (lf 134149546344456) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 2080563215) (lf 16107044931) (lf 2080563215) (lf 2080563215)) (node (lf 581699) (lf 9150368779262130241576) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 7896125297933001785398) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 90169483231246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 108862657576996) (lf 4630618117)) (node (lf 11342749833) (lf 9371756716550672252944) (lf 11342749833) (lf 11342749833)) (node (lf 100344827885064449117683724) (lf 100067101294636) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623630434348) (lf 123158993305676) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 909820592747806859) (lf 878297595452440606) (lf 8707800059272789360708) (lf 909820592747806859)) (node (lf 1080969475363537040) (lf 6715389548831227346974) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 117112149942421) (lf 9150404811357684154414) (lf 117112149942421) (lf 117112149942421)) (node (lf 1108019665060905138) (lf 5460866824533992112136) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 5704425491) (lf 1008905283517022260) (lf 5704425491) (lf 5704425491)) (node (lf 66524279119913) (lf 9371864810638310735902) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114603743) (lf 109963242962996) (lf 17114603743) (lf 17114603743)) (node (lf 2039929) (lf 78074720927756) (lf 2039929) (lf 2039929))) (node (node (lf 1368227) (lf 1135023665269669972) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 100066832859176) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 9150548930943806783542) (lf 7449927719) (lf 7449927719)) (node (lf 3162391) (lf 114358739402766) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 9002839861568947552294) (lf 1006706695)) (node (lf 164929764360204) (lf 9371810759746200797200) (lf 164929764360204) (lf 164929764360204)) (node (lf 8707800064226900869260) (lf 7527172396562072010796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 9372026965513663807564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401546) (lf 1134996726899245086) (lf 127556637229126) (lf 918828891648401546)) (node (lf 1387172460663054356) (lf 95668115193886) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 118211661586583) (lf 7822338317239982850094) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 6125057697579801018376) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256777044239291965458) (lf 900827140743299136) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16711622837) (lf 9150548917749667250206) (lf 16711622837) (lf 16711622837)) (node (lf 876645) (lf 8265096207105371308084) (lf 876645) (lf 876645)) (node (lf 136905574121656) (lf 90169349013516) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 125905692565637) (lf 7379409277394614468624) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044231) (lf 9298059825442386935848) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129454243881) (lf 7822338327135587500096) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162407) (lf 7674674278363839266836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 9003056034351061729318) (lf 13355835527)) (node (lf 11745452199) (lf 123154966773776) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461164236816) (lf 136350985551916) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140203773452463) (lf 138553498501216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187857) (lf 918828892922937388) (lf 129756331606096) (lf 1187857)) (node (lf 9002857885867424759972) (lf 9297969747952281223198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558297154291384394) (lf 8265105211006091182126) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 9150688575524852891828) (lf 7674674271766769500168) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118208171532423) (lf 954875284275494988) (lf 118208171532423) (lf 118208171532423)) (node (lf 1135012671898681516) (lf 7527046293573482151976) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925283) (lf 7527136373262611120182) (lf 1925283) (lf 1925283)) (node (lf 140204243271902) (lf 108861046964236) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 127005338443943) (lf 8855193839290336739344) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 9371900844932887904296) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388457) (lf 9150539929242110165056) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408193) (lf 101165136543766) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 91270471270436) (lf 1204363)) (node (lf 57727112224777) (lf 9150368766067990708240) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 7527082324569524437036) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 136352864600136) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490004101) (lf 13087408144) (lf 134152767569976) (lf 13490004101)) (node (lf 12953428137) (lf 7379454321087469649950) (lf 12953428137) (lf 12953428137)) (node (lf 14295916691) (lf 8264952088618760306734) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856721) (lf 9298239994716249522262) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187977) (lf 963865983540813870) (lf 135256305746036) (lf 1187977)) (node (lf 1107986675685277846) (lf 7822320294045380313118) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16980386013) (lf 8855256909476329340980) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421687) (lf 9003056017858387312648) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14966579343) (lf 16912769148) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 7084360464600666636328) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 9298077847537477845046) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 6789149494732342476814) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 135250937036836) (lf 9463472261)) (node (lf 15637881001) (lf 100065222246416) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323595) (lf 9150404810258172526636) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873069) (lf 139651667968076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140957189) (lf 900827138461597726) (lf 129755526299716) (lf 1140957189)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206549) (lf 105564793733166) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329415221) (lf 76974940848136) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12147925139) (lf 1144013272338382900) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719541) (lf 131951999451166) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587295) (lf 112162266251316) (lf 17114587295) (lf 17114587295)) (node (lf 66528306077753) (lf 7231790286609372577804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29140078370853) (lf 1117015865977405536) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 9297978760649094119464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 9298239977124063477814) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 135249460641806) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 108862791794726) (lf 1543626759)) (node (lf 11611234445) (lf 8855337954478412857360) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 9371846803936382615596) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 123159530176596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 17043571204107) (lf 810740302842593320) (lf 135253218738246) (lf 17043571204107)) (node (lf 134702591025331) (lf 8855220868584682405918) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 9150503890549486485550) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028053) (lf 8560027915313891016712) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159251) (lf 12885450816) (lf 12282159251) (lf 12282159251)) (node (lf 16711622825) (lf 9150593953745941037086) (lf 16711622825) (lf 16711622825)) (node (lf 106994141370981130044981282) (lf 8265105214304626065460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 208915598770268) (lf 91268860657676) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 8412490009117514285188) (lf 8855148803294062952464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 8855355982071061905448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500509225) (lf 9150503900445091135552) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 114359142055956) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 134151559610406) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 139647641436176) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353741) (lf 8855392013067104190508) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341934) (lf 139654083887216) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 44531361882121) (lf 13087637548) (lf 129757942218856) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 100066161770526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 9371909855430677545006) (lf 1827027) (lf 1827027)) (node (lf 66528440377431) (lf 101164197019656) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1237129) (lf 1080976073842098252) (lf 1237129) (lf 1237129)) (node (lf 1040449) (lf 8264916056523206393896) (lf 1040449) (lf 1040449)) (node (lf 8929278100447367282850) (lf 8855301946572114755638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204243271902) (lf 129751768203276) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 127005875364007) (lf 6420241635954756255760) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 9298239969427482083368) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 9150548936441364922432) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 107762206408726) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 114359276273686) (lf 548871)) (node (lf 8486322021408760414342) (lf 94567664025616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 7084333445201925619756) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063144) (lf 9298239982621621616704) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 40133315338245) (lf 878294295977984016) (lf 107764488110136) (lf 40133315338245)) (node (lf 1071952929991475342) (lf 8855446040869469945872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132506252353681) (lf 8855446056262632734764) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 9150593983432754987092) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 1080971124496269356) (lf 130857722298476) (lf 79724190736521)) (node (lf 65424633159703) (lf 9297978755151535980574) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 9150666020136072118318) (lf 6510321749) (lf 6510321749)) (node (lf 113038991888536552793096246) (lf 9002902895471056437256) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 101165137297544) (lf 14228676692) (lf 101165137297544) (lf 101165137297544)) (node (lf 1040431) (lf 6715398561528040243240) (lf 1040431) (lf 1040431)) (node (lf 7852630117) (lf 109963377180726) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 129751768203276) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 101166076067876) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 7379508356586416799760) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 8855247897879028072492) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712109) (lf 9371909869724328706120) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1138699) (lf 1080971122617221136) (lf 129754720993336) (lf 1138699)) (node (lf 16174653585) (lf 8264898036627138740254) (lf 16174653585) (lf 16174653585)) (node (lf 46734814781461) (lf 7379517380278345973806) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913395) (lf 9298276029010826690656) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 819754099167117364) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 9371846796239801221150) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826911) (lf 7822284277342989189172) (lf 1826911) (lf 1826911)) (node (lf 135805189939383) (lf 134149546344456) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1581201) (lf 17047249022) (lf 1581201) (lf 1581201)) (node (lf 46734143692805) (lf 8264952085320225423400) (lf 46734143692805) (lf 46734143692805)) (node (lf 9003074085041038983332) (lf 131953610063926) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293453) (lf 7674674275065304383502) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 8781713118765142343716) (lf 11074117765)) (node (lf 15772000427) (lf 9371765723749927010320) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 105564659515436) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 8265105227498765598796) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5167751181) (lf 954852741804097566) (lf 127556503011396) (lf 5167751181)) (node (lf 1482805) (lf 9150359766565317345310) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 9298023799943902789678) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329169461) (lf 6789041405042750504968) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295670933) (lf 954863187500105782) (lf 14295670933) (lf 14295670933)) (node (lf 136902151184567) (lf 8265096195010743402526) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348688) (lf 116560312827956) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775456441) (lf 82472767504396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88255274414894044026257412) (lf 1144052856904466556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 7822284270745919422504) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7527172407557188288576) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 134149948997646) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 114360350015526) (lf 4765048839)) (node (lf 12684992653) (lf 8265060158517142978576) (lf 12684992653) (lf 12684992653)) (node (lf 53331750395921) (lf 9150503889449974857772) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574767) (lf 123159664394326) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938911367) (lf 13087604776) (lf 127557308317776) (lf 96217938911367)) (node (lf 134702859493557) (lf 7527082316872943042590) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108007568553853078) (lf 131953073193006) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461525) (lf 7674593206973476683784) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159239) (lf 918844288233209928) (lf 12282159239) (lf 12282159239)) (node (lf 12617924778) (lf 9298275992726942973982) (lf 12617924778) (lf 12617924778)) (node (lf 1876131) (lf 9150666023434607001652) (lf 1876131) (lf 1876131)) (node (lf 139104597409980) (lf 8707691942095406694412) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 56628540153895) (lf 6641584550441164013584) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 131952670539816) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 123158187999296) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506477) (lf 134150351650836) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 129752439291926) (lf 1204357)) (node (lf 22542605918217) (lf 9371720687753653223440) (lf 22542605918217) (lf 22542605918217)) (node (lf 936859236700815496) (lf 8264925065921484406828) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9150666052578913616040) (lf 9372081002112122585152) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9740205152082650513412) (lf 819744752043212816) (lf 8560226100085774745656) (lf 9740205152082650513412)) (node (lf 16174669997) (lf 9372062961325334003728) (lf 16174669997) (lf 16174669997)) (node (lf 1080987069898653840) (lf 9298239971626505338924) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1657386792527921232) (lf 9298239993616737894484) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1187983) (lf 810743594935025710) (lf 1949806) (lf 1187983)) (node (lf 135802102669479) (lf 7822284265248361283614) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 9372080992216517935150) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672231) (lf 9002947931467330224136) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 19059671052) (lf 15033172035) (lf 19059671052) (lf 19059671052)) (node (lf 1581245) (lf 7822203205952626606120) (lf 1581245) (lf 1581245)) (node (lf 7852564517) (lf 9298059833138968330294) (lf 7852564517) (lf 7852564517)) (node (lf 3416479) (lf 82472901722126) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 107763145932836) (lf 4630585349)) (node (lf 15637749927) (lf 8855247882485865283600) (lf 15637749927) (lf 15637749927)) (node (lf 59928820162573) (lf 7084369473998944649260) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 9372081006510169096264) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 878294296917508126) (lf 9002902928456405270596) (lf 13624254603)) (node (lf 16174817425) (lf 9371702681051725103134) (lf 16174817425) (lf 16174817425)) (node (lf 12544308438262509879316) (lf 7896026214343152943150) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880275) (lf 9372081028500401651824) (lf 16577880275) (lf 16577880275))) (node (node (lf 945853788350218387) (lf 13087703092) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 66524279136297) (lf 8855355976573503766558) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523604055) (lf 9298023803242437673012) (lf 8523604055) (lf 8523604055)) (node (lf 9150697582724241866934) (lf 6789041407241773760524) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 7084369471799921393704) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 8855392018564662329398) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 107761669537806) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 7674674288259443916838) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 8855301925681393827856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 9150449846254446313516) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 9150593979034708475980) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835717) (lf 1080971123556745246) (lf 114362497499206) (lf 112711552835717)) (node (lf 64324987297813) (lf 6715398556030482104350) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 9150485876150976970798) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 81372987424776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 47832447049751) (lf 1080963977066709046) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 9371900839435329765406) (lf 12953526453) (lf 12953526453)) (node (lf 15101305041) (lf 136351522422836) (lf 15101305041) (lf 15101305041)) (node (lf 136905708437688) (lf 90169349013516) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 125906229469349) (lf 6641539514444890226704) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 7527172394363048755240) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 8855337980866691924032) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 90169885884436) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 135251071254566) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 9371864802941729341456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843385361) (lf 117659287601196) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058031) (lf 139652339056726) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206245908618) (lf 819749701120606252) (lf 135253889826896) (lf 783713206245908618)) (node (lf 134702859460757) (lf 8264952079822667284510) (lf 134702859460757) (lf 134702859460757)) (node (lf 778323) (lf 8855392014166615818286) (lf 778323) (lf 778323)) (node (lf 9298276040563618513108) (lf 9002758780282980319240) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 118208171532435) (lf 13691543628) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 6715389554328785485864) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 9372062981116543303732) (lf 1892515) (lf 1892515)) (node (lf 2089087) (lf 8707745985290935238668) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952352403462) (lf 7527028265980833103888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 8855392010868080934952) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 139650862661696) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178809) (lf 90170020102166) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1228822) (lf 1204359)) (node (lf 57727112241161) (lf 7527055287578597376016) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249731208) (lf 6715425585324827770924) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 116561655005256) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004103) (lf 918841536031588368) (lf 127555697705016) (lf 13490004103)) (node (lf 12953444497) (lf 6641584558137745408030) (lf 12953444497) (lf 12953444497)) (node (lf 5839167571) (lf 6715425586424339398702) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 9372081013107238862932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187981) (lf 11677491246) (lf 134155988795496) (lf 1187981)) (node (lf 135801968320663) (lf 9371810767442782191646) (lf 135801968320663) (lf 135801968320663)) (node (lf 1024093) (lf 7822239241346715402292) (lf 1024093) (lf 1024093)) (node (lf 136905775440055) (lf 135249057988616) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1288081172555022350) (lf 16107724912) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 614467) (lf 9297942731852075089960) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 8265060179407863906358) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 8560027918612425900046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 114360215797796) (lf 2483200005)) (node (lf 15637749925) (lf 7084369458605781860368) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947084) (lf 7822239236948668891180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623227781164) (lf 131955086458956) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1155085) (lf 810737553727979550) (lf 9002947964452679057476) (lf 1155085)) (node (lf 1080969475363504272) (lf 7084324430306089467934) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 134704470319253) (lf 9297978763947629002798) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 6051162634893771505672) (lf 2007157) (lf 2007157))) (node (node (lf 3556941829) (lf 1008913530995081268) (lf 3556941829) (lf 3556941829)) (node (lf 66524816023593) (lf 116558836432926) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101321375) (lf 8855337974269622157364) (lf 15101321375) (lf 15101321375)) (node (lf 66528440393833) (lf 6051198665889813790732) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1400995) (lf 1144030864524427348) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 8264961092519480180776) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798663) (lf 8855446061760190873654) (lf 7986798663) (lf 7986798663)) (node (lf 3211543) (lf 127552879132686) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 101166210285606) (lf 1543577607)) (node (lf 164933992292364) (lf 7527172381168909221904) (lf 164933992292364) (lf 164933992292364)) (node (lf 8707854109071898132620) (lf 109962706092076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 9298276018015710412876) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 1135014319085289502) (lf 129755660517446) (lf 918828891447050372)) (node (lf 1387172460461588500) (lf 7822203200455068467230) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 135804116164759) (lf 7896125293534955274286) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576181) (lf 6789140484234552836104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777044238822162438) (lf 918841539252813888) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526441) (lf 9298122870339612098590) (lf 12953526441) (lf 12953526441)) (node (lf 942181) (lf 8855392017465150701620) (lf 942181) (lf 942181)) (node (lf 2072701) (lf 6789149493632830849036) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 7526983229984559317008) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575462789314) (lf 9371846801737359360040) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642313) (lf 7896125303430559924288) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 101165002326036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 127554489745446) (lf 11208417415)) (node (lf 11745452175) (lf 131951059927056) (lf 11745452175) (lf 11745452175)) (node (lf 123709085556937) (lf 138550008840236) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374758) (lf 139653010145376) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9346855575561) (lf 918841537910636588) (lf 130855843250256) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 9371756724247253647390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 8855401021365870575662) (lf 1827037) (lf 1827037)) (node (lf 9298262528114529304756) (lf 101164197019656) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782210711) (lf 1008918477656555596) (lf 118209782210711) (lf 118209782210711)) (node (lf 532535) (lf 94569274638376) (lf 532535) (lf 532535)) (node (lf 1990851) (lf 105565330604086) (lf 1990851) (lf 1990851)) (node (lf 17114775790) (lf 114358605185036) (lf 17114775790) (lf 17114775790))) (node (node (lf 100616656707719) (lf 9150341744470226436112) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532530700077006856) (lf 8855446054063609479208) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835899593) (lf 9298113881832055013440) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473729) (lf 101165136543766) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 8560036937906308562980) (lf 1335435)) (node (lf 57728185999369) (lf 9297942718657935556624) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 98967589650476) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 138551887888456) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490069641) (lf 954870333050617872) (lf 135252279214136) (lf 13490069641)) (node (lf 11611218065) (lf 7527028273677414498334) (lf 11611218065) (lf 11611218065)) (node (lf 16309215443) (lf 9150395804158429397038) (lf 16309215443) (lf 16309215443)) (node (lf 16175177961) (lf 9372026971011221946454) (lf 16175177961) (lf 16175177961))) (node (node (lf 14026940553) (lf 1008913530592428078) (lf 14026940553) (lf 14026940553)) (node (lf 1107986675685179542) (lf 7896107270340352737310) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832804045) (lf 9297978767246163886132) (lf 14832804045) (lf 14832804045)) (node (lf 135805995245751) (lf 127552476479496) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 122056462221454) (lf 16912449603) (lf 122056462221454) (lf 122056462221454)) (node (lf 1663171) (lf 7379508369780556333096) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 9371864823832450269238) (lf 15906676901) (lf 15906676901)) (node (lf 3260681) (lf 7674593210272011567118) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1343524) (lf 10000343173)) (node (lf 15637749897) (lf 7822239221555506102288) (lf 15637749897) (lf 15637749897)) (node (lf 130305886871749) (lf 9297978762848117375020) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 8265096220299510841420) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3020038157) (lf 918841536971112478) (lf 130855037943876) (lf 3020038157)) (node (lf 16308936883) (lf 7822194193255813709854) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 7822284274044454305838) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 8559919828922833928200) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408787) (lf 864791194952532022) (lf 14295408787) (lf 14295408787)) (node (lf 101717107974313) (lf 136350046027806) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843297) (lf 7822338320538517733428) (lf 1843297) (lf 1843297)) (node (lf 1693419988264484920) (lf 81373255860236) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 29140078338053) (lf 1135030262339436640) (lf 29140078338053) (lf 29140078338053)) (node (lf 7822338331541218279556) (lf 9371765736944066543656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 9372026953419035902006) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 1163278) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3506545) (lf 8560181054193896308774) (lf 2617368583)) (node (lf 15906218155) (lf 9150485859658302554128) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395977) (lf 112161729380396) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 131955623329876) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 17043571204103) (lf 878300894658461736) (lf 1622086) (lf 17043571204103)) (node (lf 99517816152213) (lf 9150368773764572102686) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 9371864819434403758126) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028021) (lf 8707601867903835865096) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429642899) (lf 13087801408) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405433594024) (lf 9298167906335885885470) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 1892581) (lf 8855446060660679245876) (lf 1892581) (lf 1892581)) (node (lf 1711436585663037532) (lf 7231952416195958210572) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8412526037914533249156) (lf 9150296708473952649232) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 9150503887250951602216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820872) (lf 9298077853035035983936) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457321) (lf 114359142055956) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3539325) (lf 135251071254566) (lf 1122313)) (node (lf 16040452239) (lf 8855391997673941401616) (lf 16040452239) (lf 16040452239)) (node (lf 132505178579089) (lf 9150539918246993887276) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144045712696983726) (lf 138555109113976) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1224988445433233416) (lf 954870334929666092) (lf 130857453863016) (lf 1224988445433233416)) (node (lf 1499191) (lf 7896026205547059920926) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 8855446057362144362542) (lf 1827019) (lf 1827019)) (node (lf 69827109511255) (lf 107761266884616) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1515671) (lf 1117004870861127756) (lf 1515671) (lf 1515671)) (node (lf 450607) (lf 8855211866882985787432) (lf 450607) (lf 450607)) (node (lf 1876069) (lf 9150449851752004452406) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 134149814779916) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427527) (lf 6641602564839673528336) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035271) (lf 9372026945722454507560) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 8855446067257749012544) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178821) (lf 8560172038198548529174) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p36948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c06191d90c62095c43d87e590ba1f926fbc6c10d8a37da3f4c7fd0fd148962d685e2a44716940f044b5896a140a910c0ab01a1487e35486f0a43b1aa42d086f0861b0c341b3521ba4363ea290bd21721cd486e7db873d1f75486623884691c69213e3f9884e9eff3dfc39e8f7a838706bc01982530385485e876873d211948568ae83670d620b12398c6a90de91cb6396856b0e6108262e68208a42703b412280ab04dd48461cd85190a360f12907c0ab01a5483624d86b490c721c4431520b815603aa904c1b7048a009a903c30503d9481600c857c87930e541e45203a2221cf484f48658f9e215c432520185760d9a8ffc739212d47f60da85c90af91e6e3fd879aa3f747ec51986bf145947ee36086c515051f363e691f990e21e72424c7fb109120864048820a3ef005c00351f588e227c28f9c4ab10f220a64368828a3e316f43034875835e45f40e3478f90ea1e3c435c8370a891e463c8886a8eb3142c3ac43a987260ea2404c86f101147be0d781c2a3db16f4302425f84be0d9a8f5c6ab0a0547a61648585006e07128f3c1b100c60c0c0f587d586721f5443787eea3cb1bac3b451e382ca478629d819e81b314f43bd40d581aa003406c51df8a3e0ebc22951dd8a721c943bc51db8dce1b542be51d98c621d72276c83d107e1fe221cc5350ef510d621a84ed0871475e2838540a3ab148436e876ca387144c3159130a373148c3b551998ed21dac354859b0af91e1602683be8f0700243c287828fa7186c21143df80f20f7a3ccc7090ef213f435a43df873a13742e583de8973165c1de42298b3208a430440f1869a1d4a002c00500ae405a02dc6a307fe1832002c00500b2016c0789060896712cc25c850287b314fc0d640f1800a45cc07a8053033203c2115c1b50b8608bc10240f184f603c2003c01d01d5001600380fd00b2001483140838a3e115a002c00700b201547d0817f000e0e748cc808101ea016403f805303321f4c07591b70f1a003400e801f000a020c11583df0b964144834873b20dd08ae0b58bb4832f1e640cb40838f1a0e741208291051208ac8dc83df23aa05e2002c0f500a60664075801f003a00343e9827f0f1a05fc003839d2332020404180592386475c1ef83d902f2157c2e583f906360aec0ef906d20d24164002901ca3af014c3c6817f09ba05ac3a98bbaa38703d4029819901d6007c00687d30f1a05fc003839d00fe090414882890456470c0b583df23ab157c2e581e123a70aec18d51c381ea014c0cc80eb003a46dc0bc91b989b646e2115c54f0359001e00385cf045546fe8dd87f0800f001c07e805500a6470c8ca422b873a014c0b583de800f173c00380f523a646fa003c5cf073a014c1ef80f523a6173c040808300aa05ac0da8053040e08ac0bd8006a3a709ec3e951d1871606b28e7c39b0366013c01351cd853206b28e5c4990a0547261fd85aaa38f167422583c4a38b212c2f151c384f63eca3d8c8710f6147061b481aca37f015402991b307f23eba425d1bb109546f62d2804f078120164198804a37721c43e6517380b601547d847d3833203ba3c6c3ff0b5717048d940058b56160c002800122e6178c061884f03861e343e94f9584ea0d9a003c0c1044a3ea47c680071f2946e626a8502a36f02cc07551b5873a0f628d9c39d07b546c607a81aca3570e748d540078592001a3e4c2e10b461ab437b47998f321f228d7c6150ced46b610485c90b9a1df28d5c5cf07b546a62e68206a34f06d4104519986ee0dfc8cc8cbd233202fc0408377178a0a2462351a5827e05140135199810202fc1c0837f03462b541c09198a34715c437851a18a3e130a8cfc5cb233b0e741ef519ba2fe151a8ccc28b05222a4a8cbc39d0b9e0f7a8cac1b50b9e08228c9c51b08ee114a8c8c65722f5463e24c84c8a2e716ac8b951778b0645da3d9c8570f6521564338854a31b1aa4377518b8a36114a8c4c51d230f0dc43b5518590e220028c1c5cf040d20b6440882ca303453441b47e190ee1f823ccc799106a151a8bfd12f106d001e0038005000216441d481c522fb201441987d0a2f7148c22c51798fda21b43e051778b121a3a3dfc8370f1e1efc0c651758c061d4a8b9c0070002160c1d485e322e32004438884aa2df185432d516d8fda21b443c516b8b7e1812307c55f0e551836306855f0c1d45a62b585710ced459e2af85610ced45963ca887c90b321d4316878f10b21a3a8b1c1490776132a42dc68b0f271e4c42d51618642457e1b28286a2bb06dc0dc8366a2b71f5443787fea2b3107c281515786e6195c3b6515580d2029400680eaa2a7145c8a8c6c10eb5453e3fa914d90ee1efa3f5c8770fd5452e1cf83a10a05452624b84d0a28f033c0e8826ea28b04c435b84c4a287145c316875ca2830aec89fc24306de0d9a89ec517031944ee89787f4a273145c3ad51378b420f0a421c7cb0ff721bc3ea467d816e040233dc67b0ad219f2077c0ef002a03c23cbc7970ff51e063c088430ab944d624c84c4a267073412051318d161d7442c912f90ee21d2896c06901d51f162968b3e8f2b1e543e2512b817e063c894c101224f1efc43b87aaa24b15cc2b885610966128c00783c4a247448c63380c11415448e05f80c714d54486286818ca23f1074228454ba23e39e22a4c54b09d6152288fc4651c71) (ReplayFast.packedGroup 6 0x16940ef531f8d46182298ec043080e029298dc5a503b94c6613181dc87b701bc1ed53178082076298ac06f0b551f3e8dd81c48f671ecc3e7531380861024052445b83460ae222ac45509f6116a988c2850b92469a434c28510d14b6696c8feea61f04940a8530d8d9e15f2985c5450f0e20da984c2bb05e54c1e2e68204a60b03846715303849615f2980c59b0ea94bfe25f83c4a5fb15a432c40ad815a093a97dd16723e14be62de85930d22181a97bc5930c0d4bd62388e68a5e71a648f852f18b2a16fc3a18606a2d345a439952ef8a3a1d92976d14d22414bae2e3919ca4fb018c93e52e98a32130a973c51b08a14b9627f80b48283050409752e380864b862cb83c0a5bf0aec17a52dd8b7e1d1c30552db845a029296cc4cf20794b5e118806d01494b562df874325094b4e5158a790666292a968c2c1025d4b3e28f92cd8986140422952cb845a01b443652c99046200a963c34d063d4b0e25f9136a53301bc8da486780de219a934c729247f14f40cf51ff883e02d28f6c42d07510f262d683c8904b1f7441251ad8eaa1aa43a951638b3a0f02440d16723d921de81983e9207121be27e84c490db09f4434c5c904090f762e783dc90cf17041ee425f8b36097a42ec50d0a89215e8a5929889cf17142734847836a46b2422c39b258520fe2de88568aa7018c2a9483d8b2649a2419c39b247d20c60338868905f1cdc8ff47fd8a3e458a0e3c1af038d07160d781c4875b0e4c1d641ef836207ba0f4c1b103d10f2e1ca83ca83d706c40f543cd872a0f323e3c7fd0f8d1ebe3fe87ae8fe720fc41e478b8fe61e2a3d1c7f30f451e264198788902320cc40847bb90661eea3d3c8330f4d207642e881c902b217440a47df90ba1f7a3d6c85d0f591fb643687ec8f0f21dc3c3481990ee206227ac88109e9208e4338822883721bc20d477f90de1dfa2aec8470ab9205e422855c89eb20bc27a4787906213d220dc817083500263c380088eff1dfc00447898f1200223c5c78b00114b162e383d6a4df0184937525180ce494291cc39d24710bf61ce82fca44706cc91141c38b16070a3e9c39f0fa547a610d91e88f0b0e6c3c251c78736471a25cc39b097108a62e18228849f06dc1274205836a0812101c1b50405108e1cf842283c306cc0f041df8366077a0edc1b303b507760d981dc840306d410043bf87360efa1e2c39b07890f761ce83dc858b06e416244a38742128a0ecc1b303b10f061cd83c0877b0e6c1de51a980ee46a2946c5cb251908ae039822aa32b01ec8ca51bd873646f28abc52322ad4b0e22383c0a583126426f52bf82b6009a95ec6a90e654aee17183668f631ec409d52b98b9e4ade03681b5045a09ec10252b587fa46ca959c06f23654ac603792af8b8e46ca956c6150cb149d62ce9274a5570adc89f82b88fbb1fcc3ee527d842a49f2954c41f08ad0c261848366a54f21242f052a58a721df2951c5c50c2a15f2926c215249946a60da83172351497e0da925ea54312ac94fc837104f21dc413529d805e023a94dc19303594a668f585030256128a25dc26b057112d625d84b4a52f06c413981ea87570e4c1d541ed836207b293ec1b10b5e49f294ac37106cd4a4e13e820980ee06d418b8208a523043c077528f80ea467292fc5cd24bd465e03d9196909f213c3d1527189b249c2946c39d00f213741ee522f80c648ba438c51f0989215e11f86990c11214e43888528fab047405247b9860a1f54048479f8f72215c3cf528b87220ae2930c5c124c14a2613c8366a50f0dbc17d52858d521ca2071c0e324dd460e2c986150d221972434c30324a10f6e1ce85c108060f6a406c1b523051c1e38388690fb9132e38c831e898f131c27c84ca8f531c6427243c387360f0a071c0e30f522032941c5610cf14a0628084ff09bd49fe2b187288f6b055c3ff886f0f691566022814a8aa715642a9927d860607b293ac39b009249d2048c1b1012149ee3088632a4f304940ab5277833203aa115c27b04554926924881090032004438879d011d49d622783c0a4e7015c047444d889a110428152618b2e4982938c4d30a0549be2d983c8a4db0114069526b8e1215f2934c22f0d3e181a933c31306cd49961fd860890d31fcc434425f8cb219743b1825e840f06d410352638b820fec92bc5970c15042e055810b01d909760228117015a09740685207803a035a049c59324ad02462dc9206800302440008092a4c30fec302525f861e081a92ec393005e0eaa92dc6150cf1496634885bd0cf1495e11e8606a487490c32c525584960d9a8fcd1f91001494e0d885b9060e07b2928c1b10b7607b2927c04d030d4936181873d059a1f54919524b84ce09741b3524990661f6a923c4ff08a149162e287330ae219fa921c5710ddd139e39586730af9139627284fd09cd46ae03d91aaa4831264271523f8d5216842be523da47a055a89bc39b226d48f6916880ea477023c3d0c8330f4148e62e5806f07b948de2ca87490c1547a60d791e8a46b1bbc15f8662a46706c491947a990ce1ea2919c5af00c607b2918c6a90e8a1cba1ebc39d07ad48be0d88125060607b40ab87d98fb248b642b87b885fb01d41ed42f985fa0d8417c518380f6460a915c1650a76138a37cc4f70ef11bce38987768cc71be42b186f28cbf198c2b0865ea45311dc28d845aa44f)) (q (ReplayFast.packedGroup 6 0x170c41e5203a4061cdc39d909c84db167c13652ff8b424bfa98dc04f26354dce1b693f8a5c708e49b943dd88124b8a03dc07b07b9488e0279222a5471dec9518778a96b14242328546a8831454a20539d8a2e4534897818d273a44e2a59c371028e1bac17b54b183e20c62a57c70d0e2e50f2a56c51b08fa1542a55c5112821524628a9490a95314ac2a254a7857e44faa52c2bb02c60d04a4c94a3a47e0a1406c54a18a522172a4fc67101b15276195838ca78714f43be834d02c64f0c91f549b8a7a1de29dac4f709fa1b949da549982c60c62a4bc6df0ecd525628b818ea927195c8dc54918182063aa47c6710eed49ae387926aa91b14f406c87790cda49aa96dc06d25b5481e020823527c509b6023826d03c1112e21f844b0a05156602292070ab14bfe02692fea6cb01b42e69364a91718542e38676a487166c9215489801646caa21c23328854a9e95381eaa90f1b743b453378b224cdaa42c17d09c54cde01d9336a3df00ec2c891eea40b006c9025337875245f48f7523ba66e48ec3e853378b224cdaa41c72509d151361fc944ca903466c3ae5477808e51daa3fc04f27c551e634a9478a8fb09ac22480d4a8f71c9419054798b9209f492d54778b3e09b40ee5475823a0ae2a39c69f0b2646faa38c5c50cf14f8e13293e28277163c167813aa8df166435182370c1151b64ff80c7145151ae091848ca8d300f4052546784fe03baa32c07508294cee03d933aa8c7145c3ae5461818e27baa2fc7c710fe1d72a2ec71109bd516e2dd922ea893167402184072891496630a9258a8b3295c0638a0493cb27bc06389e4a8af1b3c35a545582d6061a8d1d1a30cb550c60259430a8a7031c4fe479d8f3a022a000c7a3000151462b88660800300ac000544f87360e74209544d8b3a5122a25c6150ef5512622283c0a88f0864047487590ea0ea262aca0501823152a22c05701150286050860108214796290837123c9510e17481daa883031c0c7543f828e0d440c3543d8c76191c2be543b87420e7427054398a761c640bb84e2a86f186c281417588f20ecc20b416f82de05d4013543588f2192c2918499075e5054260911f23b550ce24c84c2a8630bc4a02542f87360e7c228542d8c8a18e42be542b8dae1ba42be54298ad6157c37a5427882e103c2e0919ca84b192c22c54238a1a5042a10c50d2822507e8c08544a83b1434a0dd411283346042a354178f5e2102a0ac5e7079e1032a09c50109fe138aa08c0bf031d503e2488454a81b0fc41f78f1ea18f42e478183f5218d502e91a82f29dbf3b7c8208217204150262cd865b280f15c437b54058b460782a01c711280314e43bc53ff8c9611429fec1f1063d4fee338877aa7d31c949f453f98a3a1daa9fbc5cd04054fd62859150a7e7128409753f1807e02929f7c36d0ed54fb627c84e2a7d701cc10053d1a7a221e29f4c16b06394f9e3f682d2a7cb14e43bd53e38b3e07729cec13127394f86289875ca7bf1abc25153dd8b3e076a9edc7130ef14f660ed85a30b3e1db29ebc6310a261d7a8ecc51323b145b6363916ca7ab19c437953d38dbe1da29e8c829095d4f3e0fd8318a79b192431e857ca7971adc89c53c988d21a2a9e3c87f27214f16363875aa75b14741b985350ed61de43bd864127594ece1b993b2a78721a418f53c185760bda9dfc4ff08ad4ef62ce83c2a77713149dcc50108ad4ede1b9851d0ed14ed60a384c4a2db45b43ad53b38a3a4e6a9d8c5a107814ebe2e48202a75b17148cc53ab893a04ba9d4c7c710554e9e2cf81dea74b176434753a38c461d729d0c1c905e94e7e24c84e0a73b1adc17b537f8ac64dfa9cdc64d0ed54e663f98540a2d317148b45397870e0e2456853958b960f5a8b6d16d05a94e4e24c84c0a7231afc89c538da71a10ca9c7d1670b7a18229c6c81d0f854e2e2e592b2a713168c0ed53878846140a9c2c87b103a10da9c1c4c122c701348b153818b361bc49bfc5710cb14df602581d8a6f7031c56253798b32076a9bbc1db03b2157c0058204a6eb01e48da430986120a1a9b9c59926e301040ee48678806219a932c59724c91ece9a682cb0f654dbe2dd81eaa52b1bd437782bb25294c46039931080030004047536d8a6a1de29b5c075255d21a60398868a6d3011c0ee53578b4a4d5a9b3c6ad05894d962d2804f26454d8e1029141040d4d8602585a305e2077a9afc049077d136e26d919ca6bb169402783c4a6b718741275359824e128a002c5710ac21bd2000c00500014d5e02783c2a6ab003421153538876140a09dc13b0389042e13d810a822301c408852c38b2e10144225277809a4b0a422c049108904460889276a67b165c99e4109821248828e4c07b23914d36165934ca6a301e42d5534f8b220ea299fc5c1267d4d0e2da802b01ee4d0a9a6c58f038947b62c891eca6971a8c2028608a693051c17b5347883a18828dfc5c10c111ece8df833882771ecc09d534587c24c929a1c273011a1e6c0f5534182361a8c15c533f87fe0bf299ec3fb07814cee2e78204a673096c1b35171875245c42f0533780720b240e2533580c60c0c0f652258b46077a425c03b07ca07144259224a6670aec18e533189ee138a997c55f23654cb60af812ea65716640ee5329859247a4993d1bf06754c962c891ef22fa0eaa991c207040a077c8a081dca643) (q (ReplayFast.packedGroup 6 0x560aa66d52b2b15453e4a5958b229e39dc33886f317ca55fc8a687f5071a0cdc739514faa562fec6dd94cd229e5272a95c0f529e953ceac3838ca74705f491f81ac9c5306e4aa0494b86fa562cacb894b131b3a9407a8757058e2634714846f04860dbc28b91411b760a245fd85db0112527419587f50fee53cc89793a2a10310c484051c38eba25368b294949297565c07a8757058e2634ac5954b06ee55ec121836f2a5636dc4a5894d1b16145c06c846f227e199433a8673057e470c898857d1b2e188c0e9826f019e032c13f9543004d566e27b93beab3314f43bd949b0cea09fc8f1872eab2f0a3cac5559586f20df46825593848e0d9aab1c36f03a61b8c17a52bf82c24afaaaec0690149556eaad83792ab933feab18cfeab23060417c558f8dc617c43aa558d83a61b8c17c558b86f23392ac4c5ff0561561e3fa9585a29a55faac1c15b275556069468186aaff532c638557d9896530c6ff557b857a44faabcc51715b60632aa7c0e72a9d55de0e8814305f15586833900b06064252a60d49902c6558410251fd835a52640b18367247e091403980ec95b7459489c498da982352c73b898d15b647f4a90557584ae55ce3f287c2aae3524466c556f814610528fed1fd0359546e03b8204a3fb0aeca4c8163063a1c8c91f8073040a0a8438e81b50a7a4fa4076919d003a008405880b3015647f4a8d92272ae211e4a1e8455268e55baab8c37919b1546e1bc8c0ea3fb180433491fd039e1a5434d951b081a128c1d885250a0555be1d894eaaadb0de468054a38dde0bda56dd4a315b62634147956d2ade0ddca65914d0fea0a541c68337176d55be1bb8db8aadb0ddc61d54a39cee5304a518d4aaad7147ca7e54a3a94606b2ab4c7f50719559e1d78454a9470aeca4c81632945559617c9511a636131aa7ac6712a212b6e4c68e770ce2527c379952a931b352c73b898d29ea03641bc837b15b553d6a909553056a0aec1b794f506cd558e0708b5a908f0824423956180e648faaafc55f25054c46988884700ee067aaaed4c3181d556e1bc8cfeaab30aec9ce498d9cee2634a8855579d42530c644555186ca0d8c981409983e60264120554f81ca009aaa4c415088a104aa86c0e703e60a1aa63c6030ea9263673b8d4b29825434aa49553131a5544aa782b9039e17eca63498d8ee6552433986752a1a26342bb85790d521c6c15c827f04f206b4a9d9543033e028c17c919d02b6073411b84150826009c21d84470169553e2cf85932a9d555615f86b4aaa7526c0d655518b461654aa7c2b904fa028c120554d85ea0bdc02581dcaa9752940d6498d932226342be55498cca543432f848f2a9248648e190f50c5a3192aa4ce4d244e321aaa3c2bf0da61e62a86d50d2a2155168d48286aa830af4013550daa1a090c1b795410aca159c32a81d304de09fc06780cb035a14f40cf92bf2a8714f40b0819eaa8319cc33a953d932254faa86c67304fe543432c82650b360be40d6953b8a7a54eaa86c99104860dbca86954103a61654137953d05f1550633986752a7d543613f848f2a1a06b2a9fc36f227e457415f857caa1b14f4a4d819f07be5432a9ec1ad008a14f4907953b82f6067aa60d4c11bcd54e628f83af29aa1302a2fc51728be532aa9bc5130c621d7443e8795288154d605980ab08a554b635b82faa9d71c8ca75550baa02002c021919d0829530673b8d4b2982542ca968351056154ce20e841f049d54c61248286aa5f1c8c38e9302aa5b19c406c83412a554c0e8ae930306cd54ae1bd8377160154a6023932aaa430de4a90552780e6497aa92c073040d548e8a7838caa17542c34a9510aa430ddc658551f82fe48faa8ec2bf06cd546e1da86ed0b4d38fea488e3eaa3334040708b5caa2f158c2af872eaa2b52e417d550baa220a3c34c869b035a0dbc29e950b02fe51940cf551380ee211aa87d50f19c9544606c81acaa1f038459d550d82fa1052a32d21328ca01a4909550b86de0b6c99c550980920f12a83c6af0af95416224848eaa0701a491f54c1a982379aa80c417081a01bc8ce54ff80da0802a79c7ad0fbe041411180b7037609baa60c32329e6188ca6054f386a253caa7ec3af08a153cea7982b8a9f702c412754f386460e343fa914d29e653e61a882b6a9ef526ca3880d8a9eb17141238678a9e7090c144836f25560b6ca71826ea9e30b6c1b354ef8a7a1df2a76c6750af953ae38e857ca9d318c49b254e7848e4d1aa60d4c10719539689c81310d6e131aa71c0b7292953863fa94dfa29a5242a6ec673268d536e1238620a9b30de41bb8d0529af45046dd5319808e4c62a6ac50108a1534e09884c6a7c318ac9f054d1875e533e0a384c6a99b322ca65c5172821532615d81630639531e1d885a6a98b0ebc26354c3a286145c8b29410a9831fd48979462a97f0de468254bd8afa5094a5dc1fd063552e61b2826ea96f0b7c1375497826244f2a3ec26f04860adaa12c70d0e2e15f29b2c0c304ad19be335866f0af94d4e291935281c7089c9b2406180c2038a425c59110954d0e02f9342a29314a48a453a18a4650929a5c36f274147b62cb934a806700cc8f6532580764c9220dc3970835510e1b89496821701cc085411b823651f29fcc5a328854d3e01d934ea6df019c9b753c58a1e4f12932c5c124c9136e2e384da907b) (ReplayFast.packedGroup 6 0x147c22c85010991598e738846f1c315986b1e804105e5597ea618bf6acbb15ac303565b80ee0a1aa98c56d0b8a54c40134ef1842a3bc2b2cd28901b1595e23480c3020959561e78414aca7083c13d9056aca3575cb27c5990b2a0be2b26d5bf1cea0a04b0a964b853205cc638559dab3a322ab24c5710ad21cbab23c4992c8b0ebc8d056438b36196ab20c77b0eee14e42e6872eac7f07fc013563d85e6589c0ee563b80d2482ab1cc2bb0dc61b4ca5e56378932147c1d784c082e7530c738416d82e605b4013558b8576562ab1ac045008e0be2b19c37127a5472e28f91caac6302fc0608c64a6b702c49ad562f8a4646e431f95f4ac5b4534a08562b8d52183c37756298942140a4bcd1eb0ddd25de4bb8979004d4da6b13936905e5589e17985a305ed58960cd8856ac470c0c75c56218cca1deab0fc2f50b3e5532b0ec0c30c620962a99d53306cd586e291864b0ed953660a194d8ac331c4c18e56178bfa1d52b0ad60d2b7d584e0059220ab13562435255b1857656c2b08c51f08a1583e29d8177033d58360d18ce52c170e1459d56098c4646e271fd4ab1c7d581e1408c70ac0b0aec9f456038d6e2b6e56d94ca9b6f36dc61d55d38f8e574a8a7d14f16bd53ee05f95d49dd753ec1b34ee5817e322a76acee51daa086c7755601817e2b0aaffc66d0eed569e33495a6abfb1f0c3f282589d8f03f476355fb8a7a452aae7c5bd2b9d57e68938104abef059c9e755f5a936036429e85c52b3157ce2b685730ced57c6754832f1b7557be1b786e90ca61d9aaf6c5c30c0d57362df95cd0e5557ae060818aabd30bcca4bd4970f8e21fc9e54427884e12aaaf3c5e50ea5579624f870b0da65552ae3d5c7154d578e0be84e4abc346a4a77533981b209fca8f428185024ce46f3485b8c46216a99cc28b2671577615d8318aa0701aca8155c9816e57228e1c5172385574e43f875ea3e347c430395cf8b7e1df2ae3c38917f5570635f9112a6734ce414083911bcd4ce6ae095bf054a574c0da95dd05762f94ae79339063a1734102801b00e601b4ae355d99d863b1c10d8ec8ab8f0aec1b795d92b8e181c0e9859505e9571e15d836f2b26571aaecc2bb06de564cae395d906ce33fca8c825b0bb23c7c85282192089571e15d95c6a673577415d9338abbf17340398204abbb5704ae9820329fe4fac2e195cf1726576ea8795d99d9a3f0410f8facaba75764ae95311a6223daaaecc2bb06324ce61b7817b26720bcaaebc60723e216fc3bb53c7a27a1f1c9e355d1aba232c2ae9d5d319ca41c40f28da4abab525489380feaba757045f255d1870a2c025c9cb9306fe2edaae7c1a32b7d57362b1860685bf0b7c1b355cba0ae3bc410c9024ab931e54a4a55c7aac65092ae2c2bb0e260c6aae1c6030481570614e95bf8502379aaded3af27ee1ddaaddc06d260d56e603682069297252c77e55b787c2178a140c38b050156d6389949aab671c64ad8c1770639144e289842f0eb956be9fb9195040201dc272552da27a44e4098952c831304c40c455ad8a3e4eea423c53d108d56ae392877c968f2b0ca558b46ab530dc44c646378c9a510a140c37d050118d61b89492831302dc0c445558c6e155431a55a78c764d1aa9ec6e529af051c17c54b98b8a1ccaa53c36f29720bca988c0f71df9252ea7f905685030a044a5931129ae54f464583710dbe0d5405f83771b760aec17b82f5294e06ecad2c7c30fca0952a6bc28112964c44a9e837729ad54f61b886df06aa510c3b484f70a461deca9e95a3a3061d52a9ec6df06e21da427b877b0ce619d4a2186532a7952fe18e81630359340e2fe841492970a044a595211a061b7c1b894bf2b0f1c4c37c8768a8970be42cf944b0cb955fe37181cf05f14a0e2e29282a91b0364334948ca623252c73a51fd88d2391a140c94b23fa4c4415d83412afe39d41b894b322820a046458ea51d1602fca5587c30fca095c311862f23723942140c34105760dc407a81ad02c652641b38281247d55fe98891fd2b0e52fc07a82bb06e206b406c949b06ce1874a385311a3fa55fc98880f52b430d4415c5599a2964662abfc94b2a4239d4abf837123620364a4d867504fe478ca9d872f057e1b5c17b53658c5e4d92a6cc1cd05f1529e0988147031a062428880bf18f54c46a9094d901ea06b4a5395989d0b321ca558e84908f211c98894eeab3f1baca625597a9c20e32a95c0c1225139762888e5ca3fb252c07a954b05760d048fe952b1d560dc40d68f95293147f6aa582bb23fa561c1b894bf01ea06b40b180d906ce48fc33494faab0f252c68151fdaa960aec07a836f23fa19343b382a10dae1ba4ac351fd86de252caa582bb01ea47f4755558b83e25262681c3791a05561e0d6816329320d9c18e85cd048e4814102554b86ee3692a79c14305e5263632591b892970df407a94f312960d441aa82b906de0adc1218341131a0d9c15f9599035953ce4a5954b064653caaa5c28f12960d04a9054a582f2061a4a5c37d1295453eacb8ac29297561c4a5914f2b16552c1bd9597294a5676a618ea4ab2f530c5ad554b81ea552c6455587a29e561c4a58c70ab0f0ddc6dbd4c31b6d560e8d584e4a7af05a41e884e490f721ec9eb54cd89f2140422c514f86fa562c07a914f299a0aec0f8949903595336a66957f86ee36eaaa1c147057a)))) (q (q (ReplayFast.packedGroup 6 0x357e15581ac8f1739d40d18be50f1609746af8d2906f20a5464e4d5fa786357cb0a8333052a55b29e1cd5f2786312cb009568a787532c8a687f5071a58526afc25d1a96357c9e1949f29d94f0e6af93c31bce0df41928dbaa787357cac287f5071a584c6bd4db7858252c26afd5b5052a56546f3478b83462f946af85170f165854aab833322a244ec1c6957c8f171e2cabe83771b6d4d6e24e849b05890a0e141935a8f170d2c0b1878b0e264ff4aad957c8f1756741be957c826f04cc09b878aa347166c8d153698e264f0a8a7cbe51203068c4804c898b32077a481c2c30da24832480ce752cea58344a5825d05160e3c8a789011abe06f49b44901990e309448089032cee59ccb388c88acef1c4c379827906ce0b0c772874f0b2a1d4a8a7d677229d4da69b4862d1ce159de1c4959caceb0a64b065673984a0cd464456718d82176485590a50b2a575ab37c71902d6132c99d84e49abf097461294c31abd59ae19a8e72aacf11e4ab356698d3e1d4ab32c2191f2d598eb22850123bd252e6d2894b2c25597e2489036acb31b843688ee4acaf01040c35653a27a40b4b26c2cf2271592e3708754ac7f1a6406c494b871e252ab18c51102720632b00d14d225e58028b6c517027245b2b0acc4b2ba63802b09c3771bcd581ea48916527c15806a6591531911574e3608adaa9671afc56d4b938abe1bc24a5c94b17f22edc5c994b306ee2f22a59c2990516597c5be4b939726252e12e94b301ea06b44a595f12ba63692af8d65901b2526c13f86b1247e576e0ad82c4aba70e0c73b54b3a96639d2ae8c5bf0e6552ce4a5828b2c954da605f95fd2995252e6d29369296607949b4825d294a415ca5282030402170c2af800b03be40b44a5958b843a4292990c04f26410b463e087ed05a14da69b481a32ba14fae8a6912f227a0b3489c53698346562c67281e51296415c03f820327d64da2ac5c25d2b15571e0de902cab7f09746a5558b864e352aa79c5950de153b6a7695211af553b61bf94b3aa423302a52d4a51a360cc46bd54a5864e0cac694548b818248628bcd17905a9512e370857ca6d3170caed5289816e486628b95d32929460e34e8752a24f007c00880d28d9b13fc22946c9808e011417945578d9a155c3644ef59ec23bd407b8fa69dcb19cca764ea586a2562a12ed5bf069e0972742d20b00ea01a42084b5d86e2587c3b64b5b9f663ddc07b8f0a90c30bdc02582f48503123cb338f7884bb5854b26837105020974148886105763a143b486e91f2a577418d817b2a5e004cb1e4861ac9a0dc412e91e50346599414080f516ba06e41b282bf1d4a21843b4965709ee148c3bd944b091e460c0a191c70eaa105cb3192171ce52186b0a964d1d4a0a4414080f50dbe1ba4aeb886116b60e046d24e5d9cba5042430c6df01aa394431f942b0cea59044304ea5ac2a59341b894430ece4fbc37484f70ef61de44c884e696bb5854b26837104ba3a143b482812c9a0dc4b0a825d05221ebc0d186df0dae45741b38f9504f209dc3bd87770a721cbc752800f0016050ca524b5b96022a9c5ae8b5b2c020cbc2ec8f649d4b172c3d7963d02f604f403e95309d0b13dc944877a84bb5854148825c9ca3008400980d099170734a79425dac2a59341b8828101ea097415d94b31d0a48646458ee51d1652ac3e187e51ca2188c12b4e5185022fecb32964d06e246e46458e8b29561f0c3f28ee51d4a449c728862f1ece086412c5219850209740d19369017e48629b4d6152c9a0dc414082bb01ea3a143d781a31d823e541c48f5d154e084c7b5521987122b0a742c2bb26d2050c0bd80d106320c741249266968f0dc437585210ed9097673b82812cd202fcb2681a32c0e0dc4b32825d168e46e47428f6b2c2a046ca3b9095205a03ec7d696532b8d3a16b2681a32c0e0dc4b32825d168e46e47429219043e084c7c2883d1eb948661c18bb69d0b581cb2681a306e2599412e8b472372194403f947717ca087c10982192b9657b48224e3f8426572a5a3c28101ea0354b188b4717f657c47b54b47850203d406a96311ed60a04b1880f501aa59348f28b471c7e036c90c81009c7f03d42478f7901f63cd212ece77050259a405f825c90c30a1cb09920a84bb0a04b2681a32c0e38fc1b891b90a461da4b0a91e52cca59ac06d825d10c206e41b282bd168e041422e96631d0a0a1caf9948b25f2103421f83b3016a009c04b84149d0b18fc328880d2bda10341cd843f076650ac05a963e90c33b043d7c1812cc1097614081a32cca59348f296072cd6036c71f83712372188c32896150236113c12e83652cde0a1c332948b25f21034b3181050f561ebc8a688610d163a12b37c0f5101a57b4206966d2cc63c42b36c03d25b559ae07f8b478f5645341c48b4684bb4da412e8366acd30e0c61d4e3f850203d406a96311ed60a04b32960701ea0354b1896692c9a479471f87c30f5a041490cce73243236941978bf6acd330ec5be8c89065e3daab03d6652cd20a04b2683710dbe1da4291963101ea03547b1964d05020dc436f87690a4658c4b0385052886188ca0887c30fca096410c8be4acaf060490382f8a24f322c7528e8b1ca252ac8939656acd30a04b2683710dbe1da4291963123ca581c71f87c30f5a0414b33d2191ce1599614c961482930eec0a491a08993) (q (ReplayFast.packedGroup 6 0x56663d59519a29a063a7ced15d2b3133fe7ce8cff2a32176484b55d98e2e0dac3bd84f727de45744c896909f57481401080e89ecb0554105825d01ea081400a800b00da01cc0698f651f263276a8c833515de038464e4f93abb2087cb324f659f2633fca8c85d91eca03dc77c4f939f263eac10e95d8aaa7055410582590e2e03d40d182b7129707a44a54f9d9f3a3e4c1088faa9f3f0554105871701ea3e7c15b95532be34ce40d655538e2e03d47cf95530e2e03d40aa820b1f3e0adc12c8713035a252e0aa820b04ba252c1b995f09f3f0e440d1825906d60554105825d229e3e7cadf966b04ca096c0ef8767001e1b3cb4cc2c506cd59ae38b825902aa082c8a781a31f3e0a2cade949301ea58be077962f2a1e123cb338e5cac5f09640aa820b229e524c7d355bf8ca61b6c3b34fa781ea543c24796671f4d3e7ea498717051603d438986f30df24fbca879291091e599ca3c82651f4e397681b820d1f3d393e209849084b30964b4c4901a2ba58ba3f1c36d2bae16542c9876684b30e4463887172b7e1f8c12c87788fc7055438b80f504160accadf82590ef619cc38b81550fc656fc12c877b0b8a06f412e890106da082c64380f5017e393c1938da484b313dc0aa81bd12024fbc1b687690b36188c12e820b190e1c5c05f82590fce1e547388e5d290e575cb518e728fc70e4438b80f502aa082c159890106da1f8c3bb86f904fa4fbc3b4831b22ba166c35689911dc91f8e63880f502aa082c159825d1a961c5c3f1877b0ce61c8c389890106da05540de825d0416321c07a80bf2cd6393e7a5915d01aa148cacc47e384ba352c05f871702aa082c389890109ee4fbc1b687690b36575c311915d04ba321c0de87e304b21f9c3ca94911c9e5a8e2ec83352051393e38989bd1c9e18fca75412982525a82480c9012d3303d4b4c82b8ad431ac4162569f8a421daab4ec1bd179157e629084c09e1b166c37b4db782ba36da750c6e526911c5e38b8e768fb31f640f7471786fa379c38b828b070e3392726c0c11c7f57e4a484901ad3224026ddc1850ea535561088f0c8e2f1c5cadf4b018d7e355238bc7172d3203d415c969918e2055412e81bd12020db464383912cd640b238bd69901ea0ae4638969902aa097407a81bd12020db46438717251640b40d183271b762c0238bc155037a09741b68c8701ea0d1c159902d017e1c5a643d38927ba1d9a38bc36d068e3d548ae80d51ca21c5c361817d03fa38fc771490182aa0e4448047e382aa3a8464380bf037a1f8c72693e7ab4a51023f1c155190e06f419a80bf06da148c8dc87690c461adc12c93e70fc51c5e1b683470e2e1b0c0fe831ead370db4a43569984160552b49c70b2d255a5e385849f09bd5a56385871527995a4e38a943c9b770e041c48dbaa9270dcca49415582aa2f92b46c3730d9e1da20b9c37306cd05560b9828902a95a1e0f883492931593631194ed8d6e445e43885011bfd05565f2968701ea05540d64d01ac9a44f20aad68704ba445ca76817302aa0dcc6804dff8a3e11646ff845682ab5a1c07a815503594a562d09294a2f345e4b185571819609ba941c01f003203a20aac25d1a96055494181732ae25a32abec0b3084555c61bc957d071a1fd48a694932ae15a46320865329d55a3e00e801701d95a36b438de6ad171c449205283ad0e03d40d6928329db5a1ca765283ad0e09746809117993a0de46944d0182aa05cc150968701b2526cada871d0692340473a4dff875e1242680c25d2cf63404360915310fa1e5489e8dff292255c41bc8dd89bff04c494190ab06660b246ff8df1209a531411b8dcd0bae445a941d2830de1340668083791c015a2690e84c4ad0f5a1c5f24e898d8a3a22b43c29d02e55a162cd8458ad071c9492046b38d661284162415597ca05541448172a57b1d4c95e8754aab715bc2ba867682b31ab49e1415597ca556c0b980f5053a06b2001c15900060552b40c1630a4614ec24c92410e4e140c20e91daacff1b748ab478ba27a44e4098878aacfb4534b18567bac6245949e2555baab63392b3cc7190ea559de11a8186a90f1484a435179827245e2b3ac0ed033d59ce01e80d2ace30b0418e417382e631c2b0ac64b0ec9584e29d9240ac170ddc1be8dbaab0b028c0c3554b8136061a0b9c17317c94e86140926a82e7582c0b9954b1bcd1ae61cd839f1ca24e82140c5232b0905ce07a817301aa02fc35c829501ea0a027fbc6dd0e9d05ceb0580f502e606b20f4c0d9038309fc0dfc163247d05ce35c960b03e202fc0b9825d1322352c0df832302c652649fe81b906c21c5c73983331bcd06fe6a5899103e209c4b0983490a46109417f8f6b20ae058ca4c8ff706c20d94161806323721da40f4865104da113c3eb9295205a421c8c284a5038206fc1d6561383e20d2c0b1949927fa06e41b087178e2e1b0a2e8c72d0ba15836354872aac171ae41488be4ab0b1944986c6db0ec91b0e29191b90ed218fc328930c8d735614672455d8d721b0c2ae560182721b1416a5585ac165614672559d8dba1d52acac6dd0ec956160d183791bcd556e0d1955aaafb0ccc1928d012b6a32c2ab6c00b01d9556e1bc83871c09095e12b95732881555e35494290e554f0e29086f482e705cc73a478b8d6e44d20b9cc710f1605cc07a91d082e72f940b982ab1bcd) (ReplayFast.packedGroup 6 0x5c4c0d39722ae5f140427d84c0ae4745f488c85f90be216642fb87470e865644b9797231aae0a2c53f8c7d28d206f405f8f54ae5f17c40d1972319de0e145a4572d8a664e7ab95c51909825ca627e8550ae4f164c8855725ae4a297422f8a68ae4b11b42338e14a7e34f0c9f84a8782aa2a1ab91c5970e8606042635469adb251a2b90c11308a95c7e28f84c0ae3b11ac2388a56ae3740dc87c82cb21295c660368204ae2f01ec38c880cae274284b89903ea2fb45f4b8ad1190b321d1c850903f0432083478c90710bf201b498385970b2617c42fb966d052e11540d58490a2fb44642cc874722fa18ac31690a1207e0834838970d2e27086478c570d8bf201b498382970bf2165c2fb87470e8616fc03692d7040e4c1c01f87190516593c2638c6318c2307428b849702724f428bed1190bf2164c2cc87470b7e40ec84c917d041a3c64835806d040e4c1c1c78fa6a64f40fc10c90a0a2fb40ec10c9098a2331d0c3a385f70b3217c42c985970bf25c3488c857f0e6a1094862911322fa431436390a1207e0e2c01d932703895c46091811708a945f681f9113214200ec9a6917d075944660d5911917a65c445fb845f221643c4318849305462dfa88cd7110c560e2c39a9119214e412486482cb00764c9c9a6571197ba2f3c5ed846b221643c4316849305462dd2b87c3a521895c362fc87430b265c245f5570b8a36491c2a8570986da1d9ab83c519226954561b781c92a295c1628b854122fe44e2b81c35b2c2d4d2615d834126915c06325923aa74348eca4d863f27415bfe1b6898cadfb1bfc87756fb86665b42b7cc5c107ad5bde31f93468edb1944373876ca7a34f1436393d0adeb1e5c1c655c586865712af5c5152bd5531e1ae94c6ab3f051cacf55bf86e656fa6dbc3491b6d59b608a966ca9b30d44a6c54dd8496537226dc07909b55bce0169036a903142ca4056f1876e050401356ef87063292b76c381071232e2b75c37d06f20ddc65c49798a4a25e2b74c16b0f5154460a386e52a2254f2b73c52b0a5a2abab72c5cb0e6554f61aa953ca65b04f499656e38a5614b42948b58adc316841e256df8a5614b44f156ddad562732a83d50706395b6e41b8546adb3005400580d0aa13113ca8456d7a352137ab6ac21d041e4192b63c24d0c415b16b628eff2d8e3c4ab69c50109f613129ccc3710ed9220e9cc8882ada31524b67c4ed07191046208839b076215f20a0c49d02815b3624e8178ad97143489556c9a6ae098c22a56c5ad8a42ec1f390d4ad8f0f9478256c587da0fcc85656c394de117c530532d89424cb23cfc79f02a5599e0b595dcaa1f599ca8789ecad8346f41de87850b420be2b57c5950b320bd252fd6af14bd5afe2cb83c29bfb1c043828dfcad7b37840608a54ad7745fc3ad56b99fea427c1839050ad6f0dc4a15876cad6b148c22854518ac65142b59c6450c960f12b58c9cb2882275a0cbc52d032d5abe22f8a6aad5b07340284141857a0502996c2bd26595aae1c08a12ad534c6c26182f1098103a6006800b01d15a9e17c82f706de0772b52c49f0e36138a840d08121215a8e8a69440ad23433c87383ed1e1555fe2ce83bcaa131674a844af995f255fc555832d153153c60a18050a0a701bc02080a4a05302fc80fc0c713ad406e020955c9df30b94a784edd985e508451b4ed78a52151276acedd1df23b5c108821d1da93be676e821f042a3b5276bced7042e406a76ecedd1df2083410c8ed49df3414c1078ef89dbb40a480f82131db959ae0cc8186accf11b422f89ee9db7599c76d8211043a3ba276dcedb042e4072b33d0391e26083c834562f8b421bbaafec2bd027a04ba039c16509c101c603880732bb955068ae954106cd44ee89d838cabe315ac2af86eeabb301c40348186ab2b17743a0557f866e0cac5824af995362c4c1978af8996b0ddc65a556d8b6a48baaa9c377159d543e2338bceaa0f0bdc35494a3ac4e528aa52c7f30a9151e61bb8a3ea89715dc2b6872ea787005c005814aa6231b44a2552838aee159437a523b8a42565290ac0c70c5e57f4a20516f818e18bc12b4cff99fe067a8a7c52123b61da27d5c6c522f13e9e1898f949f3f164c2cd874c9d13164c8b74d638b461bc2580cb011d12358a580c6c116013e4e017923a9ecb4a0c7d5857c9cbb17b43a94cff82520d9a64ec28324292e9ea528bb7174e0c945e4431586a655fa094c3150251252e7c380f71f85247e9888fac800f01c40038178919b48940ef859f0ecd1dce006956c8e2f003400580ea84b31664aeb415582aa082c38b80f504b21dccaf882b68ee70e4412c4731a296541c28142599f3e055410582590e2e03d43b9826104ca1cc415b894b03591cc60aa820b04ba453c9f7876709ee14842d187310ef11dce07a9553035a554c0aa820b04b21c5c07a828b229e524c3b987790eee13dc9f7950f28ce123cb338fa728f239723b9d55301ea1c5c12c81550416453ca49828b0ee656f4b1747e3841a40da3b9c7171f3e0554105825906d6453c12e871d2bb21dcc2b0861527de4f0c3b347738e2e0964aa9828b02aa082c1b5914f22ba1dcc3b39691119a0e1448f47738e2e0554105825906d6453c3918f9f2aa60a2ca4987e31eca03d407795d90ee63e74282825d19fe1d8464e81551f2601fc0be831906ca09bc05b966581fe))) (q (ReplayFast.packedGroup 6 0x45481b90e903863dda2d9c5990be2165c2fc852f007e431415c825123de40fa1d3c597218a3c643a385f703ce428401f85f90b321d0c01783e70e6a40fc88987b305fe2ff201fc5990e8e5c4c3a185930b2e00fc8628393191e0e9c2fc85990afe16fc81f9113221606bc106803b059618ac312862d20e2071c96595b90f961f448878719100a219c1d690df0d76155e2d987808913456c0f7403f8a5e12246f685990e8e5c4c08e803f0912079c1d385970b321d1c3a185570302593c2638d590662131c541846f206e424c1678fd48aaf060443a403f8e8e17dc2cc85572e260484850903f041a21d401f92d720e121d62cb8743218a444c2acc4a91fd5155e3a187470ab21cd42cb85990afe155a432c5f72629202601d81c68aaf40fc8629113214200ec165855710ca071a2acc599207e14bc2fc85f10e8e428410c8f1904a251d2244c1e7074e14bc2fc85970b2617c42cc85f70e8e1d0ca21923b2b7e0a043b2851d0912156443a8a87101235040638461074a18bc7b7934121692a1e235910b21e240fc99382532682124c0908ebc90eb202469f80c708c218bc7c3934121e9202619895c68ab3156463d8c2108d65c6c09182b88ab35c3c5ee8c1c8913122460c8c49188a0e948609083059640ba244c4891a4e37540de9214891315643178d231bb206f42358489206d156685e83a51a4606f481d41e7874e14bc2fc85930b3217dc0f388091ba22f04a21923b2b7e0a046908dcb1886371c09c81bd018e18bc7e885591ea120260f383a70bf2164c2fb880917aa56fc1408b73150e2f3a404c7470bee164c1d381e70bf22f745cf944321422f5419588090e2621d25cfcd392b7e0a0460d8d33150f18bc8854875a8860df471748099b1e510c68841e7874e14bc2fc85970b2616642fb857f0e8e1d0c2df85d3150e37245e581e7173e21d41958d1083cf2f2c3a385f70b32164c2cb85f90a5e0e9c6e4880906fa079a404cbb1064a421c853902d0c5618b499b41e797960e9c2df87430e8e17dc2cc85930b2e17e42978dc90afe0cc484390ab214e40b41c986bd0c5618940d7934f0ffe20243c08bef20ae079c5eb84cd17a52fbea92880d27ee3eb4845827d24de42a25ebc20f0b763bf4433908a97970e9c2df87430e8e17dc2cc85930b2e17e429785d3150e37243898bcb17de2f745eb4bef8bee14bc1be8dc897970df469d4a87950e372243ad087214e40b4315862d007621d2543c2f902620ddc5438bcb2242453441b837d29422f4e5e987190e26389a5e9cd890e2236425e5cd8b0576442cab1862d18b12a1e54387191b0d2a1e54387130a6a1dec332913d0f861f1c3c9887f0d1a4f8422e970b1b092a1e2b187330576558c1be8c5d0c5a442a1d3c52f0bf217c42fb8c8f074e2f4c6e7832b1b1a1c4c1be8e2c874f165c86283a7191e2a1c3a187470bee16642f885f90a5e16fc5e5871905760bd454490df2e260f8c878812125552f2e81f9713041a2dfeadc9070874f2dfc1d38c8f0e8616642fb85f10bf22f2c78c83e717de2ee45fed0df251a203480b830320e12fbe39a82ff22261ecc81f4bcb8e861d1c2cc9591150d2dfe2cc85f10bf214bc5438c8f16fe54f45f7832b1b5e1c4c1be8e9096ff54f46f94a878be217e42978a871a562ea4647832b1a3a1c4c1be8d6a950f1d0c3a385990b2e2a1c5bf84c703025c4a5bfc5f90be214bc5e58c8f064a2ee4389837d17fd2a1e3a187470bee16642f885930b2e17e42978b7f150e2ff462d8bee991f1d1c8504bfd8e861d1c2fb85990be2164c2cb85f90a5e2dfc5438bfd1be6316e363911297fb1d1c5eec33121412dfea21923b2b7e0a045bf8ddb1a5631346e78bcb1be60e940de902e96ff2dfc5e98d371c46316c70a8331027206f40638fcd0ab23d2a5bfcbfd17522fbc5bf8bdd0272031c1d28fd90ab23db25fed0a1066243146ab83a51a852a261b0928d00f60c62543c7430e8e17dc2f885930b2e17e42978e071c562ff42cc90a106620cac6b48dbd05f254f415d8e8f2ac606045fe82b92e22394c1d28eff043240ba297d17d0be21d0c2c997090bee2a2471587470b32165c88c81a715163bdc81387190e263a74757852f191e3a3c26381ab02622a1c236850d28320632647ca8922fa1d0c2c997090be21d1c2fb85992232069c77b90270e263abc38c8e9d0a5e38ac5458ea30a2211b42a18837229a508cb188c8f1ad20dac96f50279c562a2c6de83271ad256440d58a8708da5c82751c1ab1d453bde8be85f10e86164cb8485f7151238ac88c87470b32069c5458089213a409c77b95911ad20b3c0c08fd6acbf14642604a89acbe5c9c3a187470bee17c42c9917d2e1a069cb8481ab151211acb8a565fae4e1d0c3a385f70b3217c42c9911922fa5c340d3970903562a24235965f04323c64ac89113059628cab93c1ab0e8617dc2f8859322fa5c3423781a72e471244878572189223c2ab8ac49121295c36b8481a3164a0e2471787130702363a785d0371e160864846517dae2a5c8cb908597218a0e943a187470b3217c488c917d2e2656446a190a1207e08340de970d20e15c863a187470bee16642f885930b2e44648be97272e465c4cb9097312b221b1c69b5721823e0a8c62d86312e423852b98c7430bee17c48be81ab150e5c54249972521d95c8e88c85990e8e) (q (ReplayFast.packedGroup 6 0x3a765e7823512e92f3e009801b07c21f544ba45b78b6e2f3a4dec5390a0526c636e839b074257e24bac39b073a136249bc5391d39227e1ce839b0bfa027c20944298a3650ba039c07308520e741cf839b0742238c2a7854d0a0521ce421934c885310a4039839d0736238a253ceaf2279120e1a096668853048c03983e1092211744c88549106e10a48a6889d1232532c1bc88fd054a257a214d14d051e2274a6588fc80e701cc4c8802592d200941ce839b09063d42012c0250852153c8784429802600844b4893701a6227c7c1897312fa145c218842928c621cc43e8795227a129c27a85272295227e009802112d224dc06989bd004a25d444f89b1018212047bc49b1913e581c4d84e9d873a0e84a2e49bd80e63a744c84073804a145c0398f6f137a25f41cd8837229a44bc751913d292a44e4a318131016e1adc31184c9130d3dbe4be8f6f106e453489794950862518a7b7c0250a2e01ce2a385270a5a14a41ce83a100e53bde1ce83a11196517446c49bd804a15244be839b106e3a8c4de4e5381824e32715c39d0736180c05184129c4f453441b8548937b3dbc4ba40a1873a0e6c0504073918a01cc4c549af8d7e5c124bfd4a510f925f61cd90c492ef153c715493788ee394a012c02512d1228e8138544804b11741ce839b081e10347e885fd004a027c2bb87570aca3a74377845d1ca60e6c49b88a31152225c35f8ef72195228e74e89370026008422e8e5301a615dc3ab85650dde228cae0897e91470e6c45149378026008422e8e5301a60e6c44f89751147030477b8f72804b11741cd839d081a3f442fe897d081e1d5c2b280250036004c2bb8021137a40bc4d78e2712ee3bdc04f88a3126e034c060825d0d821bc47b8502facf6027c49b4fd58146181a729c51b1ca53f4622e839b073a25f4207809f1fa2394c28d89372cf6389c4d74fd192e62274b038996926f228c12e893692fb11741cd839d081a103c7ea8fed106e45348978f6f1fa2525489c9463016e188c22a89750d7e25fc04f85fd112e11c44be4fd588ba0e6c1ce840f0a4e3f54813c52913153fb628b85449fab05f4a1d4fd1a29a44bc28994949f9b25cc23289969edf453489794e522793d4604f840e9e9714ec0394ef7885a10ac8e14eafa2ca518a751d14d225e44f425491389d3b0e6c1d085191d3a525c2614e9d87360e84b2f4e53873e0e6ca1784530c4638b605b91c29c5715348a54e27873e0e6c1d0851f0982584422986b70c464a22711c4a9075938562058dcf8d4618326e3c55f0ad21972045c0f70115364602b802d288d363e37593489b1b18b46c4c50b0eb9361602191368bbb177455485d7155535ae26193b1098935a639e8baa9ab31cf43d945dd8bb617745b0483f8812165c41f4d578a6a124269fc5cb106534e638a84de9a671a1493d4d2b8802047c8294d119c6e38444b985e70af931ee71086671c35316e0d582b698b31844341863283171f1c0c54c1b86a2488a400c80124b9023601580fd01192ff61f9929c97df4d5c23b935c97bb0db43b44bd780da010411380a497ab1684b834bd388ca18aca4045e38b5e178a5e7c065099e0f325e5c599046e09940ed48e18e86487a433c5af254d218e31694808fdf14b4a4041e78c1a079c2df86088d970dc428e93d28b1f0dbc89f95930cf1154e118907082430484365822f845e41c226cc8e121bd0c063e6934c82431cd43a18c8f0d960484180820b07c216fc862911321e208fc4708f1921be00bc946901706061ecc19cd46f207d0c0622e823f10cd04863658301024241c411891c9173d04861808121173e08fc36541218e86444c2c783e1251a405c365820b191e00fc2df8735207e06cc9ab91bd094a04841668feb07ae0e6c38584d9179e15f2090c30306721fbc09087fb0aa5163e64783e1251a405c18186cb041600fc39a82cb0b1e2f2c1e184a5067204863f887ef10c61fec0904bcf883a12d25e5c0290f652ec626c939486031b2c11f8f1925863e0c39a8743191e1b2c105822f20e2444c2df802b07c251bc81f83010f652a1e17f92508d971b2c543804d00861d1c2df91ed07c256045cfcf1921be0fac8784b7fab96084c1068ee2950f1b2c00585bf07c22a1c8d988e391c6437a543c03f0b7e0f8498f486585920b2c7f646cb807e16fc1f0860910ca1b2c35188679e3243141f890f08d971cd42df8743007e323c432886707c218241e183c10a3e3c6488990df23924a34838901704260c0c34f8a8708ba1b2c2d9903f005a1eca543c03f07860f0428f85bf0c12323c3a387430e6a47b434f90d321f21b2c94691c90b66558483396f3206e084c3d9486791c23c641f5886691c33c641f390c490cb00fc2df886511c214bc471d0c507c643c2470d0df0b7e0f8495948dd883a115a43ac8e111c60c9446e486587c2219401f83c3191e1d0c88985b3207e0b2cb369071041a54f45d14867a3da43c2432c3e1007e0f041e185bf0c121d0c297851f0d3e06049dd46cb807e16fc22b93950b56107438592048ab708dc2ad45b384c64c6a2adc2632a5114be205823f263d0486365855b266900fe1d3886521be1d1c8508743074e047488985990be217e4297803f074e079c2df8597218a0f8c09087cb0ff61cd481f803b056e09c43d9936f05fe2dfa090c3a7007e164c2cc85b30242) (ReplayFast.packedGroup 6 0x22141c2888a8027224c1b682ab004215cc148824f06ae069c06b845d03562644091856500261dec3bb839d09ee149c6ab899724ce48043b580a303c2188c12085d30d1e217c3f988429127069c06b845d035626440d18892921738ac24848eba3364542449c8d70a5a14340399419112522ee45d890d124a44aa45dc52b0a8e20dc8a69423070e23b2421c50d0a8d10a62969420873b048c3bd93410eed035e0d380d7122606ac4c880a10736035c728842908aa188cb7f839d01ae210cb7f80731215210e48980d6873b50841ce44298a56269a1cec9191155035e0d58991073a25241ce88430026008406b8960873b0e6c1ce840d085222ec1cd839d081e4b8c81b85730aca1974009839b004243d406b914b11d63de249bc52b284122ee0d382990852068c00dc021003603b445d8fb492573c4410790668af722fca2088b088530f840d58991073a0e6c2068fcd08523f34340857b0ae615942bb8d1108ce227248cc50b11ef1e3c3ae48eb84a623da45dc8c51232038444e4895930603044564123824600944c84123926e0df44958937024622ec47588950a1a255c2958963928a151a44ac37d112923ae0918937125623aa4b0c9671eed22ee49b81a703420df41c488ba824724ac091894992e6117c4b44123929210a40914949913a24ac2338972926f048c05089a691d7068c0d388ea9257048c7b98123014224bc039892b0712068c46b48e9a81a431a091c5730ada19dc0919334917b0dec45e4123804a23a449b812312912556a0c9440929306b424785232bf524de03989a1004a2644286893711d21174332836d0a4657ccafd91b90c464cdc2a3883b0f261a2c4cb4945a9be20da49bc1a7004a123c474492f80e6271a495c97712c923a601289912be61a247b7839d073623a2489c5730aca0e7c1cd8e5108a61154291865a91d714342958547071220dc44294df117d23a6207856d0aca0e741cd8fd50819237e1a593fc9147093cb4c46898142265c344932711451a2645181a31dee143423886891076150a344d3351362228c1ad84710f261a2436f81a31dee14344c3892f11935064b18468986da1d54b8487690ba6188c27b96210d11228e99a89b10a1a210c49b88a3135625ac4b085291c56151447488410f2e52744a4837b2b6a2322451d3350a1a210c49b839b114625b42948545218a20dc8a696312242251449548a3926e38ac46f896311d6143449b89130ff21fcc45148df92be14a471593350a1a0e6c2a290c5106e21048a68797122658c489088df128b12a436f9112922738ac29f949d122606b49b489449247123c8784913873a0e6c93748ff80e6248a479d72508ca5c7244fc34d22f9028647980a1113e25541c5853f00360084a4f80ed27464a747b748f392aa227c1c583d8913f028444f8f6e903b207441d40a181424cd47b98972912722aca11890a81434cd44aa850d01424a0ca20914d106e4e32050c0a11316224a478d6a3106d224e212801300422554050889301ae0ddc47880c71f05224e1b8864d0ed613dc9fd898b06ee0de448940a192aa143476b8835106e20b48a6882722425244a20837702624cd494191e506e20284326876b05420a3c47982a7112523ce2b6801b040a0aec1a086f929820c6437d814d06f6452446440a1802623c444488ff05760d0424b82f72c7a1adc05084ab074a23ca941d28306f60de4458949f11d94a0e1b992d70c9a5a7c9414f739ee6524c35c539b86e61daa1d0c539073a0e849cd53a9865a0e324c5d1dd13154e6e0b59482a71b4e3499b8544a71b0684a4d938d02ca058ca254955a736069c4aa939ba7364ea49ddc8c505320e1448c53a987b24e6e0d1895ea71b006c010853d293e59d29a0c53928954cde29688c4a66b01cc4d048d780e6235a993c1a711394c7e05b818ea62b038446252df873a0e847a552d786e619343b352ab86e64e6a7b9c47f0a463dca953d631275212ba94ec5fd289d4a2622c86a108a549ee199838ca4df0474091840ea4bb19349f7521583ba0be288cc369223147be2919632a3931b7c1b882f6a2fb0aecb0c40a1890a02828bcc4cf2025456e29084c2a29742e42188f78a2330aec19e82f686a70d4c0e482f8a16b389ca20496792ce031c47950ab8d360362854c837225e4f12849c33107193bde293852b0a5a14a477b4fd188ce151a7a8c6e5299d2556421895508530e741cd84851ea1009601281ab12bd00967b7842909022f3c29a902f108600941bc877b0ce2248a7b9c39f07364ffa5e7c37d134d25de1be89c691cf08e40ef4429835225dc1cf8fd10a3a0e6c47384530042004c214865701a1239e4218969073a0e6c20788e703022f3a473cfd11ee614742b98565212619741b987690d6e0e741cd840f0ada06ac05186070d96239c4c3895f125e0cc48bc50a7a13e42242678ff4a1270e741cd840f1fa214749b9876b06e6028c15c502f8a3a409e29a85509fa3210c01289a09ee70e6c1ce8f6f12ee10327b8c53309bd3dbe42189689d5f1bdc3aa492591b203844924ea38a66138208fc11f09212f3e1cd83a125d125f628e89758a661542421cbcf12ea08fc421910507ca25f274ec4cf1e8d210e1ce8975179e210c116905c90870e744ba8843030a4222421c39d1d3a40cc5e78975047e43540be818120063f6c93e884323d1))))) (q (q (q (ReplayFast.packedGroup 6 0x5852167cfcb20260b3c7f749c18c5a11aca4048d191a21b0445b498188f253f2484c1b903662416af482f491eb260448489050c5623d24c0d2d9138218bc4c052d98c6218b44bd494f92a218b44a752b5a56a270c49d86c513694ad695a89310d7e24e28b8c3ef22e14afe193902ca56b1b0436389b292df4f844b752a78a66146424c91350e8a138a951c32507194a7e8a6912f27d6594a941c4770aa123060d292831181449e008801f01a2524c893528386f64a0a94ec51d295a11f432593bea50706ac4ad5273a5b240ca937c497173549ae05195c2a4cf0dcc8ae493f864e0cc449f44cb82d6132a904c6dd226947e629c968aa3b7142c76b51c58c721dec27b84ff0ed60d8c31051a589f618828ccc90b0eed464639092a4a2fb19c43be514f94b2452e236846b14ed45260f891d298e711c46395145891e124420284589fab11c459e4fd1802a002c0694fcd9ea246f4a9e4f9385764f3a7bec2bb06820bda279c43309e612b27b9c24b2ded3dbe23685489ecb16548c64ef7a82e040a772c7210e36155a728c50d295138ae22e902e9c5302fcaba94229a57125c2a1929f095d1e2e8a6912f0f15344628e85330aa248ec36e970727264e7c026944c98f74534897913d228a1d6a5fec5350a3a2f3e3bc89ab0ef52e6e2888139254d00ce1f88032963b16fc3588556914325041c088c0904305544504677907e16f411f85930a5e19da366c09d012e009a33bc6150b7a19dc92c92f90b261b34410884f0d9e45744a4484f8ed213dc3bc915d11fd1b3632c865b04d209ac8ae88ff0ef213dc366482184d20db415c43c987d211cc41083c88bc7160c02c821717fa213c2f14a9b8ad20d0c15d856b0abe23b24e3c2f9263613224ddd523282126c61b9968d2b7e1dac3208556935717143b586150af9269e389936c934301d48da499b8c2a171c2ab4997a3d612cc37b408b80aa00ac045499188aa488c81b498b8bfa1d2a078c71301e1261e28385448e5f480439749838c2e02bc211401380264e824bbc0132de125ce00996b692db004c714496b802655024b4c013229d259e009931082db004c0b6496580265a024b0c013257d257e009969292af004cb4a46c380261b0a4aac0132c7125260098ee4925f004cb2c49258026553a490c0132a7d246600993029227004caa8490d80265232485c01329d5241e009952e91ff004c93548fd802652ba47bc013279923b600994bc8cdf004c33748e78026509246dc013254505be009816e91b3004c8d248d7802650b2469c0132869233e009943c9197004ca1548c580264eb2273c01309cd22fe0099208917b004c8ed457d802646622abc0130af9009e0098026872b0e542ab48a9a36615a421144bb8d3e12ea3cfc057024a1e7c45448bb80de4ad22c2c585238a47a245cc2351a5522d602088e68213142c29588f6808b011408448b18a1e4f42456c043077d22ae983831d040122a60169272914f16bc917489d9c5e34ecb3d8e24910b2c945728867acf62c72046c5c3046256e2019c03323f2023235cc27300be219a344cc7b199515ee2df87288233046406a43a797362e741968baa8743157c394439f86ca0d8c179439b8c1a16fc1d3860880c302a4030412395362aac54b8aa301430ccc7d54025804a02847bb842b1ed902862178431216500968748f7d085a42f2009c39b073e004c091802513221ae40508689113a233c1d08837107645343c988d70a1a063c05b88a7110a22a42bd852308b2114c311845d08f61a3c2eb88bc9153227409188a7110a004c1bc828d1169229e01289910246227428683a1106e45340c780b711ae0e7c1cd80c1282222fc8c888b087430e84091889d11960094a5089908d13004c091802513221ae4344837b11a50e8635c83a10246004c44e8377117122761bd8012912f0cdc1c646b9979e004a091c1a1034a048c96f86b906fa004a35cc9910a1a26ec4c886b9112b4604a5046b9915a26440c794230d71224e0b1888b86824cca40dc8291035222623896d0910f1bec8a446b9925e2254a49890c8aef11c42a44573a5da20da091c12301b115b638c88de8acb14d43ba40138026257a1cec2191f25004e0d380131139006e19e91d28027004c14585730ada15942bb81a31eca006c98a8fbe80370e7400981ab132223fc49084712926123c00d40d78a563f42039c1310319008619e9332802706ac4c8850d1116069c72881a30026035c22e81ab13220e7c1cd802111122214454888700e614b445586b9114e17642a38837107645343c994410d1e225c311917a8d73222435c8955112d00860108892915f58b441b489383462312010c8af0346035c22e81ab132214b42a38837229a008445d80a1112522eea0889068043035c22e81ab132214b42a38837229a22bc0d3838700420a644cb48af8346004c06b845d0356264446c88af11b622ea46cc88b0d0223642ec899a91b714b4a0c48d9834e222c2b685650026181c7288f85017e23f245dd41111b5222e0d5899101ae11740d381a3113a1434344888b1127243446c852d2835222e0d5899101ae11740d381a3113a14342958547106e45341c494111161217e10f821b1dc50e760d193ba86af17f43a94013834e035c0d582ab1216004a010c88b282223b2009c1a70522035c22e81ab1322004c0d1850d1176) (ReplayFast.packedGroup 6 0x25da472c01112e5104600884108e63004439848db802225a246cc01112cd05b6008816c91af00444b248d380222582467c01112bd232e00889568d87004436148c5802226fa460c01112a922f60088948916f004449748b380222492452c01112192286008890a9133004447f4833802223f2410c01111ed19be00888ec8afb004433745798022239a2bac01111b505be008816e8adf004446c45678022235a2abc01111a5152e00888ce89cf004446542ad80222312154c01109cd0a9e00888328547004445e41b7802215f20dac0110aad009e00880268367018c929411586c21d8c35a410f93021404b224019806e4b7a008c011036e0ab447281b700321a7c4104019803206d483c8011023a043c00c81b7022a1a640d9820f1d960aa479041b3836a06cc8108f990552411a08ac1b503663b7c08a9073041e3c6a08ac21d04223bb2011c3710de900660db801900461a644104023802206dc15381b32096008c08a8f8904a623e200cc2a3002204342a581150c4606dc15381b300323cd445088f8803300440db82a7036a0aa400c88f88a9706d40d9902505523e6a151c011036a06cc15190250552043c7cd42a9802206dc14d8914854706d400882a904a6045c15142a9802206dc15388f885473b041078f5c836f00442ba856f0ace06d40d981b7052e0aa415186791326152c45288991db6008c32d86090af223d4342847b125640da452c011036e0aa447248a19f86094c7cd4899925206de4ad8011036a06cc08e81a1036e239444c8875069a228244cc011023a15bc2b381b5036623943038eda836f00440d08293036d095e0638256911f431c47490f307e63c4243acb7f20ae40b41078efc904300440da81b3023a3b6a2bcc1b5036641e4824820f1e45152e08e8010871f083483b41b9a14a415c108902c836f0de41bd88b2833b41c481f820f1e31008e0da81b320f6412c1078f248033094c7ae4011802200641be89a2803f14cca564011a776004414c895a80334eec00881b7036a19c41438019003e527c0754011802222644ce4011802245741c7895a802320841c5853f277622640dc81ad00220ae4b438377111e23bc4a78e2880232264410853f071606b49dd81b3051223040ce80111212008c43a929f2ad1004629f838b03660c8c0c1838d0fea453489794952272518c05b86b70c464a1c01180111a025b4c6ff848f12de40dc45b88a4833b0e2c2b78567036a06dc2bc81b90366526499b81632ab60c8c1a081830de20c84143838d00460044394819d0fea131c9cf8499229a44bc993887122a634042a5903691834eec410853f071606b40da81b9267252641bb894090432304410491584e624529dfc519090215429ddd3bb277e23040d653bfa77e068c4ad53bf86f224529ddc38f22b9466e2388862918f142c8cd93c49133231c44c53ada636012c2634c69a922508c6344e59a92239629d0c389070237129c9c80d2dad4e361b686c28113176c04483f692db07444b6532380da01042d1932286230c441b35387824a01743bf4d9185824fca180cd9104320c029a0c7fb24f9161610d8584a64f0fe417e52df824a04ea034c069021a08fc98952b58e1a0b0c18e418989fe13f48ef81892c8921be2a8818310dd4ac629086dd2476191431c87690e960d842f2920d0aad499e01f964aa4131d3c0908754a39316542c98764900300bc4005127a6421152750c3552391385629c8e149d131bcc1a687130cd219b44b3874e92ab0d0c4aa4e23a2ba57d24c0c51f130119de34a867698b300e471149278b02316243ac92710e938560b5968292eb14644ba4b1d83722c72348c6911d11363e2909208991714649c94be786e2363a4c1c23f1c291db6291876c9013164440448e18b2a2382221c443130522d62cc88b4938b190ca7349c388024ac24dfc5cd2a6126e613296c8936f0d5475049b5869a59e24d6c351191526a629c877d1ee63b924bdc5391dca1de24a8c36d179d251e16186b4927f11c45f3493d8582057418c493b8182470a463d267118d24e608287ad1076152249ac183098524ce295941c926337fc09896d2925b453441b94b492530db48ae4927927e24a4195892691ab128c9c348d188d254aca4848c781ea449c47c80bf1f0522de233847112f51bde1a6966e8047008c49444cb869a132a011c0230dee4cdc993402380461bde1bb89268047230449a86f7116e008c49996cf294122de0da81b90646526237bc8c1126a24ec37b837b11a11bde28692ed10fa1fcc76b83771266249c9938023a5be0df449e40119182235495a8011126a24ec498850d25da21f41be87f3127a3b5c4c38377126614b449392df116d004646a80230022052c46086f712a226fa37bd2b50ace15e437b8939125a14344da915306f621f4463837d06ee1fcc4db89471dae4b7c4d4492d82723f9a46ac9ad125a26d449d9631229a20dca5088d5137124b649689c52cf6270a4e2d67b138a4cde0da81b9069a52624e2c377128d270e1bd88c6935b23044df893512a359ec4d648d586f60df41bb88d5138a4b7c4a849b3a7da154249cc9c3127259ec4d953358d4209ba993c37b116d24261b78908a62b44ec8a15287837206cc9435149867e4522988c53529594c0e29a93faa5f345fc76b52ed8a161d6a96fc1b5037205dca3d52d98a46)) (q (ReplayFast.packedGroup 6 0x2bfa58fd3df0a052bfe539828b134925c689c80b7026253b24aec50b0a8e45fc8ec462d8c5a37944ae81a312e23a6c539825d1aba1b041528adb190125c653982a512e22b642148c0c8e03320c3808c3892bb257467a81a3070a2d424aeca73034625724b8c38516712576152898512ba303456d941d0d6e11b4b818ccc92bb25c4236895c930b14b459c4971870a2c7c56096032e052576a0e83851581250e236941c8c5b2bfc6f281a30c5a250c73347418bb20cd43a049439cd229cc4a189711671250e539836b167225741a284710a1614b41c28547106e44bcaac894292bb0e141c08cae8c5b068c316895d071226125acd32108b118b61ad8a7302aa18b414e80ef25ea2ff474f80b716b23ed42488cd72b7a03c49ed86f30bd647b427b84ff24b6116266bcfa51f5a335c109840b1d9918b63168971070a33da6ebc21f1de1335e7d68fa5042a3f025c8c163113d2bfe5c88aff1bc92ff69828b3895ff29cc0d182a517fa391c6408aff2ae653a25fecc6316724c145fe8e9e98c7030405f8c6297232e446fd8cf703460e145a94b9194e6375c0d18cd696b32e441c28aa492bb25745ac4cd799ae0e1486351fd88e247f26ebd6071bad4cde2ff874ca6170df41bd8b5893130dec4c452bfaa2a0ada48ac91507850e4e1c993868abb0e4c2ae4137872604da004c39300111dfe1c9877e902f0e4c40b478187261e023c4c3930f111e0e1c98782a5630edc26351318902409a894c5d70e7d335e67b960719ad431e5a996071659143e28786c70ebd3a7e89494949c9310342e5950099fb0e8c2554cf986fa3a7a64dc83710824facb7a4bfd88ce38ca57fd4cb2922318a4d8c0b71bfd269673494c318dd1cbea8e872e933f564c67f968f0589266622e8976932b11c42338e48931f151c2958e6e93130ddc57f498595b20e1c5ac49718a5a0e148cd8c0c92bb0e1467e462d96a611c4285895d1582149c316877b0cca44c24a1c94319f12576560919b16a5250e8a88c9a815b02b41b34917837a4afa48ac00f094524161aa958c91f70dbc0e482bb120923c69c8917f130d230eb3e88369137074c17a48918d6e21c20ecc1d927124eb2446c8f129690e661d99426872f172c99b4393934a26644c7850d07320e5c985839327a6431c4cf895d1362223444843938726245c48a90c71286230c4c7889b23c62ff423880db12e25b2c8ab88fa922f4fb49e688c3132a527c1bc891692870684461490f893e06d21c9c91527a625744c78529279a0e4c4c289891c2a22461bb8942911b4f34461872502ee47e44c24393931e1adc286839307324ac4255882b104e1e5c41b93a9218e263c29488c3279a0de44468577071a0c8c487949f1329223646193cd03420594448888d0e4a222a4d2d38d134a500c9f453eda7a625729f4d0c7122b24544c750c7931e14a44c448c3a18e230a9e9d0c70346230a9e8c539121a50dc3bd53cf8b420ef29e6d38d13494eee36f83711ef924562868914a18f263c28690c6a71b263c2868399072e14ac98553398a420a8c3b25337a33a0f7c03a923e920723643a685f1120606d2986c71327b613f499786f90de619b43348567261a06d2997c2c328ad4c9eaf294430dbe0d542b387150e9d4be6a2183710dbe191431c884ea5bf24a43228639259b1c5438581b4a5630e6474352878a421da43b283610ca218fc45088ff241a22f2941c49f2aa949a630b876aa4a70ca47d551c58cd247128fcc4990a7a138a8bec72522f947ce0b291f8a33311ecb31416f8a7605bc0cf51918b361bd24dfd23f135601d405988b301d9263e4df898ea2c70ccc444515d8cda464289dc7252b61431e1cc83970a5a4c2a83cc50b25f2454248ac399072e4c2a40dc521122912b620490d4886710cc40d84aca0ef10740da504badb246d248ec533248124462b780270776130a487c911123a581448750478dd6455a7cdc6cf0af93e6602491369ebb0f5c8da855f00160f02790c3c119153b7e1eb93951dbd3c6e28c855109fa1b7491d972b22c61312776c5cb05f93b961df83bd00164cba76fc66d0ac93b2e1de957f0b421d9208bc11725393b068a9833322753a9e1db94329d1305dc392961297fb11a45fe4e878d8a2e6a729d14d29c538b615d95b29a7f0aec1a093e892ef0ebc4bb86b72a725cbc3118e2d23bd26fe4df81a511852ff61c98397292214547294bcf8a364a0a5bfc72509c92c06181905c9537107c2b749bf86f606ac4ae49b187260e6435f850f23e64e424d5c53b273d26a61b4920093470dc436f9586933b339c0708b3c9177172c45d499bac1e49a24c9c8b3033d25ee8528f1f042641da06bc94501ad25de28f9579227204c443e95c9259925ce28f86dd2e5e1304b08849b12df18fc0da49699602358474386c71d4d259e34e916a92cb1114abf49618a5614b45a740d78a12035a492c36d0a4624924afd3210dca4d5a4adc2490169255e0258c8892ab090c143410d821a55724a8c17f09c9253e238941c929316fc297803f1305250611695b8925f166c30b81b4802300449c6492980224ac2492c011179d24560088950921b00444bd490b80223a22484c011135123fe00891988d9b004436648fd8022266a47cc0111dc923de00889aa91eb00444d848ef80222ff2476c011153523a60088d3e8027004400948e78022) (q (ReplayFast.packedGroup 6 0x126429083730dba363c8ea91572705000e29f80030359372eb188d249b2b038465e4d3189c6137c0b492ae9a2f214cb094003800633de24c941723c5327e29092aa924f113421d8b5a90a71c546ca4003a81a000c68c846d1a6a385cb3d89a51c3d04866fc96311a61000e090800323c633dca0b45558e4a526a001c1210cc6000c6969112800704840b2850d281a1a040c98251099a14fc878848b084a193c14790ab0a92442c80b88371082453489787971a2e0bfc00187b710a6155464f837906fa33ca44ec72523d904860908d1908da34d470b967b2926387a090c53f21e2122ca49940d0a7e43c42459403051e22746e593ff024226d472d490f9db62f1244ec28f02ca193c2129403113a04844da8926824317c42f281210d2e48ac4e2890e924f0944150869b2b5e15248859017220a443c8388841124e1e5c42893410719506e8d993c3030d33de1b984f9093e1da467b876aa82f059429d922b1dda138244ec37d1139503697a853f2e45502e1218172a5eb452c2388e1a951b29149d48a8ca3f7389cb184e93ac622a026b6d1fb25e9345e68b8c9f2c6235b49d48d1e993f0de49c893c5193d345e68b8e93275236c268bc75b06f2345c6784dd1944a2934b3d8a529b97372c690967b1ba14ffe6fc8d312cf6383a9d3d3a715094fce2338b18a7db0edc20952f5a5ea2a029f4d67b1519124e29f8492a7a7057c0b48aff117e55c29e6d63114494ebe5268a81275228fa9d3ca352cf62a42936c32522d9389693681869a7734ec09c8e24a71b1c448f64d499a92032c013538794ee1194531536b8a5a27629b2c24306cd2bb651b837b13a123ce4798aed13cd23ce198832b1445124e24988f321e147b627294ef26d648fa6fbc61b2af92d2e5798b4a9a5f09049ae84129a2f454435f83771a2d21a643491ec9a5b349c6968e0b0d8e37d2693cdf71a5e1afc693464988e2119c6ed463d8c7a192448653438cd21882998ca770cce2862985d6e92356132a716c3431c594c1627c9330a5eb2a343638a30a40b18840da51fd86ca52da8f6c2bb0641431e32a864303693eb615384129a9335240134ef79f063efc8388f19207e443c107934296b34e9c5ac4ef18e4e1c7c9024e9b99123a6699084129baf375c4bd4e6d9dee1522735c47108ce38da734c3c526ba165c2ce94648d1319ec34490f69ccf02d4a0984212599396e1c396ee9c9711b47104e478a9215dc2338e549c6717ac2fb81b49c57119c71e4dfb893e138a329d6130ca647526dac70b19ad368ea1b89c49b2b126446c92cd1abb0ee4b8f4d49917e47fa68cc46d08ce3842329c6530c824b3235ac49f0d6933e61c18d76911705ac4454aff82d22bfa67bc6530de931be2338e3a9873108c2b885690e55308e2338dd296f7119c71c4b51a75e4fdc9524af38d8e1afc5794aff82be009a458c4ef11612bb619289e8903b20741528436903b10dc14589950a7e29cc31694930d16123c40e4995834610da4c4c8a1291d216e44c95fe903b29cc5fe80ef1f691a2e8fe89951d3110de40e84372616379221bc62d086e1a2c817869b08711a2e7348de5103a4c2c40e8de50d1610dc31685352926262415a8aff0ef619d471591e50cca19cc576933910b61fda57fca731bca2074345862d086e524c4c488ef06e22bfc576c38d06f62bb41998b549313269c4c44aff8fea453463794ab1cb52a6e2bc874e8d1739a46f2843716a238cc31684370a6a29cc23488ef0ef60dcc33294910f861e4c3458c6e93030dcca43481d834a10da2a1d5bf113110d628483a50a86207421a4437835a37941be8436821f559c4c0810f2db22a6a21bcde5086e39bca4f8afe934b0dcc4c6498f938a06d2468c8990eed10de733843711a233e46fd48d1886e18b453984711bca23444d289331cdd2346a49837d0a1a11c47259491229a20dc4c744379cd233dc3168a731bca23441bd8b39086e34647358577106e21048a6879728460e349d48c3906660cdc6118ea516f510de286847118c6063c3e187ad0202036c1bb923f02c630e421b8d949a330364a4d82810fc123466f28cf7035a090c316837314e634641b388d10cae455c67a914d0fea0e341bb8e6b1b460ccc9008d4899eb1ab42868243031e448405b813104de0a242d182e126421bd467a940e91a338cc468837701b606fc6d14d19ab7e03643f0949a903f049440f4cf795fe379267ad4cd2c89338eadf88f52d1a22f43878776903f055c3f4d22d00111f8638488bc886f11c428480c30c5e1f84a5a84f1086e207c3f493648fc320dc3f0936489471abc09584a299af194c32081b485ab1adc09882d4990b173439947018e023212345c62f0d1518b673681c1838206ac3164ccd8b42502a657c06b02f1320e3a7875512920e6a0f3c74f2412079c3aa4c818c465332552c3bb098d18b60e0862d154a37945a8c1a526152a96539930316a239a40d28de5298631bc7358ec106f62624576834105760dbc9ce82890fea225c5524b51934e06944c48de48c5b070453981a501de2ff47df41c183820e2c31641c1835a37940e0837d1cdd26961be8c8492434fac1c641c196a2527c53989a516a237941bb8c81293603642e28673038236d4a8b8ec112423462640cda311bf058c9b4871311bd24c605b893096a318b457fc37919c518b63168de50532) (ReplayFast.packedGroup 6 0x19a629f81ad000647ec0d681650a76490424c8e8909c1144e998828f266214fc2bb851306fa29f431ed0ab0359144e99892bf0aee000c31e82a10a2619a4850837d151e0cdc4fd466986825baa289c53f035a000c1b791e30a260364a4d87731cd214943348df711f249c42f9840c8c7b4cc429f81ad0aee18f4878837d2d854d8e51c845f1475483e2e585bf082918f68f1863d0ee60efc9079341804a298a998c53f091e15dc9c390f0a57f4afc14780030a7e500c0d693259c5a5baa95fc53f00060d540d68165265a14ec2bb84cd257e264c8f1848f270e07440a1903704fe09ec84a900b1fbe43dc833820d2ad94afe29f848f280615dc9c3867b21ee396e9988a7c8aef000c29f85771e96396a92dc8f925493e763768d5c9e97147c24c8f9d0359396e29f81ad1e960a3c2bb8f4b1cb647f60018499028e059491589ab1cca4cec8fd91fd24b60aec1a09498a4b7172c1b7872b2c1a15c415f82fb098e19fc0e8933d07f2099435251fda456172c29f848b1a32505c8d9938b1fa22d6a8fdc499245605944d585cb265a0dbc8f1863d0e361dcc03a9213117e26fc0e9934303693d2e2bb8f4b1f5714fc0d680030a3e12647cec53b1b4612640a381652456468443888e913553d2e29f85771e9606b4001853f1cd6123cabd853b0932129412881652456478c4d5899301ce505c2e58e6503a20edc04e936307c240dc85c892b26493d2e29f81ad0aee12640018165245626ac744c2b71ccb50fc051938a9cb714fc0d685770006391e24c81471ea20d540b2922b135622ec0c345778a7e15dc0d64dab86fa0ddc5844da189de261a67bcb3716824e4459f45778aee0a3c64fcc9f0ca70df41bc8cec8aef000c2bb8cf72282194a67bc5570aed1c461be8e7c8ca70df472d457780060dbc3298711193e524c2bb8837229a448409881652dd60aec1a095068aef14342bb94a91cf9327e0018d3f17370ddc1bc8caa8e23000c71687112dd523962e084e48e23000c2c7d1e30e2253bc1b78165271a13949eb85c701da163c92d80ab23fa4afc17092128ca7194c4728837229a524466983871c7923961be8e468ca7000c69f8653106e4534a48837706f232a2329ce6b0a91155e8f1827f01b1144e29d877901b257bc33488f88467148c47240038006292c29f81ad000608cc24c8377245628f41be872514f908ce0018a2b14e258c48a687f5254628f41198cf705ab0df453e4233945629e49698faa8007000c119851305aa2c34296850d0ca6453441b8547184611c48ea8de90aae37b2329d491031a374c098964685ab08cc00182d50a26194c6f58b9b1bda126429d8f9c9737454c8ea887d2706374a329c6531bda47544d2cdd301ae1ea6a018dee8a270b541198de30a0e59ecb188ded229a20dc2898deb0a8a1b142778b9a8a27500c6f780d72926374a16acd2504671ea4119847108ce0b541bd8b3d16522cfc5748ec1134a2d0216ac0030f5208cc2898da11b560ccc7608c9f0f8245343f687f525460df4732963705aa591a732c4671b263a247154c9f88ce448409896471cd6327c71d4dab88e22dec73c855723aa39fa6d0c4711b420ccc1bc8fab19c20a3c72f4da188e239e4147855586f233a2289c3771a2a155428942338a7e08cc0d64cf5917a2422119c53b0f52000c67a82331b4212647ce8da11b560df4741915323aa21f49c18e3c9b5739fc74080d723aa38e26d0c37d23f63992119c53b0f52000c8f18dab06e6368424c8e890a42140c05981651e9648ac2e583d129261c6c076856f19ae090ca1983b707fa034c0c3826f04660d7a6d0ccf523ba0ddc8fd8da09b5733d43d4800326823a249b293af06ee36aa9d7d15323aa21f41bb8d9327071e54a48536586ee36a29a0d34123ba4d9473192531b554d96b3d83771b414d06730967b1cfd33d628987a91a9e14ec9c18d5126820dcc6a7853f0a9220dc420914d0f2e52449d48d3d1a2a195c8ab898d2b5650a4002867919ea4d929c1d1ed1a8e4d06744926986ee34528f6c97f27213e761b985210a063d2c91585cb15db49a47ce47a980061ea42338aed06f62ba45949493168259ec8ea8b3695db2bb4a01837d292638aa576caed268247cc1be847108ba38ac8f68e7ca6834d04b3d940306fa3a0a9a0d40325370df473251ed8c9e14ec24c9539075e147c6d1941511b11ea629f87a903594756b1b94972c8d33de29c93da8f532bb40018cf70f52194e1b981650ca51ea628687a90a56035c2a38837229a58c4a498e308f53500c7329631229a1fd49518dad0e3205dc3d49305079e23d267bc37d19ee1264a1c91f31cb70ddc6d64cf7a8063a0cb3d8e6495db500c289c37d1aa5000e0018a4b0006144c44ec37b13b1144e2898003113a28ac8a7853b15da4a8c1be8a3d14fa0de4ad5867114312bb651587f5225e29e452c93f508be29eca498a628a27000c44e8a2b0a1a144c951930b1479144e3fa914d031e58c45388e5b225e29ec538878b0a26147c531489d8a7e4a6c001850d23da22749b5854706fa20dc4f1914d06ee58c45768e1513b522768f6800323aa33dc2a48837108245343cb9631275e22741be8a84a3db000c515489d82ee22728eac0031456475472d91fb14e1475628689d914f659ec5388499287228f495187f90fe647cc2a3852b14f945f629c917c9cb7)))) (q (q (ReplayFast.packedGroup 6 0x16fc0b5816902be4a044b682c484b347745a8897b04b221d24d2c1a3134a36d429c87790ef651c42b092f3152a327c90f9636952b463488991050e7a4282473c2a5152a239a723c471133a3efa54acb5b1e222a5484a48e7927e43c216ac003054a4bd429f8491032e232430690f303464a447da899d1c8e17642ed82d5199d229e10a88a68f130e14b7641d591ce13920acc29d06d6099412d878927de1d9c1b381d503a20562466c2d519d11e26132825b0f1223328dfc85f1e3d1e268df876681bf037c06e8788a6cb000c29f82a5091e39ac87852fd89ba061a4b6c0b512da09ba923c3831771484e0bd817d00a22bfa8fec67b28e25002142c285063d47ee3628b4c9f5b13942e692f11f592dfe99d95af02d62dfa8adc49922b545161e785bf09c944fe27b9246952b098c54a5127893e112a307c5630c1d3d2e2368bd09c8f36d42eb8bd09b6b2e541c28aaa9a731c9c18f48e7893e1caa429c24501691f8e035806f273d1d8638f81b48ba7127c2e9420984121382347d1ab27160c7a344c4f909ee4c149c584e082e305c46c845d38e3e251a0cbc0030516065a289c0e119d505be5a180e119d9007600e800f2d1e05ba208c4030ea9097e1b385132d42138a0cbc00328060dac15281970cf60e447a5825f0bd623d420887671b6a1d3a208c4fb0d9e1d84a6d8e3284bf0a94a01867b1e96524cadf829d211e18243a785690b821b7c272841127de1bdc0af936704bd104627c84f71a71100e20690570829065e0cb8003054a500c33d8e5d053a14fc4d28403138a239c20884910bd644fa208c0031cba500c152829d134a19ec20189c511ce065c42983910e9e1b4446c8e330b824bd4af186888807143420841978a1a000c15294030cf6397414e836b0a7e269420889c511ce174c201845d09220ffc71996970e1613dc27f852709ca151c0a6883b032e1e4c3478623228a098c06793d28807000c15294030cf62714473829d07221bdcad787e31c661c2caf2840310ea099413191268fc74bd44dc90670fc64252473c29d07221bdc3a987552b5e4b342d190248823000ca0182a5053a39744d280ef0cf614fc2478e6b1c8e43dc7da8547133a22fc1c8883b08221bdc84a87932b5e239c83385d304261a3c788862b02fa5584654508f8e2a00fc304505780865b82812c1b9071e375e10a821b204925ee4bd8dd71dfa085c82b5065a06e413e827821b041a4192827d08f0422413a473d09520ce239c10a90f2a37f0b841b3513fac6e271446c4faba11a0834831438f871e41127a5d5bf0ea646b438a92cd19ae23d412391a49d5f4d4426f4689973e1a22734d46316c539760d180028807100caf14197933a065c59e4e478a5614b45b28b352c0e2daa716c4f709fe11626fcc55f25f9336e2b1856b0c112e2e8df84e4952b086481b49a58d660e145c648e78d660e145cc80d71715232614e8002917f33ac1c28b4086b30d6472e48aba35a3aba359caaf070e2a5231ed2cd0ea515de24892f516b5144e3598366882303843338b4287ab11c42338cda85ab038459f40718a1a2322001c3d500e2000c29f8f4b0a7e06b416a828f082201c48fe82d48823000c723807085ab0b5452580711f5615da038c07107ab0b5452540718a7e06b428983d50c9e0b54001828f082201c467c8dee80e30dbc15d81772c1e0d0424180711156072490944118006144c1ea828f0c9e0b541b788e701b2526c8f1890d0cda1c6c0e992132a0601d431e845d275e17cc208463da15643c2289c2d51846144c9c64557870e37ba289c3d50a7e18f487843d585aa292c29f81ad0aee524c16a9365117e0f5400185570a26478c13d848319f122fe16a8a4b05aa4d94001932d0aee524c29f82d5035a0f541b789a50a2633e41a092012c1e01c43b988be934b14fc16a81ad02ca0f542bb9493202e000c8ee884720e253e485083031af235fc8f68d808aef14fc16a86491245144e6fc8e0d23da383a1eac3d5051e0b5452583d505aa000c29f81ad265a0d549eb91e3028659ac04e811f275e43c21eac53f035a000c1ea82d506aa563c2898e2d23f60a8496693f7178a27148509071042a1a64882451385aa292c16a89a487ab14fc00183d50a2619ec4e281ad227e39a21eac2d527ea0f5450a838714a90f5600195e527061b7cb19857709f213dc38a8d390e960f3c1ea85aaa7070b549fa93831c7a3824b038e0ea7eb000c29f8512a7af14ec0b28992a75f11b46e4538d9bde4e0e611850d0a56258c6e9536588e237a26cacd9516194cc6206804308294afe29c93faa28f0dbc8a34e8989f2535264fc1472c8d19561bb8379142515de66b944285ab14fc0d68c9f0006478c121836f02ca4cb429d899303a20b54067827b0906547413790c70caa190c32b828f1e9615dc95f8721259a3a2295fc16509ca0f3c2c751fba456127c0b284e5260a193c1aa874f0ea61b8c2fe85e50b5606d400589c507861a5c88f4e89ac563a2289fc355259a1b8c01f87549d130df48898a85151e1afc5484e69a456127c0b284e506aa1d3c3a986e30b8206d433d89c491cf091cad3466993ee27cc8f689f88b1f14fc8a797228a27163c0d642d58a7e06b40b28003265a14ec2898499028e490427085cb05aa264c8f1800d00160bf436688e7030e131c16e913e85ab144c334857705a9) (q (ReplayFast.packedGroup 6 0x20742948681071611c42a38837229a44bc89092ed056e04c435b83528bc7521c99285e2a90f1a041c582b4a6973254a118a9097230de464c8b91264a5baca43837719654c961b7835505765324ab195930af12e46992837d06ee342c5c88cb2a64b28641aa934b264a18b4294837d291b508460a49b786aa1b944db93490eaa1d3c15f95d0a90f0d549a5d58f114944ee89d84369a5707241b782f3269604c435b8d2a8e3b1c8c38e854b0105244628f89109f23085c7c8507782ba59c278ec34d030d020e22a8083077241da770cf1d1dc2410c10b902290f71f9443d548383ca41c2190c361064151ee007800b02f151d613e95e0a0e70dd41b350418d2a036278ecf1d042208747774f1da0ea083c78e5021a042086c1069072a043410410a9020958701341e048f791ee2b0a9d5d50b2dc12bbe56188f715dd21de43b9036a673060cb448934a50f18641b352838b8a06d2753c72d2c1a172c4d54d5d8a46192c3b286cf0502471444c95ff036934c61b0831885830b0409f93aa99eb4714a4d80d90b8a4ce219ec33d05765abc30395ed0b7e006a484c4991aba14e44848cf50e361b546984ce388f654e25aec1a719c52a9e94192870c7e194436a88bd11fd23de0de8aa68dd3148c1a082bb0dd24e645ae8ea722911ba61b886e911ed4a0ea6e928726721b9c33a88fea3a73a9ca4d47998502521c36e923b06c21e6431f8899036a1ddc2de874aa2bb115422b83bb083e009a698d6371a6108ce119863f0ca233d447c86d7250508ce291939929ba08cc3748675121135763738d5c91ef1b5c47b88bd23a63dcc0fe84e691b719cc33a88da91ef148c47b8f7311411b0e140915d0d860d84a3a88bd1ee606d2a3ac6cf0f3145762b4867511a13a9e31f865111413a663288232952b009c2b78ea68df306f45db42d3a2ba3a620e9d1c503a61be43918a94826f04dc2ae82d295371b7c1a68a9aa6cf139498288fd0ed54cce8e9933326ce1df23cec7830f3951c609e8143004d45d61ae917499c7379c0d0837b1675150e67184f70ef61de433985429f3f4f6c38986f3069a13f427b86750ce645c40da86db1f3e1d92a32c4971d0d51760e88026a8af0dc447754538a321312a27c1bd1ea951362b3876aa7cf031c9f3544b8a2a063aa23c4170b82103a0e9d1c51b22157c0e94a958e3a22842b38a9483a719b447f416d857605b41b781d2a87b28ec05f8c32a66f0d0caac4775a38a4aac96b95bf0a8613dc3ba489f8de657149b3889e90570dc436f944306860aec32286392c3e15e499b418b831620aaa1dc33f2bb950e619f93c090d30dcc15d959310d11dd636787750cda06d233cc2bb03a51726a3886790b92006aa1ac381185d213e1b786df288656fc320884ea8674b5c8e2949b01b21714273525da5ae49748e284e709ee19b43bd486985760cfca1941d3a25e4534a96416d83920dbc90082450576564c0e981d1114205b4a778869247d50ce9a584e70e4607e48e9542b849248020b9c2bb02e609141b79593285550be1b2836305ed50b6a208a02a8570d0c36f956310c215e40b693329bfb37f437f8d7e925348ec49486450c7215e2a12c753063a0c6c2ff85e52a3539be2948e6ea82b1b3c3a5540d86fa0ddc6cf540186fa0dec59a48af86ee0dec57d456d915e15220bbc1770ad94ffea9b89e0a7ef031c4e553f586fa2da29e9cb412a6e2af29c6c4651679220eb1480268ee314ac4418770a70f117c2338a58a70b11c44bfc97f1b190d5e38c8356902f201440b4357868e0d5a4aec50912b94e0e2958b42a6cf1724a8d536589163de2104c20909bd4cbea208acaa6530304a2953238182031c5074ea78a423a9a983cc23149505be0b78a7c811311bc0444d2b8a5234aa847d08f0c194bd697a914e85d739ac9c342df85d60b7a42dc56910b54bce0a28aa4895b0ff425649678b26259a180c02d06014b7e11393229b570dec6d5481d800620728b8c70d265d3d963a18f6498b3163462c49978b42265a2c1c58322e134ae2838d2a827700dc09d4d59843635628fec21b265143ce1bc837b15a53eb61bc837d06f62b8a778c37906f62b7274cd1c506e2364427384f90ece19142b388f92aa9397605a80269c5738ac53e4e479ba6117c6e44db5a882311a6c8c37109ce1da264fd44118a52d66315875c96a314b4586495d92ba476431884f12709226e44d8a4a952b0dc43748766934b4b7c91d48e7876e0142464c6671bd1226e6f68dd3244e311a2f1c37706f232da2c7d5e50dc606d2210c4212d8d016e1f985e28007000c145805a850b14e4ad587250509016e00182a500b509662e084de82bf480c880405b80b6232412c8b7f02bd096602d815f0006232429c877b23fa158412383912806575c30d81a301de016c4f88259204a098c020858f016a077c99686cc85ab010c1e242c59fc208547e941979d323b6a0afca19070e29f202dc00305160b5400182a511924d94a49819700b63974077809d012e391c6a4932d02be0e444d28181094201fc6c8854929fe20ec3d68105016e43c4200898309c2409427b84ff16b1016e16a8003054a23249b29493032e068c07783911c8e239c4d282a506d6096433d89c500b64cecad7816b1f5a061c2729637260e0c4c9e1889b1de1016e4bd887500b6099412d82630b32181c1b3856b228a) (ReplayFast.packedGroup 6 0x27620accc99004305640b6949900420704152829f07120bd214fc2f5053e069c295850b06d2525c2a3883707064cdc56742f5853e2b8c68581a70a5a142c51084710a8e20ac1c08cb8853f070414f838915c2510cadf864115360e0c567429f83822b8c68794432b7e190454d878883ef069c40e41c19816070456a81a706d20d5414f41c1838207dc675852d28861b7cb4d91ef0c465c0c17a41f7834e070429681f711fe14b48f783d5283a302a0fbca1f13fa286c8f7888d142d07065708ab115c6510c36f969b23de14ac3118ad715a6031c0fb8ad12e06223456e4021a93205640b68021053a2b5444f838119550086a4c815902da069ca0183690042070456a94a1106e4cdc6024021834e155c296868b00420e043c78a1f11ff304c4a78d088f1f5a6c4d18cac8d174be467540218a0e069c2ab852d28061a2ca508021106e287cb168c128d1714fc67d8a73181a47bc345941c8aaf500c5708ab115b227348f792f90a520f54a0e44358286061a17ac389182a33cc66f8cd1018e07de22f843482b333a40fb81a702da05640fb8ad505ea155c1528147103a142c76b83811076205441b912f229a0d3c1b4939d031e518c89c829d057602dc31186b7170e32cc5099607195253442648ca70b930e8c0444557903a142c76b8381106e0d3c1b4912f27224e7415d8cac85eb05b40ac81f715aa0d3c1b4852d0a16151441b939d0576301214fc52d0a161514a108837273a0aecb55424d8bb21c0c197873e83ef33a40b68ad506f605b40ac824d15aa14b43ab850b0a8a20dc8a6912f031e063489c93910d6e32fc0fb829f06de4d241c08ca4853f32fc89c86b728c6188c09880b7180e54dc65d847f2b5907de2ab836f269207da126c16d15aa09341bd8cc4849b05b456a824d06f6330a126c16d02b20f6456a852d0a16151441b912f049a0dec9f0939128c644e465d8cbf0c461adc14f8ce3171218342ec9104849b14b43ab837b0f1d07de1c0837b194905660b6949915aa33ac0ac81a7049a0a940fb424d83a64974602415982b2069c12683891a1909360ac852d069e14342a28835106e20ec8a688270f2607dc40e8381071252746858cb91442125c23882bb1a562e649d28623031e0634a4884f5016e04c466f84192232148c64b845883ef14b4a464159869e00841b4829d02b257bcaeb838103ee0aecac985c911fd07deade9025170d00860d38369069e0acc60282bb135226b4010817b02ce05749849627004e089412688a1003500861b489a905760d3c01095dd0e4607dc112930905ea51c412684e6980b14b4b6e9421180952361c4948c980b0e04602549d99722f9c679549982da328c56a548f868205ac393831f0b9e1392651c37b197920ae65188368c6f18dc415478f998e142c3c7948ea92f27342388adca91f330c6c68c06a91b52345104557942a301ca658cc682db155c0b681a319792e4e2b58b928aaf155c0b69487834634924cfc0c1017e3072123d4f7048e267a615d421185550ce2388d4c90974314882903f1096437a915ca2b08da34d22abc1a10aad39961cb92eb29dd155e0d1855691372fac9c88be28aaf05b42ab889b06de3994915532586fe28da915c37f1aed226e0d1889a9ccb0aec1a0816311264804a4c923f0162577c0fb80ec913705b42ab889b086e14a47328a4a9137000c0d1889b23c6036c2868a4b1bd2311c238912a9137500c0d191e302ca4cb4001853d05a61dcc91589bf2396226a915cdeb1bc6292c62394b31bd9394e28584712902151c31188371ca65332640d49528c602dc64051dfa84231ca89dd42118d91c0629494210e013fb6a108c2e8aaf068c0b685569ccb50846234141833205024e3d12f229a525489e875d016e04c431189c69c4f55ac13591de9b13119ca0e4cfd88f225da673d14d109e2e446238c3519470da499b4c0388e2389ca11416d834205b23b8c6ff0ee12e5e1968d1290d30dbc4db47018e6a1c043818c408cf34454850873b2209072623d897682e709148ff416d86f23264601837902e605b433c881d19d22e5ca1981c90a9221043cb889727522e344348caa972f328c0e49493172e1522651d4a110821e5c1be889705422e625cbc837229a0df4a488cde8cf3194c6518c0b03920e2c28689bb283a2e6c1918529227507262388ce682db0de40b98ce919fa207433c852903923fb441b88410f2e225c1bb912f25da1adc6c48623229a142c0b69121031e2e1c09880b72a2907261b794a1106e21048a687972242225c1bb8131172e32dc0e4833f261133f63298ceb0a16302ca11914d173620dc69f8cfc9823508c608467986de528441b88410f2e0df444b93a91a1e2e6465c81c90cf133f676b862c994703641b891c50cda139c8208766994314ac63c4c978d6e33f24d5c49902ca26ac732922a9723532c63a484fa84631da18ece952956324a0b9cb91063a0de40b9837d06ee328cada8c9682e705cc42796ea98070de450c4b91863a0de464c86530dbe0dc41aa80d91202568ca214a11912a508a2f1c83729410c765c885e318062074508852908e20de4650850b06fa52042a38ca306ee188c41b8c97229a0d34389816326d20c7418f836106ca063c05b822504dd300e5c885e3180628461bc8a1098072e442f183791942530c60145e3a90e4c942f186550a16))) (q (ReplayFast.packedGroup 6 0x54949eb94711cba061417484e505fa0f8423c892a9cbb371c17e81d49b8f02740c341f586e207d415d8163068257dc9008319049207f4a3882f68cbb0cac9b141f583ea46e4a4c8dc705d607d48dc865d1b8f1b7c1aa8ad88cbb068ca4c865d03ea1b7c64f84370a5214342a38837229a50b406a853f091e3ddca06837d26451976a4c91b903ea1b7c32e94c71a311976a4c80d5237207d436f8c9f06aa14fc14a848f0cba52747e6465da93203540fa86df2372536464f8355034614fc247949d2d8252946e391af0cba04f40c088b316b5197636f94d91d420c541b282bd0cba543445986171cb9529606a8025281a37841c18d74a93b028c301841516b61d442e580e7233952668f781f4a37346e40d1943d237207d436f83550a7e116cb0b848b21e146e60d181f50dbe0dc4b0d82b89c8f508c5b94c9f86aa14ec0b2932d1326050cb2b82f883eb07d414a8c9e994b14ec0b291e3265a264c0a1809b2cd5327e0d191b9287a391a606c467181930ce21b85290a1a151441b8841254232948a6879708ce327c1c194231865391e8dc8e47034610dc2a492a123ca3fb64208797106e45342948ca51fda327e18e8897193e3782652c837229a14a4a16837d194a29ba7f6c38306fa3fb2950c8410f2e20dc8a68cfb2846525a89dd13b147e0e0c5424fab8a0e528424b92a09c8f07d40d191b91c8e3eaca1ece2b06fa4c1a7d5c323287a068c06a8f770a9220dc420914d0f2e3eac1c6942c9f570e3444883832d79391e0fa91b9287a478c07380e528e24cb49eb81650346061c36680411f5638ac1be8e469f5740dca0f827b1f5550b6a168a48a92f2dc45b793a9170150f699691e301ce0394a38816506e214fc24586cd030e50f4a46c6a10ecd50f61b8943c997332e42a3543d85ba09dc1b3541f8a924d2641b914d11da508c67d51b9ab5207d2476cb8507062dba0fac1a311da10dc22d81f5231f14fc2f7c2eb124507d61b885230ed21b5c74c91b90c7e06d40fa835123ca14fc8c7934925ea028c2f7913304820bc417093e186ce09244698186a6931cb487d9067212a0c14380518f8dae3a6431f81b503ea148c1a88491087a028c2f7962504820bc40c34c3f83024d24a3848ed8a76059499689930286116c1a8954a91230304a1e477d948a2244a0e8c3e8e0336a437f8701148d19be2be82bb068623b4337854b12264d1a29cc6710a3e14e43be871b0e42152ca6e88f90dda0ee48c74887829a221a9e9c8f11b654ee64f1941115954e362388a7aa70b1c4c8a4537b826244829a4c1ff00f94cde2948984a48f2034adc85cd09c909e645e82792a392ffe9238bfe9d33157c2b08e98a4bb09f4b2049db93b6278250bcaa9142e2a4a460c8ed0dc61b4c46089130a9615f49a3474d852a1a8c34d95450e99485628f971f2e5e114424d854a9cdf14ac7374141828222ca32dc65b1bfd47d6371919b917a03628c0c3eb21a938a636982ed1c513ff678b8ed1099e3c127efc4f927713cd61b283631e6921861b2836310c13de664287529e9741c41098f189e6b5abcaa649f582f6485249fd1f5127e27d2732c1cf117938a63e48918951b401c26790ce8eb320dc420914d225e1e5c3ac884f151a294a6dec97b265621d2695c53f07c2452cb9145ef8bde17ec0da4d0da29a14340c74cfb93d20e0c4fd4ceba186133c7fe42f7a4aa139c17b4cc3a73a27e48a68cc299a311b4725893718ad33167a589f09987508c9ce8b829723213c44d8b90925740dc7ef900b12561e7c788406196b6018265cc52b17d932b60fa913283ab0754270431d863a2a3a654c0791cc901868698fb51ef2018487b4ca7849247fa0a4c4990291325e73e847114f9318e2b1855f0e65284e5a48d8d157d22466de847114890bd66c68a1285a711ac59e41f785ea07dc44882d305ea05b464b81a72dfe29cc06a8bfd98c64a445fe8f34912305b40ac82f505a60e144484c97834e18b2448c36916a6069c539862d103a2b048b78e292c122cb2169c2f51122325c0b682d302b12a0ea9b9441130e2a0a169c38505a532962848a0f1933507ca2042d3834e000c9e98425034e0b4c00180d5193220dc8a696b101823e0a64cc5090a92119cb6f8544992f05641c282f5112205b40d380031827109406a853f271a123c7bc80c126f6272c9b5888c981b508462f4c03a5ea5c8a448c55705ea05640b6889090b321646c64b99a68e06d250dc46d13b122464489403070e2d0a448c1a71121249650d8b4291232ca44928c03173214344484c0595b6508429589610d7e2da2448d383167e151441b88f1225e2cdc3ad8499028e2242601c34f23ba0aacade93e50d32300a4edc9df13b64dac4784c03a20a4284838821515412e66b7f8b40924b0e1c5948003124a2d944f18c0315952e2663d8836970f4e1456d8b610d7e2d22571cb6313c2300c56449258a7224940018b41167a27649c28abc95b317fc3aa4acf8bca152a54dd4c31681286e3338b3c942f36345564a1396c223c45a449fd86f62ca2104d195041126b65368a6b11e229924d4c00314a654dc5014987a302261a4d1c8f1149923fe0708a7a913f2c4c5878b5111e120ae08e81868f1f2b2405f89e08f13142c2838b4c8d172d448cd42f585ea155e1c2815887ab0de458642f582b20de40b68b0c853f11ac58d41c19faa) (q (ReplayFast.packedGroup 6 0x4f40a1817b05de0b8c4599255036a0d9c2f282490ea6172c61f41418dc61b4c2be951106aa59ac0c381610336215c0a0839f050e3214af3820682830bb417081dd24aa4d52085c355034614fc0b284e90286371c24590f1260e34641bb936280e707d40d18055021605fc0c2818300e605042549543098e07fc4c984fd09ee13120ffc53f00160edc24591b521e22e7c0f9cd1914b1050606a91e309d201f4028814109320edca0b414189d2035429f81a30572478c03e80510282122c25c957f04fe1a920a0d1e300fa13340c983e11e32405c7f5903f19a21e7a03ec2771df101ce0858183030a05fc02a81a305ba0ba4173925500e613a417895430dda1b640a08993036a13f427b893506ce0f04124802703fe0f4c03e4073834607d406a853f001a014421185a103e60bc41db848b00e50bc621b8c3305e2507a0f9c53b12f23a9c920410b83ea068c08581f309d212a40a3956485e33fb42a441f382860be402093ad030e0594254410b8346015408584e903e6051c0c082f118665c4ca0f41f380aa068c0398055021613a40d1853f086e39bc28680d508ba122c2a3892b1fda550c376814103ba0e7cb89817d0d9a4b944c9410b83ea068c02a8143021610dc737918f00e6068c29f850d01aa11742458547125602747f683b729e20bb417086a3039b3e544bd410b8a7605948f18dc7282e1264af88e5c80e750f48784055821601540e68072839f08d417c41cd86aa14fca6387550bfe300a039c10b00aa327c1aa807302a7060417c8041039901ce0a9810b0a1a015464f8e6f06aa151441b914d039a01cc17c41cd83ba4cac631875082a7042c02a83550346050c430963505f24c6c0c3966b05721d3422a869f0ea901560d182c70216054c0e7843704161b941aa873503ea01540be80950146026c8da9137039a405c86f884b099e0e620e6c20b0dca1b8c39a8271058e38a411385a92142405c8f3907080ab068c0858153039e1b94369835503ea14fc02a81cd03e617fc3018c0283e73de412041cd85da1f2417893e080ab073c21b86e50d6e0d5429f8143039a59ac14a8d2b21423c6481f8feb1f7e01541ce90c51f560ecc024857714b5073e1aa8ca482a707d408583550a1a14fc0a98e6f039e1b8c0ee86b70a8a07cc22d84aba14240fc10d820d220a0234838445b83ba5c4a0f9c837225e453467d942325da2e0a0e7c1430016003c006853f0216054c0d1843706aa073c06d81992cd601fc3668041236a07cc85090df202e40fc10d84cf220a0e6696a911483e733147368cfa839f068c0e7817d008600f40cf84f709fe4a2415c41cf8a7e042c0a98e6f0dca14342a28837104e45340a1800b034610dc35b8355030e07cc9ba90a11e32437c18e8cfb039e391c24b83e709550c7678c8f4b043e081c2e1910483e7002c65c8398839f20dc8a68cfb28462de20a9c35502ca478c27481431b8e061ca0b9469008613e428094cd08a6047c46791828217054c1a881f50a7e042ca6c84e91cde0c74aa18147298a535c0a081cf0a1a07cc22d829525ea151a0f9c8d301a2009c4c9809503e601f427f83d7052a15a432d431d8a1a39bc39683510a8a20dc8a6831d2226445439c90a089d34cb49eb410b82a607d40858e6f09d2550c0a3850d0e0205043ac845b052a151c22e8ea125e91d66aa188d3004e0254a1f445b994e02dc22d47018a1a051c737800b01360eecb5680b7052a116c2a3845d07324bd222dc50d08b513a60fa8153021639bc39681a3086e1adc2868545106e4534897831d222a1bfc89c934a88b7546441b410b86a214ec0b291e3265a26ac9eb962b2be2050c04d81cd1b8e0bf427484f90a02127c377859b0b42593c22c810b0481054e22d81f50346054c3db84a99cde1cb421b850d227615148899115106e453418e86bf0dfe4d2a0a9c70108b610940c984cd02ca478c99693d702861d640c284a902a63312254c16523c64cb49eb8143099a10940c983e10766054c8898feb202e3c6486280570b1a12a4400470188b61c043dbd543028e1ff443884c709fa4c6c4c9817f29ad1c060fa81a30a1a1c0421b872d1cde151c41b914d063a445437f870327a64d2a18ec31d070636a2380c45b034610940c984cd02ca478c99693d702861d640c2870102a73fac80b8f192226049402b81530f6e461462c90c52636334613d819c997311e415c47018a1a1c0465c47598286061c6e3901b05f11c064208797106e4534a4b942313e1116e0d1845b08ba1d64aa1814702923a8466291af198a1cb421b90a1222a3344380832f06562942750c3af2c8a598c27e96d9284e05f404e89928eb3116c22e86b703ea068c286962b2be23a8421b8e6f227615147d588370eb20e8c8a68623263e1152750c45d0a7605948f1932d27ae050c72e82dd05ce4c1427284e328260bf424f83b31232166c228445b8346116c0a48e6f12563a840c282dd05d20b9c87882b91f2a1a8c76d4ea18346116c0a48e6f12560ae475090f121421a8c882821f042a086c78c907117ae40fa750c47921e124ae28692a10a8d0526aa1814927ad116e0fa81a32c5657c422d892b086e507c75091af830a0b7417482e706ce09d40ce4ea1a1e211e41eb90a1222a437c267901702c205f41038f4a9257116c0fa95f12c56064c266853b02ca478c99680e501ce) (ReplayFast.packedGroup 6 0x4e445634141961e4e4458940778716054a039c0c1017e2aea00dc01b069e054a030c80d040e170c20a401b80aa14fc8e08061003601dc0a18dbd04ea0b7c0398279107a1d9a03bc1870292006c29f8055238206b40a0807702d207fa0a0c2bb067a073200dc53f00aa47040e78149003607cc16d401b839e052402a96e70036015416d401b830e14fc8e082bb2bee4c240b5931b035a0cf40a0919d03fa172c00d406185c201840a18dbd04ea0b7cb89406185c214fc0a481f500aa47040c3807700c21264ab286ed02f221d44bd96a90c0e4bc427b85c1258105e624c93932bda13dcb54827880ef51ecb1e8dbd057a01dc0bc40618a7e01548e082e3030e0b840e7814903ea09dc172816900c221d44bd859925f6181c0cd828680c309c429f880d04fa081c26c855f0b8657c420989f52c6a124497a806085cb51ec6de807703fd0b8602a814905c2051c17242e1839e0154b7382e085c74c6c66682f885c314341728beb127e559416ec5470d6e5aea13cc279237e3bf213cc2792b1640b213cc21910be411213bc27b0e2e36f20ffc31d214107d629f80552382054c0a481f3039e0cf415d8055030e05acb7182dc82835b14209814083e70aecafb942b28e1073e02a853f23820b840e781ad053207cc0ff814302f636f449f81f504664f9406a848f28ce2d6cab089e883eb05ec0fa95172c9209e43bd84f717ba364403985cb049209dc61f41ff839e14fc02a82e1035a470414c81f5030e07fc49f82e30466248a171d47b2a2e58f413c8365057a0b8c0bc41cf839e050c0a3814905c214fc02a91c105ca07cc6de42e597d624fc5f191ed05c9073e0a482e10a7e01548e081ff0a7e01545f5893f05ca47b45f181cf0c5a126417393e50ce62432173c6ed2c9e3e74247921685cb1f144fb941d17010b8eaec965a85c314fc02a91c1057657dca1594712c4e0b8448381f485c314fc02a82bb2382473469f862d0a520f6419e82dd839a143449f8cc32db50b6eb738bff19f6253c47641ff83e659444bd41f58eee1de433a867309ee36420f9c2752a3a49720e7c5290a1a151441b912f039d075e52189af147d073e50b8381177a2ee48a18b6e833757c4a1741538a7e01540d6414980aa14fc8e6407d94a2268c52940558342068c02a807d06aa527c085814901ca039ca3882f902a608d415c415380fa0d5402a81a302a60526085949f06aa48fc0bd82f9285e0ae418a8225046e0a1c3f0875082171b4c8fa407d80aa01f4a8181a30a7e4e8c072810b06e2052404d827712d5042e0d1805500fa042c274809b0291042e02a807d2a060394a38949b030a042c752809b2a2e1d648c681ce8217015403e950301ca51c4a4d81850216545c9b881f305f1042e03e81850576058c13d831880fb015403e949f03465684085414193da50845b9410b86e205040858153247e05ec0a4819b29de19d433984e705ee0be415f8e64833748fc0bd83712a2e59240cd81d729b232b427341d782c2056c46988c504921cba0cdc3710a7a573c58e82f68293527c15c407d80aa066ca8f819b06a2068c02a949b02820394073952728e201f4aa188b303ae07d40a4849901aa239ca0b41f5864614f4a8b839703ea573c96e9231256107d676d93ed0a7e143466281f52d8a5a441dd848a83af0ba49d6407d83360d440d182b900aa58fc02a819b00fa13a40d1949b0e361c840eb850d01ce0d44a9380db064605040ff91b31db633140fa90ab2d2107fe19181751db614340ff9307071a1fd48a6912f031e226c89141ff8cd214340ff912b292d07fe3fa914d225e2e420ebc2e505b6075c48c407d80aa58fc0d180552936066c1cb850d06a2549c191807d215610540ff96911db633120ffcedb03e901f603e819a83eb27b45e089bb16e5066e02a949b0282042ca8b8153247e05ec0cd81f501b222f436c86af29b250bc43896d311a6035405a41f582a648fc0bd8161293605040859517231a536417c88d3052a036497582370a7e300c209841526ba111c653419b80aa054c91f817b0346042ca4d81412a2e46a40cd942f03e71aa48cd419b850e19c415c415381ca039ca38966a82830aec0b183412bee48fcb3580e528e104f62a48d19270e298a02ac055068204f40c0814102a60be4971875482a70b1c02a82bb2d0e04f40a0834102c60c64ad991970e6a57dc0c081fd11264b7c3a18153014a0f8485090df207e44147f585ad0b09054e02190a1207e441410d884a82830aecb4383410302058c18c81fd1126050417c804126e213a493f414185760d040b1831903fa224c35492b7133504f602a82bb0682058c0d1813d2b6610dc0c381310ae6528209ec05505760d040b1831903fa5a1c449810b030e465c3949285028e050c2b181dd21423c6480b9113207e0c041f083c309b101ce17792ba80ab01cc02a8295231d042e0b2843509d101ce039835500aa042c09e8153027a0154039810b1cde068c1aa853f0eaa1d3c15c85fd1e6a323c245819b05be0504983950f1a3219720cdd66b030e46a434c8286828314342a38f0b269104f602a8073021654441aa853f0dc61b4c09e905726e20504245929911c607cc87841418a1a05042fe840b05d643c20a0ce6f0ea63214724902508ba4d242a3413d834607d402a80732a22042c37186d30a7e14941aa82b90282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x326203ec07700fa0b6c0a942dfa88245bc8a68b65106e394216dc05503fe09d46d5415380fa052403b805523de054c07a8279817e03547c1415384f2054c58881a713b909e658581a713ad01f613c8055029201dc1b8807d06ee0b6c15d834103e63df4a1593092c4e1b5c16f82e103fa2462170c2bb068257dc18d893d25aa009c1be8041226625ec55742df86e20d040f982bb2c4e4c240f8816b26e2061a16dc37d161101f613c80550292143403b837715fa34fc374807d16c245bc598407d80fa3b5c2a48b5308ca2cb203ec341106a20dc420882d229a1e5ca208b2d165601f444b8a9e84f3052413bc05503ae2c320a9c465216905261bd838900ee05240a982990a5a508414d8a5482a714342968371131a074c14c8545106e4534a20815283ff0d541b881f3277505261bd852d00ee052413b81ff1be6069c8f78a7f1b1239020ffc52d111a253c0ff91ef14c909de13b81d71be509de296894f14e207fe0d38de28293052403b81ff0a1a14b4a108545106e45340c6944102624eec13b81a707120e046c14277a3de0e2453741ff829201dc0ff81a704670e246f741ff8a5a14342a28835105a508400d835103fe29cc1c0838900fa291a0ffc50d0a5a151441b914d288250841c081f10465075e0d381d682930dec03b82750a5a0524a1081fe84eb0d5436f96330d86510c27b95a30ef507fe0ff81a70a1a14b42a28837229a51046ea86e9070235e20ffc1d71499052629694210a1a14b42a28077029220dc8a69441034e374c0d383810dd235da0a9c3811ae9052629689870a1a0634098814906aa1b7cb1994432a8e0be427b859f0ae9052600d8291285a1ba41c08a3680ef01dc0a0837b029214b403b81530a1a151441b914d225e06343ad81310d6e07fc0d38c4683ff280c1c091191401052663b807780ee0a6c0a4807682f3225c556407780aa01dc13a815313b2069c58681790a1a09dc2948b3903fe0ddc57e427780aa151441b912f1b1a2cf20bcc05502a601dc13a89d9034e227c13b93830a1a15148bf817884ef2cfc59b939111e221fc29489850f2e34fc9d48afc84eb01dc02a8b4080ef01dc14d814900ef09d40a9827706f6294c1c48a9100ee0d3c296829107021df415d95c52bee21b4379427786f6069c6f642758a1a054c2968545106e4534897837b031a04c43ad86b71b1a09d40d38de884eb293c88c8381148109360d38077852201da0cdc38918f1054e0a9824d0a1a03d40cd852d0a8a0dec1c088370e6a339a126c42902a7015455e80551682054c14c805529862cf20a9c0f502a507fe38c888a83e307c4241419b8336075e148801a833714340eb852d0a8a20dc897837b033607fa0ebc055157a508c3e3887f19ed01f615d9149110e52c200dc07d003601dc1b881d700aa143413a834f049a14b42a28837229a09da119ca3b04660e245234277869e0e044f48a01288228ec74c9371095509364e489df049a274213ac07d003601dc1b881d704ea0e041bd8a3684eb01f400d807706e2075c02a89d306ee27420fac4711cf101f60fa852d284231d40fa852d04ea01dc1b8807d0036075c61a8383069e0a6429f91df16ee31e41978233091e425213ac1f50a5a50840fa827506f6313a13ac1f50a5a006c03b837103ae21744208797292e225c62341f580fa006c03b837103ae01fc02a850d07b20a640fa81c10ad907d602a8ab5158a0e0c2388acb127208cc039407d80fa14b4a10807d003601dc1b881d703e9093619790a083eb0e0461a41d785760d040fa407d803601fc02a850d00fa075c14c8a1116a602fc238893883af284421b407d80aa2b045498ac71dae20e442087910f2e225c55b829900fa2b141268ab4839f2b6c5a0414180aa2af203ec34f06d2073c00d4077828201dc00d805500fa051c0eb827706d20d3cb3082bb04f209d213bc50d0a5a151441b912f229a294ca1691390d6e0e044e38341146d075e28689e11396274ca9b834f13ae073441b936b0a89073689793cb138d01f60a0850d00ee006c02a807d06d20d3c0e6852d0a8a20dc8a681d7224204c4b3082bb04eb0e0452241d78a5a14348a6818f016e44bc9ce913d28c60aec098862305c609d454189ad08aa0e0422e81d684eb28249c88a0a839b01540a089da80fb01f429689d28283050403b8055039a09dc296827504f314b42858545106e44bc0a3834f2796559213bc14100aa01dc0e6827705322b8a13bc0550282051c03b81cd069e09dcb01956484ef0154286801b0282051c03b81cd06d20d3cb3082bb156a0e0c5658277106e52842a4862d08e24afc5624277a29a44bca4a913900e61adc4e341cd8a1a073429681ff284214b42a28837225e4534a4891390702311435b8edd0682271a0e6cab716a250820a0c1410a5a073413ac50d0a8a20dc8a6884e83ff508462841cd828214b42868545106e44bc03b801b03360e041a783690a5a14342a28837225e50840e682bb03eb07ccb3041cd986e4e4461e419ba84231249c88c4e828301dc02a81410c5a066c5718ac928424afc2958b6a833701dc02a81cd0335073e15d87ae839b073c0e68ac6839f50845c38c050a4e4fea0e6cabf23da11c414c8ac483372c3c55b94b31625050602a87890a52151441b914d225e05045a694ab15910506294805502820a640bcca1305ea) (ReplayFast.packedGroup 6 0x453441a833d02ee147c21281d70d025c040c780b906d2518c3ad8c7b0b0e125427a86130c66106c4284369992a0df462842dd8a1614a416e9208867b284418043158342281a0a8c7e902a10ba60d08a7c83af075c0d082eb0a52068c174850d283a151c41b914d062a0c761be80d718890c56a488e3c85d3068c0eb81a105d614a42868547106e4534a16818f06fa0b9e9918a6e83af068c0d082e705d2075c18e8529129e0bc61be8c4683af0ba42948c9703ae50746498c9122c6314a174c2f5192e295454796fb03ad0b9e0d0852905ce068c174817702c60b0429f834d023e0c0418a82f1063a253c1c3837d180d0bc64c984fd05e20c761be8de885e3143428f8471129e151c41b914d18f60df462886dd05e2063218ac1a1192e507463c43018342068c17bca7d05eb0df452542f1826221c208fc51f001a002c0a283bb1222061c280803d013a047c22942ed8b964a3a174ca3d1b4e253c61a42e78342068c29482e705d20bb4286941d0a8e21043cb92a3188d0ba6173850d0a520ba42a382ed8706325a174c8410f2e0e0c9518a5485cf0e0c0eb4277a86628aa13ac56f2c89027e36e809f19c60ebc23d94470ca225ca0e9c4671c6105de0e9827702ee074c1bc8ce082ef074c13b81d302ee068400d8275280629c4636850d1376351c1998e6084eb074c0bb81a100362654294827505ce28446108c7f06662224a4f8c7c85cf006c5168a81050b07dca50427583a605dc0d088df293e51e413a8377186d09d64a783771b5d074e0bb81d303460a1413a82e1280637aa142c1d302ee0a140b6940305c21552172c37914390b86b18914d106e0b9a142c1d302ca06840bb91e328060b841729631229a20dc1428c7505cf36847434285ac6245343fa92a30a0e26ec0508323050a36a2172c01b05ca45f493442e581b6006ca1996cb05c7006c60f42e182ca07fcb18914d0fea4a8c1c6832306660a1452142db906e21048a68797071a0de41998c1083ef0cccb6741d38342074c4ca8529294220dc8a6963103ed074e16d850702ee14f40d0801b071610dc2948497294220dc420914d0f2e58c4a48942102da30741708c2911e24ea444b8c2b182e2db4291816303a50b860b6801b11be0ddc60b42db8342006c53994a1106e453416d81a327990b6e0d08a73294220dc8a682db2c6205b216dc1a114e652844208797106e453424b85290a0e05dc29e801b2c62063c4ff80c714520ddc511816311be28c44788a330a46225c4f381d38f0e36dc0e68419163d05de0e9817704ef068c6f141d3a53605de0bb81d30a5609d44c3963084eb006ca4341f78346006c51294211831074e0d18dee82ef194c0d081f706fa0e2c00d81d303ae45343fa8837294210dc84980a117da05dc74041f786fa07da0ffc01b145507de00d81d3229a1fd40eb92a31b59075e00d8d5283a758c451a94ab185907361a493fc82a728cc517914313fd05264898620828311b422f89d680fb0124acd4077929e278a02ac2252b79006e163801b02da01dc0108379161a069c02a4077858e006c1c2802080ab0b1c00d81f70a5205b4010838500aa50844ec4055858e006c0b68abc8037006c03e95110526015429f91d100aa14fc8e6853f00aa006c03e81412a2201dc14881488283544414981d680fb006c0ff807700aa14340e9814104ee0d04149827500fa2d9c5aa9537166207342f1407d803607fc13b827505260d040a081d30a1a01f403b805505b654dc0a99337039a21aa0a9cb2d02a62a7a16dcb5702a62ab213bc07d00ee015413b82db06ee2c1216dcafd0a1a4ea43fc87f3266e151213bc01b0282074c03e807700aa09dc1bb8147160e54dc1be8afb0a722c2213bc14103a607fc03e838b00ee01541498af904ee2c1c98a8b0284ef0ddc03e414180ee0502126d6cf1dad01f613b8077803601dc03e82932a2101f603b829b00f9054e44b84ed1dad01f61bd852d0a1a151400d8077034e09340a98be7068201f42868837225e37b43ad8d8d0d6e47644e38dda80fb051c5b88c4f00fa31342ec96512209054e03b81a70a5a143416d81530a890b6e03b81a7003650d4126852d0a8a20ec3c98837229a2d1c311944107022ebc6be8d7f1aea4e94acf846b1ae509d60a3834102d620aa126c29300ed054e41b912f06f60e046be8d81228630ba03bc0550a7e473400d81ff0a5a01dc0a386e510860baca6292f480ef015429f91d1106e44bc00d81ff2a221b940e9814702a64e141c4911900ee314a0a9c1d3003607fca888381106e14b40a9912f229a1df4a119143148107fe0e980550a7e09340d641f19406524462241d7ad3606b20e9d1e50035054e148943482932adc58a89d30d162c4203bce091b1a383a00dc01b00ee050203ec38918a501de03b807d03fe09d400d83810712310203ec37b03ae311c00dc07d00aa0524286807702a6015400d932723de4be4b71854506fa20dcb518b34803701540e982db1b56006cb718545106e4534a209400803707c414d801a85b701540e983710c963a64b0d86d70afa3dcc27382db2dc615146d5883705760d04afb81f328564c240fe914d127a063c8e780b706fa115423f93b885b70dc4b0d8e990dae15f47b984e703a6523c6d541d386e2263495f81d3266e151441b914d28820ddc57d415385320dc44c68b0b16a2)) (q (ReplayFast.packedGroup 6 0x45348979491282231a48a88c6684db1144a4d40e5834201144ca81d70026143429480d5003614fc9d1923f02c6151c420879721560392127c5290a1a151c41b914d060250b41bc9329031d07c621a949a83af068405682b4833302b400980450a7a06840bb852103320bac8e28cf501b2526c71187630c8a19b43988df72a765b4a0ccc2b519ea036434990f0825334649158a5f20f229ea073cdb51ba503965ad82e8815b068402280130a7e527c2f74013834605dc0d08045003614fc00991f304ea478a009c1a1008a265429e8177003602b400980e508ba11b40738199293e05b409483af021e191ca4d8e49243e573c90a41299c3e41e470e40e58036004c1ba81a1008a05dc07280e70332526c094923f2d1e1dcc910841b21561c72094c01b02ee0684022801306ea0394073949b033205b405689950a52147c29e853f02c6056c09495132c92545c20d953306ce4e8c398824f02fe573c00681e11daa09042868bc505b6151a0ccc8a50dc217c41dc86470b4e526c93384c706ba4df2073c0e503420ad2072c01b002601140d081770a7e527ca4d839706ea14f419e923f01ca039c2b78419029a487490f91a301b24684a8b828308b61274186811f2441053645b80d8802705dc022836903420ad4022853d02ee004c91f80e701ca15bc20c86e70daa466a009c045029a0e5c0bb80130a3e14f40d0853f02c605840ad96492a2e07c428087312b9e06641d78413274603943664199829a011429e81770a3e004c0b195172c9205840ad81f10a021cc42e695cf03420da400d853f092206640bf817b02fa231415c83bb04824b3c13696b4829b05dc0d0804506d20ad40bb81d7008902b602281a102ee006c0a68375062a1174151839908f602b491f968f0ee6114423f40ad803605dc022853d02c605fc21a9649208202b223fc41b24421c7223dc01b02ee0684022814d062a0a8ca4f839988ba4bd41d78e4901b223843489538815b147c0b1816102b607c48ae935b01590c560d0850d132a14a415183990629116ea6691a088a3242c64e80d8886b499c452431582da01140d0854710821e5c52586550e260c5220dd6492d423baa1ccc04505460e5c0a681a1132a527c1cc44198a3e1314263849d073b0eec4c9439980360dd40d0850d0a52011429e81770a7e0cf491f80e501ce15bc2a38837229a44bc68680b7073212441d794c52c8a5334470849d0d9a55221ccc01b0342054c022923f01ce05dc072856f0a7a4b3c91183bb206e264c68082c114a60ddc3be433d8a3e05840ad812903e249541b38501049215bc46983bb098e2384b218dff08a200f472742a3a9360112104c1632bb50536022853d034205dc29f801306d2053422e92f5075e526c1cb8e49081e4e8c04e80a3244247c4328845483af53bc29e81d7027f05ec0a2813f132505360bb80450026068428689950a52006c104814d0a8e21043cb82a306790da63258cf4854748fc29e80e701ca15bc1b482c123a61c8c4c994dd05462a921b4c5290a1a151c420879705d3292c51592a31479053602281a1132a082437d81770a1a14a429e814d02c2056c2a38835105a07c424a84d0841301140bb801303421434294854710821e5c10482e9067b05b45258315a4f60b92174c04529de48fc0bb80e701ca15bc0eb4209808a53bc0bb81a102c605ec0eb8655264a28520f8c51f0a06107c48841d78cea19cc46d82a306c2131c90683b9117901160d181a105d201140eb81f106fa308a0f8c50d0a56151c1be8837229a50740f841d785d2075c0d08437041201141be89a9149108260bb81d7034210dc174801b041226946c78145027e4f5c15a42e983460cf213ac27505d2126429d816509c2505c03a80ed062a58dc20f80ab234637fa19ec1770342075c21b827502ca0ad48f0831584ea126429d816509c2147ca0b807501da0ebc23c953484eb126429d816509c2478ca0b807501ca09d2174c4990a76059427092410b96472c20e82a32c6e505c8f040458346068402281d7086e05dc71582e900360cf418a8369041314ec0b292410932138429092710412583c160941700ea02cc54a42098a760594920849909c2148475384c50982051409f92231176264c99e820903060904158433d99420cf218ac1a1008a38ac174831506d302fc71e895d1d050c560d081d7086e05940bb853b134a363c0a2813f13260ad2022c1a302ee06840eb83150a3e006c21b853b02ca1264270924106d2583c160941700ea0ebcb2296371222011446b921f083e5a121b4c17703ae068421b853b02ca490424c84e1062a147c1748ea72c6e5c7c93894171c964e2c4934315932a147c29d8165093213849208d17083a49c2178c54b021d075e0eb82f106d20c542338c5e86d30bc40eb83690732119c1be81a31ba50e6628681d7073251048a688371dad0e660d08a6286d30bc40d081d71c550c769518a4685e3068c17881d70a52068419e831d06fa280a19ec50d141e258c63542f183460bc2180c52914da23ac53542f18a52507428681d70342151c41b914d285a51041be8a6e83af075c0d0817706020cf4178845d08da068c1b48c770c96043c621837d18b90da64bb8c5685e3068c28685290a8e21043cb833d06d20bc40eb8c531926225c1bc8b85052a30521b4c50d0a520c042a38837225e) (q (ReplayFast.packedGroup 6 0x562008c1ff0022004c00d826d049e0b8473c424f849e07fa136c24f08522bc2127c4710a0e15b20ffc29f049e0cec0ff424f80220a7c009801b05b50046127833b00363534127852d053e00b44a78010849f0a7c016801100262cf4009894f2706500c99b4011803a006c00989d906b60cec2968a2f111a28a400885eb0ea61c3c16f40459162231a016c0130036093c016804508522212022c02d0a0e0c02016c24f005a0a7c009801b008a14b419d8a3111e228ca022c045139d093e0168507053e0074009801b049e0c5413696ff284215b429693f284db006c00983150a0e09b42b682e1067611c45b043158a0e275418a8a26849f141c14f82e906020074b7f801300360314127833b8a0e0c5609c8282849f407c4eb8139049d0c06236856c85d30a7c69542e5ac62031216fc38914690b6e4e782e113bd094e1298e1a85a72c9c59082c18a56253a136cd37144e2b94129c52d129d04f65198a2f1382289a016c01d06b6141c14f8013005a04f4129862d28060b04b18967b02724534141883704da3dbc4f042c180360a8c2968545284220dc5198a27225e4f2c90442a3939e24dc57b4253853e00b409e8013003614a4a508837229a5084b1889cf07120e049d38a2327aa155a09ec01d06b6006c1b696ff0532035409e8f830556321c37b82c1017e518209ec01d05325bfc1299631229a20dc09e425381aa004c00d80c514222ff2062c9cf04ea28a2016c29f002600b406281e78a0e04e4b3d828315c5054e46194a0818b00b400e835b053e006c85084930022031438a875306b24de42e0903f09ca0b240bd8fea818b0074249801106b6428439a801b018a094c1ac85ed207e1734164824103023faa062c49300260acc36185072dc6230c2a2402d853e007400d80c502a6079c105835b0e6a0e2c850833b0fe246ec129903f054600dc0168feb03023c62151c1c5269a162c88994092215094e9118225046a08dc86290711e32016c88241e78036004c14f801d28060d6c15181e728124e24885903f2e26094ca348f8282a7006c3168529294220dc897942102a5031600e829f092600441b6835b0026006c169829106b21c3c06242d3a142006c64382b3207e1b0c15182c1041a07f483842a3adce0a8a160c4ab2e2503160ac838501890a8e4f3894f17510a7e0d3801c852759ec9d042838a5a1efc2a242758a5a142464c426d90ce2c92127c50908be0e9412788370a8213c42778432849f206441384f2849b0de4570422196c62d240bb8af083e32bd40de8aac839331cc8eb8c6c82ef42a4a5040b187120e14664409f88ba02c404f4165a7fe275a09bd079158d03b60ae82c0818b2bdc1c381588177119c4b140ad925a524200ec0130a7e00740d6404585c24fa200ec0ad008a007404240b192ee37b2056c013161a01161bd80b1003b0a6c056801d008a02161c28cbc803b007428680ad0a5a151441b914d008a039a00ec0451bd2011462380ed015a011400e850d0a5a151441b912f1b1a006c6f6850d0a5a151441b914d224204c40c780b72332027c4848d25010a379204fc46b1b910216286852d0a8a20dc8a691210f3204c40c780b7233202ec062842510721e4441d8793102a1f7c3f584a5052625646e48deb178a175c0de93a5066a027c1fb868d0c4e44a404285b1026d03b60228233015b01140098b0c813f06f49d283350d1a45dc11086270e7e16d41d686fd102d011604f804506f6004c7788013015a004c8b790f2808b027c00e837b0026006c022850d01da2b1459782df288245343fa8837254652845818e1516a503b600d8013008a03b455d84650a9220dc420914d225e1e5c5ac92a315922ad41be932f1f3e5bec56340eda2de004c594409f86f6027c05840ad86f22ac204fc37b0a1a007407680130036027c5788b2103922d8c1be8b6512122d4ca5088410f2e05da04fc013015a01d41be8165053e07245a0809f12122cfc59c81d7866609320b2c013168502b62868549106e45340768013015a2c8489081d7031d02b62a480ed025206644208797106e44bc8a680131b1a424c1be838d066602b40b29121031e2c8c0ebc131016e4662076c01305a61524420879701da004c00d8af102ef424c1498aa881db15244208797002606640948177071a14a49c1833301d906660098abc82ef15244208797002627041be838d0252424c19980ad02ca0a4c55541658f320a4c55640ad85262aba00ec01d1bc60074286801b00262c342968545106e45346e5401d86f6004c00e829b0159007600e8013167a2ca48b78abc8253004c03a40ed9672500c59f40e586fa2d0a00ec01300ea0074058c013015b0de456a401d80261434056801d0a8a2cdcb3d82e116821b0c3e240ad8a1a4e0c2a28837229a58c459b407580362ba2022caf1156645bc573401d906e21048a687972c62424c1bc8aa305262b5a009c1a3015a011429e81a102ee006c00991e302ca385424c84e1003a1dcc8fc8075137e5a8407689bd016214848394013815a05b40098045034205dc00d89950a5206641ba80e505d64c1c094968f04da303453d907905c904a600981a101ca0bac22e8045132a06640bb801b0a7e4e8c91f817f195207c4094963f0829039600981a1008a26540cc850d00360dd429480ad02da05dc0eb80e52d1e09b42a3824f106e) (ReplayFast.packedGroup 6 0x5bfc695407580220074b4d829f0a1a147c01680750c5a500c65080770a8e11b45034077906e1e2c63b4075803a0d6c008969b0a1a00b4a50883718ee44bc3ad86b7241100b603a852d284201d414f802d04ea298a016c0750a1a006c008802d018a00740a096ff053e043c323807703935314b22849b0de105060a0829f00ea0314008802d0a5a006c0e48e79039e50740b28e7a839f2a2c51791d520f218b20e4c141005a00441d7829f00ea1434062852d003607249c68547106e45346869121016e04c422d91a3298907260b28862828301d4008802d003a05040e083891cf9050603a8011005a00740e0838902810706286881b09fa01dcb22414180ea14b44a7814080030f84878903f218a54149a7893503023e0c403971300023c62062c011005a01d4296801d0a1a03140d397030d6e0704a9b8adb0eb621f43ca87f30712063c2a3845d12ee0b9c485838114750706008802d003a0314b8186d10dc2069c03a969b0a5a070442d82f114f631bca0e41c1803a0314008969b00ea0e141c482991a1d06666408c7a818b01d4008801d2d3600b4296829f018a06640b2941c833301d4008802d003a5a6c14f80c50a5a05944318a7682cb11744bb82ea82830a7c53e40c58a5a093c53d402d80360a7c01680c514b2508c3e3887f0282387c69a91531c39050614f802d00ea14b400e8a59129e507470d96ff1a3103160168075003a0044b4d835b1c3e54dc0628adb28be1adc311838504a61d543a785f10712388444c8e1129ba332a062c07500220a7c01680c507122984485838114710316008829f00ea0074016969b1c3e14b452e914f10c500b603a829f0a5a006c4a1802d018a29e429689430a1a151441b912f22a628aa09ed4dd131103160168075053e004400e801b018a0aac00e802d0eae0a7c03a850d00220d6c00d92090d6e1d6c43e87f3294218b4a01852d128607649858389146a27ec48b8a46818b0d6c29689c12a6e1d5c4a1813d14d2031431694a1106e04a69f590a0818b147c286878b106e453c2a3402d85d204a403a852d12860a7c53d814105d201d429689430a1a0a7c00e80110026006c1b696ff0a424f643b480d50d6e059413a80c50a8a27bc016883882cb28c44fb9123289d0506174801d055601d4296894300360a7c008801d2d3628cc4fc81d9037a40fa094c2ab003901de098828280eb007403a82ab002604a403b81bd154101de009801100ea0a7c03b81651682006c0ec8cfd01aa40a47aa4077853e01d400e801300ee04a40a096ff16821b040e789d88283004c14f8b1b0a7e0354814814126c9059600e8075053e004cb7f80d520523e0a03bc01d00ea0594155807682cb0a7c0098b1b167e007400880132d360d6ca018b410c5a286c16e4077853e004c03b89df164607245b44077803a004c03a829900ee4e5c59340778036004c00e8011053e5a6c286835b24121adc03b887d0fce1d6c3c781f104a901de009850d0f2a1fcc1368a1b0a8d00b63c8802c80eb004c59e8011002601dc03a829f033214a43168a9b13c247540b24199929e27840b2899910c501de0098b3d002201d414f801d0026143403b881b09fa149c0e08c13129e151c4eb88372c8a45349bd4077853e004c9c1894f13b101d60098b3d00ea0a7c0098077164a530c4ea4077853e004c235897f15c501d600e801100ea0a7c00981c11036355c87840758026007414f819903fe11ac2a48837229a09b403a829100ed09b6275852b277101de009829f033207fc03b8387129e27320ffc9dd16ca0726236893280eb004c14f819900ea072423585db10b22dac16089e083330b4c4ea4075853e0074008801300365a6c1b685210c1a4f640cc85dd054601d44e496e7284106665728a9d03322c8a0e4d6e7155a270454e41998bb201d60de9044802301d40088c6c80eb01d40cc81c903fd074e233941883930cec03a419980ea0044171829f140e14b4b18914d106e072203ac011033100b619a9594802301d4008801d0026006c59b802d04da074c7318e612ba6351a0e9d6ff0a5a074ca0e426d802200b4009826d166d01d6008829f003a004c03a8a71166e14b4136941d08da398c56d86b72e06385a03ac011003a004c01680752dfe0a6459b852d283a119c1c28cd480eb004c008802d00ea09b6296894f1cbd01d65a4894f0a522584a018b44805b004414f8a70802300b4008807504da09e49e2887d0f2a508a13cc011005a01d413682e11cfd09b6009801b04da09e429688f11a9d09e65798ada84db006c57a852d185501161ed84e4805b00b4022801d2e06004400d835b0bfa22ac2d1859b0ac2157c35b87350a0e0a7c1c5801304da1d6c43c887d10521e5413c862d05b6508c28397030d6e1d6c43e879505c909e628384972142441481f91fd095d09b60168045003a004400d829f002609b4316940306ae09e45a0940305250b6ea0185fd08f21a9414c867e84f32bd41c48d7084db006c009829f002228444f0833b1465079e4928ad4808b0044022807503ce14b4b3d824f929e39ea0f3c52d0036253c6a6407580360a7c0088a2b2cf629ea022c011053e004c00d804503ce2bd4a618af0808b27844e7813903820112008c24f00220cec03a424f853e0044127801d2dfe09e2127c29f0026276203ac01300ea07fe00e83850532)))) (q (q (ReplayFast.packedGroup 6 0x440e81771bc50b8600882c701e200040cd80811bd9056e0a6841925e605840ad82df91663522040d5b506e6150ca4d870901010b6e4f082df15c109e628982788447142c238822083ef20dc311914d03eb31ec0c785011361075e6ca8a4a81e3066c000826d04460b84171850d01e20da432b837305b607dc0fa881d0a5214fc2a38379106e21041bb914d0f2e0e34198818f016e37fc20e82e503ae0a245dd42e58eda2284a7788db19d10b8e0fb80111bd50b86000801103ee0a1412384370a1a3b5c41b8841229a1e5c16d8379071a0cc4a488cdd05122f7a16dc1f714f10a1612384370a52143452880bb1bb9088e0fb801104460a1400080f10a4607dc40e915725561adc16d926f1d190b6e0fb881d05b614a4286847106f2151c41b8841229a1e5c1c683312c6233c41448bf085b7225474942858022091c21b81f70a1a3b5c41b914d1d2658c4a488e42844737d40009631112a20720fbc19b03ee0004142881c83ef0b4c07881f705b600020fbc0f103ee148411192ab0001088e11180110c92152441b914d2922374a126d4911ae9088e0088a4a83ef066c04494a103ee03c41268089002214341638ed7106e4534111800108e20dcc170898d260d0b861708df2849b03c400082d3049a0b6e1b98900849b00441638549106e4534126822285a7066c136c01107b1093617094911ba9091e001800084474f3452641ff86f609320ebc379196903c60eb801103360004001843720f214a40ff80f10446142c5bd82219936151a078c0f103fe075c008819b0002000c21b817720f2398400081d70022066c001843720f2326c294850b1ede151c4cc8e1c81e307fc11081d70022066c0008003086e05dc83c850b15020dec169853d23b620dc8a6912f06ee06340c7875d0eb603c409880b70c461adc0b180ed073a1322111c1d700220004001843720f229e2110c1ff03ae00440cd8001000610dc83c855483ff00440cd81d70002000c21b90791bd5075e0008e7f03fe066c28680110006075c21b41ff9bda0046000828b002103c65219079148900460cd801081132074000401180220b6c8c74011849e0042040c53d048d00460d1801080ab52446ce4011800222fc02a819b000618b4110815902ee008428585290176004414e835b011211c42a39481106e20ec3128629229a44bc9f5929f0fbe525489e91391a024c8405e80b9026204cc35b86bd210e131c1d68b8f12361ffc3c0877f0baa0204111408980220d6c14e802106d60b6c0ff8add04da267407840118336000c31685290a1602ec0ac817720f2008416d853f15be33746838cf108e2151c3f788371076188c8a68815292a004405b8ccf281e0e8c044829d172908860cd8a1880ab000445f82e30336142c001862d0a5201542388547106e4534897818d227204c435b8221070a2ba488c838506fe2bf2110c5290a1611c42a38837225e44e435b914d031a04c41c282c720f205dc9f58d01167e0a741ad902d2642131c59b40558336000c31685290a160b8c05d80ef05b626741c28fd5165e151c41b914d225e52540c68e69227202dc09886230d6e0884578834f05f24464a8a8b031552079402a8fa48443066c29f82c7222e0882171c19b070a276216fc0e116810b76147800085b70a9400042d393c241e44ef42d181823112160c34d0af252ea151c7732442237214fd431030d0a4e1a682918af21d4a141c63b1066579c481427991fe287a136c385070232ca078d3db09fe1c4c37980f10e9e49642de88d90dc21874304827904de02dc136845d1c4e39aa13cc4f709fa4c844ab84c284db0e1474f8d0883770b1c0dd932129a609b213ad06920b20fcc77441bd837a4f9a136c2d10319045627e8114821f043c70687031b05094e0ae92d0849f524c00041ff82b259ec67741f39cbe59ec6a641f1a5fa1d4a0e7c8c91bdd072657394b515e1070625f8f1c83370004146819a83430aecb13419b83360e140d38ca30337069c0d083d515a906664648cbc810b0dec042419781521e720b9c37d162505061a081f2827b03d444841378a3e4572087c4cd1bf9004e27f8012818b5c0478d40b18a3221ba03bc37b016101d6065817280430b1c010402d8416065a00ec36512d9004e27d8aec80030a7c00e80c5000200b48c78299070a302a008c3af031a063c09880b7039253142cd845a8003004c0008075002200b462b83af0a5a143403b854708ba25dc63b40778a3e20dc8a6912f033231da009c00100ea0a7c28680110a3e004c01689cb15922ae48ea83af12ee18b422e84790a52151c5628e531711000600e836d2dfe004403a829f0a3e1094009802d0a7e2af41c0807717ba206c27e876b021e0e1409b83af2c8a50c46398000826f30c45538c08821f01d414f801d002200b40e08a0480ef00b4009819b157901d614f850d0022147c009802d00ea01dc3168499157a14b42a2883718f631da062c013005a2af203ad4a1106e44bc8a68075053e1434008801d002600b400d8077018a0e04087819b18ee525489e875d0eb602dc09886230d6e132491183b9026e05048a8801b0aae04f460b4141985230f41a2929e826f14a400d914b191a23ac613410fa94220dc897914d07c2006c29f868108d6124463b87ef292a188c05b89911a02307a062cab3026e2b2203bc01d053e) (q (ReplayFast.packedGroup 6 0x84000824301da14fc0a0810920f244e431182850d6e13241c483bb02e622cc6a48163033e07ec27f959b050e1a6c6ff4141810237b2099c0ad294220dc099834d02520df4529413386fa294c83c8a50824302240408021000204cc147834d0242143405694a1106e45340c6813101da000401080110a7e42840d693eb02c639646958f1d023e38bc04b82de8267020405694a110821e5c41b8011026638344908eb08267004405690791d05048605694a10022295464d8a908103056c0408121000202b409994a1106e45341c1949306fa0932099c38306fa28da090c02101020224000828b0042000428680ad294220dc8a6818f051e0634099803105ea035c05c8001292600841b982ff0a4214fc3b4876b0daa335c0fe83890242058c175848f2016419c03181b102a104861be8b0a81030084000828b0042000405694a1106e453414785290022524c038808129223954444833105122f82044c0ad01120df4010815902a6378a044c089024200840008153051e0504144833102990486056850d004200442948545106e45340ac812082b700840acc28b00010536008815317e905060088e9111122a12085c0111b8a367c5e98dbe815b00040cd881c804300840d1810b06fa02b465e410b815a004467640ad870e02b206cc163258d01c6008819b00e22952056c3790042068c04fc0111bdd01c6008819b2d7a378428681d3031d00860cd802080ab5bfc0d640218042000429f82a50359008602a8b3d011201c42948021015a027c23880550a7e036428683870a8e2b8441b9481229a44bc311818d12e2063a06cc00108e20044b3f838715be14340f3877080e314a401080ad013e11c402a801100e22bdc00d8147208e2dac28694810a8e188c41b883b229a44bc40a9495227202dc35b951529a2132455785c9164d01c600880550a520084056809f08e214fc2868547106e4534897818d031e04c405b807116d644e4b26946280e3004402a80ad0042143404f84710a52151c00080d9162e20e43c891572cfe1adc5b48741053a1aca010c08900aa01c4010838700222d0a038c09f00aa01c4085838702b22b840bb8ad68217015404f80ad00e200048ab86b7070e05649378ad680e314a42388011169e01c457b40ad8022091cb71809f00aa042c00880ad1669042e1c380d715a503660088fac813f015400889cd070e278a02ac389070a004402a809f1a160364679810b1a1e004468584710a1614b42a38837229a1fbc311851f0a7e07d2085c24f00a903660ac84710a5a01c204fca19070e02060088a7c80ab01541c2808101ae334a040c52d0022337c0568d0a80ab00441c283891441004600880550102006c169828f02d90206008805501020b740b6408180aa027c1bd8ae880230204008801b2af604fc0cd800304860dbc169853d2a3a03641aa810b2aee22cc4c9817b120a0d4c45e9475050d0366a4d80d92a2e0aa209fc36f068250ac0a082bb261257dca2e401180aa004404f813f06ee347209fc08100aa004404f837b03d22bc2008c19b0002004404f80550a1a2074294808104ee151c41b912f25da09b4420879710761e4c1c68377027e237c68a413f80aa09dc06c86650d1a03c639e8d4e817722cc03a88d2802309b402a80110102027c1bb81e91a3d00460cd800100220204361809f00aa207405d8d67294221043cb889705122ea205dc08100221b0c02a8d4f0102027c00886c300aa02ec238837b2da21524191833710761eb40a6915728161ab429e86c3041248fc06d80f102061bd403f813f2cd505361448a9681772074518850d029a3b5a008c0550022091c21b852902b6350c51785090175056e0088247086e14a404f808100aa00042a1837b02b605946a7815b08e2015400085492da220dc41d8337065a45343d681bb2922344a0ddc1bf01b6040406082891741059657389450391056e02a80010a86004412384370a5228a451894b5029b21043cb88970512279a078d1570cae0dcc12185a30cfa09ba04fc05500223492040c19b00aa05b4136405585a603c402a95b5293e2e6c07888a50002527cada88470542526c00887750be2066c40e85290a1a37b40bb80810176378c93386e10646061404f88370a8e11749d78977260d027e8a6818d0262131c0dd83b91db62f0a040c0110336000407895b5293e211c1508a15146e520c4f540558336000440e852905a603c4163853f013e020428681f711be015473d815b017607cc0a681650a8e20dc8a6912f06ee06340c7875d1b3204c405b82e082b70ddc520405581e207dc46f850d058e00040cd8081103a14a429f805502ee2f4c1119479029a0594a4085470c4620dc8a68377031a063c4988a3a80ab03c446f850d0336000440e85290a7a4e342a38837108245343cb9631031a4a8c0988a451b62056c02a41f78a1a0b1c07880010336020440e852903ee39ec11081f285c3188c88b41f3858e07ca0fbc50d0336000440e852903ee05dc1118a71044308840b2c16525e907de28682c701e200040cd8081103a14a49c683790a8e20dc420914d0f2e0ddc0c6838d196e04c4191871301b2058c18f92cb1e39027e008819b00020b4c07882c701020b842868de905c6066c000881d0a5214fc172851f013e52040fb854685cb066c000881d0a522f4c6e942e38336) (ReplayFast.packedGroup 6 0x30c0c882dc8187087c06181918a2a26ea061c2510186047c28a819102720bd40ec80f504a2109406a811f01863d3a0c8d5a50321087e061842504a203d4191815100e20e0c06a84eb049e047c28a8357043e09dc0c88f370f861f043f287ed2c3a0b5c17586b712520bd4b0b878505ca0e947a6427781ea054406182cd02723d4c17a86dd05d621ecb0e421f84ee4c6c9be9389262e4de4263821f02720bd21abc0f504a20ae2127c4eb06620d5c8b7824e86af13ac03880f506620e0c1ab815127aa0df413644eb80e20b7407a838302a206b49b4837d05790d5e07a82510561031e05f80c706ad13a612880bf05cd139e12880bf28b1136624085fd081a1d4c8d696e4880717f424085c70b8a100c4c544d188c603047bb44c989823c82262c5b5252d0b4605f82d08983322c0269706870f3c8c3418f2484133f6c1048fe084473dec7b683e51ee9074636481d1294d08261f28fd883e707cc1118387041107ce1be837903e50c761728377063912be2888e1285c70b7418a82f524a60b8a255d6731c4912a6328896e893b0b7417a967b05d51256021924e89271e141df8043030d123e841908d07de425a23fc607288e183223dc47b1d923e8c1078f9688f711ec76282111d8511ee10e8f9088eb0fa47894473a06e5b546aa8ee688e30fd48c043c9a0aa08440e942fba6ba0bec2ce83c888db402480283e31ffd119e8429091085a3d9a0e7c467011106660cc81cf199111ae1a0945488cf0dec056446584ca3b6a22fc1a914ed116e688817b1b1d114699f923f251a01e495794ee886b0124970443389ae30e4281442988ee06ea180c93d1f4e41da169c301064e0b4a14bc1590532027c14b8158843f3d0479d821f1d690a5e14b80d6883711a47264133826602ea20cd0611fe6133c83f43f7979a2e74b3d8bc687b3107cb3a407581de01d20a8c3d502a202b4199815287ab01c406b43c9809a0f121ddc8cb1bf620821cec40900860f0a000c00111ed0e660008968872f00041e4438380022e9a1b5c0012c150d9e000952086b3000460743578002299a1a9c00108e90d3e0008cb0867b000468d433b8002365a18ec0011b150c560008d7a860300046dc42f5800237c2178c0011d150bae0008e0285d300046ec42e580023732171c0011c010b860008c2485bf00046a042dd800234a2169c0011ac10af60008d648553000461d429d80023192146c00118950a2e0008b7c850b00045db427780022f22137c00117f109b60008bfa84bb00045ed424f80022fda126c00108e5091e0008cd884470004660422180022d7a104c0011c0907de0008eaa83eb000475441f3800234120f4c21b042a408a0e9d0752086083485141c98cc61ad2083c0ab020e59ca079c00d00160a3407941bb8a3a15420cdc6030bee17f40d4817318b5063605f80c116e905ce0b9936c82ef147447a41738fc210e206cc57901b105b60008be482cb166411c860882c30004638415f800239c20adc0011c6905660008ce482ab0f5c9ca85c10ea5054e0008d4a82a30004739414d80022d720a0c00103522d7209ac64b25b244fc7cc959a826704cc57586bf15e904ce36091fa8253057c35b882f2406440a090c0011c0234a43628df0823f0004625969d1a51043e0008aee8217000470c410982122fcc3608ba482131afc3628bac81af000453a40bda9b606d205dcb4b16cd02e60008e74815b00046f3409f80020552047c70d128d02260008b3a81030d7456c407180020972010c0011b4900761f0808e8037000437c8c3a8023199c73d40099cfa29f42378e20800739dc000c0210002006c147800306fa000c000801b0042090c040828b19f1000e0448377003a0044000801b00421d5c044809f0a16090c0cd800300e202040c980ad0a520dbc4a98dbf021611c4a4085470c4620dc4209147229a1e5c89e949505120e3405e80b9177e0c8c19b939d1b860af44db88b31b6601d46a4813511a6014c004922d261e405a04fc00100360084121819b010200441bb8a468113000400d80210516027a00ec01d06ee1434000801b0042090c0cd8081015a14a40088dc5148e36fc31a847112c6367a00ec50d0002006c010819b00e202b4294828b06de00447078a551c12502c31a84712af63784b5e8547106e20ec8a687ad2bd604c404483550dbe55dc1a982f91166041403f818702c2098c9f1801d09f6461a044c0010036008414580110336090c0018081015a1cb4087911481030dbc90040718002066c00d802105160f62000c02100020a2c040837d00e23492040c0111aa601c60cd80890102035c0108001051602b4a5080710706143441b914d031a04c48978001004214fc084913906fa1adc51b84c7049a0eec0d6887109fa127405d410980e20e0c1be8d8080e30004084850d015a528441b914d031a04c44208797225e14a400080210a7e047c89c86b702425244038887125e613f424e81ad017702ec20c4071802201c49518d9e8243004418e8a54823f004470792a31b89035e0ad80d682130a2c01040d782420df40008021051e048404480810266035c05694a1106e04241a681291bbe14348a6818d026203b429f8e07214211c416682c9035a43c4889903f02c6124478e811f01464892084c12106fa0484044850d015a528441b914d031a04c40c780b7225e))) (q (ReplayFast.packedGroup 6 0xd1c08886450c7215e4b3440d9829a06b4088864d029a0d3431c864502c6036495a856703f207f41584111869a043408b81112b7e0aa495584fb29b606d42f28290822f043414d814d043e121c977876b0d4a1d2408b41118552043408896ff050226341b08363268e0b040da4111822205b436d820105250b062bc834d05820c6c0fc82b082db043410086a525de0d34b0b848a8223043410086a5022252343b2836323490446086811109f61884125851d01ae13e421085690ac2080435280d5247618dc16b82ab03b6031c1a681a3252202247978f2b1e66086c0b64111821a10842b482010d4a48ec31b876b27de0d8c310850102220b5e24582d7035a06040b192d10d990b5e24582d705c606b40b18f1c85c74f0c4da919c85af104cb7081ad069a058c24a4111821a1dac1b093ef0ac20804352923b0c6e4c3424083bd02220a541a594250e322a240d2819f2d8a0b5a16ac18f289612ba0cfc361045a05f418c41118ac20ef41b1862109fe10840ed834d05620d8c1b087530e322a240cf827b02220c620cfc0d5050e46a40cf82e305aa0b9c1c4837d13a50c2e4f9926f13cd0b8e06a82d5018201cc16fc37b1ba50b567ba8f7b1ec63db47a783e504362f42100c2a9021a17c435185e50bfe06d416a82b10402244c28e862109fe154216ac5f10bca0aa40da810d27de5c2414c834709f61d0ca1283650c410aa6367917109f21d92100c2b10496188427d87650ed61d243a18361297d06f62f285f1021a4b644c686cf06c62e62086c6990219045e3a18361284904363ab8681022e006c08686450c720a4a086c1bd0eae1a0408b801b125218dc0a6869b05aa26d41a687550ea61b6c15493950af2042c30e861b05ca0b7c171820106e64aac27b81ad19fe1dcc08642e38d36045c3ab8681003618dc49481bd05aa0d343aa86db136a1d4c9ca82a9021615e430d82df05ca053406b82b128d25bfc268815a85bf0b940a680d7054208d404d8877226e5ad424780d50592134416f42d5822e1a6c0de87570d02006c49482d506961d543a98719272a042c172809b226e060410442d58d3606f43ab8681022e006c4948637029a26d41a687550ea64e5408582e527e2361410441bd8eae1a0408b801b12521a6c0de840d05aa0ec41a6841085ab045c0a6869b037a4cc43ab8681003624a420696b3082a0b5417196ff29260aa405182b0837b1d5c34081170036053434d85c7037a5bfca49864b05024b6429186cf055206d4158861b0696115c3a996d90e324baa0dec1170eae1a0400d81bd0db60d343aa41bd8b8e1d5c3408117003624a40a6869b037a0b8c36782a9036a0c543a9834706960ac41b9831d26ce0c2cac9431da756540218ac71927563922171c7570d02045c00d814d25ae1d2c3aa97090af20d2c33582b0837b1d5c3408117003618e447e85792829045e34a8116823b06f458c41178d321a6c28e8551205e25f49d992ef26e61dac36782a906c20b8c08b82b106ba028c6818753232e136c18c94b8822f0b8c97786990d3648ec4be811d022e105c20193aa85c714743b5836125de0aa436793730d321a6c2a88537205e25f49d981a9258a0ac41ae875329720c540be82e2862b0c6496582e385ca0b5e03b8b1a837b2a7457281bd15710b4e16b82d285c3305c12b8d1285a740247fd83e520010b0e2738c5485531b6c7cd42a387022b4214ec6db25dd0a161e08bd5077d093e5268a5322da289210cd1370b420a9c259841d0781080610082a5013d08060d380d683cb58c48b2850e817702ec0d5839881770e640e481a5017507261bd8d2c80ab35341278ead0d8e3a32010c16b0e3e0b0c92081c8803702e414e815f0042015400d82a502be0a7405c802100aa006c14781e5062a0de41a741e586ee02b200dc07100360a2c12e80c3052e0dfc142401b81ea006c15894f500e20794061836b05d107961b5828c81d30b7c06182e0803701c41b68299052e321c0d18391003608041018015002e15ac2b488a28037031c07a80d500363d240f2833b27ce0aa200dc0f5021e038400d81e51eae3cb410c821b065e03a475c8f5b05a617f4086401b80360cf202ac15f053a02e402a96ff2361015617180551aba0daa02ac055293e0a8a02ac36b05c5008605c829d02be0d5c02a829500410b8eb7f80ac80430084151d6ff00e207cc1b4836705c5008607a835d0bfe0a5415184792dfe524c8f780210016026c18e82410706469a18ec00b0ee6478c8da92232d8a0c72010c0f506ba17fc14a82a325b21b3ca49898d06c60a048f7864b280a1a6c9a381b5004209041c1c5cd0ea5008632591ef06ba17fc14a80f507420a8c140847907861174b7f807f012a05f41c180b7020a1eb43fb80ad00424a8c0a94383a2f638b41ec42a39aba0a04a49864b0a465bfcac48753248a478c15192cc80ab0a7407a815f017201541abc29d02be0e0c07a8d5e81130d5c04440c781ea031a1c1c38305390e861ae85ff2b390e0e0d18383015a056c01094e125450e0e0d18071067a0ddc16e42218346088214ec14d01ad031e06080c705390d5e070815885d701c424e42e5ad2211c423a8f0483b304240ec8c0085af11b41f783e91ff109de2b183a084df2e4c942424f8d821b14747421f8a3a05320ecc75702122fc43638baa832355e413740c3843e) (q (ReplayFast.packedGroup 6 0x5c1cb669452855f3c1c1a38f0e83430ab4331918d06de0682155c05b05d5065e0d785b5067a18443eb87dd0aba1f3a02bc12500ae03dc0cb42a58a66472a14cc0d91d450a5e964824c84ab06cc183870684430fac86d4161890225f2087c2af021e054e0d580d6821f06ac000407181f203f4761400180e200040a9816080030aac152810f03460fcc0004161854a05820a9c0bf04aa55cca65410f855e0f540a9407180e25bfc14b8385044101c60d181ab05560a941fa8071021e030415780d5053203bc0448f2b011203bc06a83d526ee4c5c1c88f2d1d66084c797410fa7ce0a2a038c1ab054a0aac14b8071070a043a1fac1ab02b5091e1bc824687e70e1414b43f1a422409a1f7c6a925050fb62e282a687d745e488843e98d6e5c1c0ec43e781822c2a1f2c4f9260a4e2c75143e3a1b643b41a390c087c314646b542198a6608649cf43d999d642b21e5d07d20320c1c88e43ab87c2177a1d4c3e10bc10d4e1f08352874b0f841d543a187c20ea21cec3e1079509361f0824c8217176c085439987e6042a043c08702150e0e231810a86ff11bc085436b87e2042a1b4c3ef02150d961f6810a86c70fac085435787d2042a1a7c3e702150d2e1f2810a868f0f8c085434387ea042a16ac5d702150aa616a90d484774c8c154419f8476067a0e8c36f03a100460088e8281e703cc38b433f86ba49aa100c5c104010cf602f84c486770ffc228431d89ae128a18dc5970739087ea2b821e841b08349cc43158d96087a185c20b1b790b9e94c96f905210b6e2cb8ac284331464299891d09325c1c2e584c32366002c10c427984f20b6a172d24109323aba15bc141056d008e3b580230ec90b8e21b93ef0c59081e1a6835d040d0b8604f80d685af1c2c6fd42d5a01a133c8814225844a4c62070caa101c22e32169c45f02bd0b0e0d4815e85833f7cacd845709c610743b042a989d231aa0b6cef502da3b1c79742a389324a04281429d919a29e214dc47f0523223c20b810a84eb11840854223885e420210fc14d07a9083610f851d07a908268de93570876472a100c3ff28dd07e60fc8e950d8e35ba0fcc6bf0d82356a047c8c106860364ac7808f0cdd076e300956e837b449c2a5416d81f603e475d4163882a0b94085414f88ce3d7c2158f60827b5b1408541358a6612644ba935322b50456327847d2e15042e08581151b91042e0d5810a822b0dec08a411d867e23ea08ac10b034a2c6a088d113220a1cdc88a410d8c5e4f2203ec3bd078601f4a5640d989f25ca2062c5331365016e340875701b2006c28e8291021a0d7402d85e50e8e48dc97787690d3a159c08a855080b704341ad811105221d5c34080d9003606a40d293b30d961cd40c2818301aa031422d8135023a07e4b6291ab00b601cc09e8139133e51b209ec20106f6293202dcebd1ef63db402d8274823b1d5c34080d900360a4408881a9276603541618f82818b1d5c34080d9003606a408893b301aa04340bf835d06b60a440d286cb086e03146c382c3023a053c7a340c58eae1a0406c801b021a04440c28291027a0314350923a827b147409a888f2d8a15341eb856b0ad206f209ac3bd2afe0a7208bc51d022d044614887570d02036400d970108fa04d4a56410d822217942f887570d02036400d851d021a1a8c2a884ff0d3e045e977876b0d9e0d8c90241118eae1a0406c801b03560a440d481a527661b2c086959d235a1d543a986db022211f408c83bd022e04f40bd928d02fa5b140b18437259a05a431c842101d6484c0ed8225041605b458d83891a75058e2668c8528f6501414d413d8eae1a0406c801b0ea61d5436d811705225674088847d077a15349d9811908ba46b40d481a502c64e546428209030e01fc3ab868100364ecc10682a304460aa41c0813c85530e2417342a380e6088a106cd8705860b543e187ad070204144ea4209830250c4b62829a82c70a443ab868101b2006c28e86cb021a4b3438a86390ed60d8c310850109c24acca0d4117a38a2262039c07327ee275a088c7570d02036400d87550db61d4c8d6959d03560a440d481a527661b2c086897d02c61a948178c85272a0ef4311820d022209c4158811705a6082411a96c48413123c06a84370552060481f820905920b840a789cf09a22b9a08bc27101de0354161811716360384798420da8f605f4a0282a882231d5c34080d900361d5436d93b30d9604440ed94312ced044608686a50c460a443ab868101b2006c3aa86db2b3a058c1de875312fa4e548d6902f190a06a40d584370d6e06949d986cb055206040888295207e08341518d86841b082424782d305920b840a78acc822303540888209091e21dc164820d061613445d0420da0ca086c106905f07c6416a088cd87022206e4193832b1a410aa6172829b84823b5408842918eae1a0406c801b0a3a06a49d9810d090217f4898897d02c61a943228639052256743aa8753082223a426c429181aa25f40d286cb030a0d7420b93dd05220f1436e80b0852310548cb83e10e2e3bda100c0c1017e31820b6c0d505863cf47a28f411e723ca40b68f4283f33f8476783f31fb106f68da8015002e23520b6c5890d71058e086864b037a1a92088cd8707022a7206cc1110c72191414980d90a3a044434e85e50ace5ca48b84117940a095c52b40d981b2) (ReplayFast.packedGroup 6 0x50a400285332356064c2718321093e46443b54193a366005428e8533036e0dcc9388423295a0ae2048c073261605ac0c39277012204f48d5831f0e4e46ccaee93c2812302440c984e512ce0a620c9c595235616ac2e0831f2786181438f823d1ec902462998091235616ac18f93c323123d92048c59509ca138438f8f6509f2008a039c533261605ac1f28551030a1a3c272972d0e3e024403991c912ce008a039c09102d614cc0c2868f09c2140427287270e3e5cb41f2930b00e612a43b5802306c2168418c966d22f501ce048816b030a1a3cb9681a90a660f942a881a5091a124c9d980d5060e064c039409182d614cc0c2868f09c21404272871f2e5a06ac0d483e50aa206040d2930b231a3d9422d86630b360aec11894a3012211f41b78483033e52c413680d502420c1c0c69123066e0b42136ca63140e18c40c989e0833f067cadd423d86e2068a118c16b06821a3c272871f020206a4a4785330aa24c2c246823109524622118c16b0a66138428084e50e3e5cb48c6845b0b365334b36848283ef0d040d4818105f22f5c24141f5830204f20f9c085034a01ca0c9c141010a064c1c48a7c8327027c22e810f00fe38fc16f409f818202fc62f40858282021498181932399021604f808483471474a2641518d361dea04fc1ab013d048685290870696422a056c1a30007000c056411f813e07cc1ea809f052a047c09082bd05e209b4b1883310f821fb4b00916d03ea016c0fb412186fa047e14a83d501ae0b7417a96310f821fb415582f507aa0b7409c815102420b64147811e813f043c04f41eb879240aa0cbc4b726b1065628d92a882a716f43068609271e00fc9b64091a17a43f41a590d6810f0dfc1c18e3680b33ef439c8fba802305040a980110b2e17d42fd82e100b208c48d580b880b3004411e81530bea17ec2fc820b0b3240dc2cb85950abe15fc85c90672e3600ec0e287cb0ff6016421c955f04e24dbc86992b302b501663fd859521f2164c87a8599206e06bc2af857f110243dc2da8611067a1e047da86a705fa43ec8698a870c1d004616985fb0b2e11642ca823d0bf6165c9a880110b32082c8628f192142444c81f9017005e4d343e694448023165c2fd801100b241c48d5845880b3154c008c55f0bf6065c17e85f90bea065444080f50922164c2ca92ef03621234212823d0b32165c2bf820b00b2021c4c1828b1dfa3c947818ee31e12184401d934d0f961f443fd8395100a00449b74087847e3c9a02cc07f010e0a2c02c90cb069e439202cc0590afe07ac843903121624d343e587fb0122494486682ff0c1d07ae02c81b1069e438c84590350b6a18449a687cb0fa21fec3c0880503d600461d686bb0021065e2fc85fb0bea065444085930b2a08f42cc85970afe082c4c181971f7e16642cb859504fe021c889805f0b32428481f934d05961ecc3e587b905fe1fec307833d223509fe77e8f251e4e3c0c771833d007621ca0cbcfbf04fe3c947938f231e063b8c01d819684ff021c889903f221e065c8854195832a08f4850419584fe17d42fd80f50922164c2ca92ef0b2e17e422f96f926a20cec64591dd032a11861819016832b36a47df8461032a405a230cb072b822cda22fc5fb05a6165c22ccf19218a0d3c86f42d38bf2260a13fc5f50bf603d46ab877b04fe557a161d20b236e116212ac5b904a902e605c90b282bf49c49ca415382a617d42fd815f1c6e0e0c169415f8bea054c2cb85fb0abe0b0c53b815f08be4acc77f82fd01f63eba22fc15f0b2e17ec22f823f1dfd088e4a6939082bf17ec1a3836b0bf2164c2cb845d0bea054c73c84250b3216542af857f02be088c11f8ed882bf0dac0af92b307ae46ac9a88c8b1cbe08f42308d4d0d8a3c52230c20d287639ec6d386bf1df63bbc1818ed2844700ec105823d047e3bcc11182cb269a35343e8820d100a39ec35f83ac88bf0d8c85642c38bea0b0c0a9c1410bf60dfc0a98a4b06fe0d9e06b81a51139054e2fd837f02a50d6656184b50abe097400a91b285cb0e6c17243438e2237a2174c37d17d9088e11190d11e1e0d3c85b42af873242fc7d78f6d20b20cf43cd808a851b14cc40693931d450a2e79190e1069e4322111c223215e0d8c780422386d60aba0a7c4670446053a12ec5610772108a123d105068643c20dfc1bf09f214640ac81ac837f12e40add0c521e20dac78c4159a82e583a080c4f902d613dc27091ab0905000e04f837d0005027e0a080d7013e02b4080837902b104060a094f481d3500c1af40c7821e027a061cf1921be0d9488240b99e220d3c8694089990a409200dc10f090211e40ad84850902006c05680d70646565a00dc48108f2056c240848501ae0304240848507aa006c06b84790112031c05c825d01860a2a063c28d01860ba205cc481090a0f5423c801b01ae022407480d506623daa044c481090a11e422e828f015a035c05c87ad0202036c0448367037e07ca05cc7c32922091a00dc4810d02121423c82a1021e02e43ab801b00b6054406b80c701aa0d247b540b98542121424080d708f2043c14a80ad06b202e4913815a86b30de41ac40bd904202f222dc4b32c5d114654690ee882b3ef47c784cf1f61100e3aa913505b6322a1fac74506bd0fce7d98fb106ae3eda1f5cfaf1f620d2c7db43079ef63db41a58f7485d7))))) (q (q (q (ReplayFast.packedGroup 6 0xc341a482a1052216740b183d504da514447e877b07aa514439580c4861b06140bf847d03260a442ce82fd01260f54048826d06be008441081b506ea186418680c485fb06140bf847d0326024c1ea8183012209b417e834d06aa0b5c2fe83bb03f203141ba8291238e167400781b52d424a1a108c47308f603e407d8ebf1d6e084475c447d8126061423e830f052209b4169957e88fb1a7c049c26d01260c260d581f8849f09b4b5241e5a18e0ae2049c17f03060c8c0d280910282188c13680930376500c17e834d06aa093c6d5825f1bbe348c0f28dd484bf24ec6f6424fa74e0df4127409384da06ec0494071a06e01c47a94193a28a5952079c199000a2392049c17f030a069404880930522058c2ce86590c2e097c1a88341101a03cc12e927106c103ce32f836f0b3a4ab492183c505f603cc0c9425f830a024c148859d0cb21864956865f03060694048814127020b7c1e2871704be09a4144830906bd097e0c28093052216740c1938105be0f1400786590c32197c0bf80d704d209b412f40939bf2024a23cc04d238d11de0a082b888eb09b42594471a1fe43ac1ab90d888db172c236446f9efe3da2236d5f1025111ae844908d068e420a055c0ab216642b41ab90ba815702ac867834b21cd02ae1a3836921a9000e0558002823f047c00141f383e6000a0cac1950005054e0a98002851b0a340014467a312000a231d72d00050a6614c8002834306840014115822a000a0b0c16100050fc61f8800288bf3a8c00143e187c2000a201c403000510e69748002854b0a9400142eb85d6000a1f4c3e90005023e047800284330864001401f803e000a217d18b000510a697380028827514c00143e5979e000a06cc0d9000501f603e8002850b0a1400143d592fa000a1e4c4c9000503160628002822f045c00143ad8852000a0cdc19b000506ee0dd800282e705cc001417782ee000a1ccd36d00050e5e2b28002872b3b7c001437191de000a1b6d02700050d8648e8002869f4bbc0014345a77e000a058c0b100050cf6981800286774c44001430f92ea000a17ed2a700050bd64d3800285e34a7400142e1a05e000a16fd70700050b76b85800285b32fbc00142d3a95a000a15ed3b700050aee9d98002855b0ab400142aba422000a145d229000509fe21c800284eb464c001426d8a66000a12ec519000508f629a8002846314dc00141a5834a000a113c47d0005089623b800283f3154400141f78a9e000a0fac54d000507a628e80028357146c00141a99ee2000a09dc003027605f480a8185213e06a40f4840707fa43bc86e80650356085410d906f207a51fc11291091f021a1c21783968357000c0d581a5178a07ae1bd8aa083d3405484f8043014a01b4837831f060608545da413b800606047f4817d202a061484f804301460f041e184a5123a04ec888929921ba0d5c877854d087612ca09dc20b024a04ec926903d044e41ba0f3c55f0785074e56594c316d5073e2ff848c815b01bc9754087810e02b4531413d882604f20dfc95726c21d520dbc03b268906b642495b6833318340088604832300fc2ca874e82b34c0431e40b3a642255c14840ab816602ac8c9414d870a2cda08fc4a11d4504065d58c012cf62fc2025c04b1b8d035e0a082e10356477417081a50cf6443c0f3837b0331031e331911303b201540859104815b09d40438a76802707ac0f481d28003050405684990002035c0ac80c703590006080800102d62474b968c8b0e4e46cc00a801308760a92009cc8b2e0e13042998012815b477408080010ba64c2c0b580ad034a14cc08f818503ee1a3c2728727032252b400291132142441439e814d0175064624681912226068e05d813303460e240fc41a39aa2067e3628e62815b02b4248810f0359047e0b5819f023e068c0618459034f1254b5f411f833e06940808001261605ac1a08349034e06dc09a80c317de259408f92af23663b6c97787170e4e07648b08111053a3f1a0dbc78d09ca11642cb92dc834f0c3cac141a3a35634e48d9419f82d6002c0cf81832786069c0d180c2834f5afc22c81a3a35657720cfc10100024c2c0b5846b030e0d246e7800b023e04d20c8c56725dd053625492ee826b3c6486283992209047e5f789652d7e4bbc06191ab1db60764889410182d60244001853312ea031414c85510e4e4e2c0d4851b020246cc0df800b27860a141484003800602460d581a7021e0b82039d09706ae4222009c7850782097425a40058c1a00448b54001800a02b40008345039d000600280130282035c1708001023d004e00280ad261605ac00991ab09ca4e7c38f872709ee0504048807306da06b2009c00502d634c418f871f0e4e004c9cf84f700e64c2c0a0809182d64e7c27b871f09320f5490e94f303ea130a039c14d0ed6159c170401382d60c7c393871f1a620014985868f030e04c40a384bd00e6004c93840738d6e53cc6b182411daa0642002d30b02d614cc03980050a3206a44ba9241273e06ac38f87271dda46ac8d98015001602440c381471a6204d43788d630ac253cc120819f24e211f4211419fa3ba459c18c8193a2be0ada09ac76b034612a42464091893214cc0b592410a320d0499c8183026a0f82002c073261605ac0488341068a0d240029429246e06a40c984e5054e04f20c9c6630a3a) (q (ReplayFast.packedGroup 6 0x26c0518237002209b41049449035605f40c28181034a0244231831b226e1d943aa82f92226072409941a384da07e202ac01f002101160498011014605f41368e89064a1382008c0a3013605f40c28181050a004402287532716082c266822d00a902160be828c80ab431402a9097201a3f8486a945b20d101561a590de808b004411b80a30282073a008c2370146000404a809b02fa09b4022801101e617a434e86972366047c0ea80270842496a022c045046e07dc0c080a301360a141a48001012a05f40c281a50282015404282bb01aa0ca47c181f303460dd48d994290251068e27295570d421d92042c0a30282123411b4055808a0604051809b050a0d2402a80bb0cc6444a02ac1810146026c1428349008a198c0d2911302660b5402a808503450b5616a910486eb07dc05182fd85fa49c212fcd9b04be377217ec50106490a362508325023d011611b81810146026c1428349012a05f40c281a502824cb4013828d05fa119c0228329218a07dc88584311f0602bc1af90df24e219e21afc34b22090ca624682a101aa448c14a80ef053a3cc217ec2370146050424686a1046d0a3604d82370302028c000817d030a06940488141051a1a84a35428d94c60a141a48467008a0a3471c404584720be47b28044851b119c4578dd51bbe1afc8828adb05aa317c1508e3684bf390c72b926d1a8909661998b96846f028c106c26d03f205f4344416984be05a4b27817f053105a612f8259265a0c3c049826d065208dc17e85bf2c1a0014ae681d5041a0d440b442378652097c187809304da0b8414684e509be05fc0be849f0dde0be41af82370c190d7e13684df081e4d742ad8fde851b0b8499685bf000a181c1a8958502d3028c0b4828d081d0ca612f830f012609b41ea832903f2036414c84fb09be05fc7b288f9285e4d0a194c3d504be0964187826d06520bf42df8f6503aa182c0bf823705f10bf613682fc86530f54996826d0bce07540bf817d02d2103c14682fd81b2137a146c26d09ae3d9417c935d033e473a12fc17b053109660b58298831714440c584b083c30b7c15081e083cb09b4184405980b23ea20cfc1ab22b1024e1368309012602446e981410122024c52586230122024c1ea825e81ff374c52584691bd1024e1bd81a5028227640f881a51686024c0cf81a50122188c1708b0d01fe0a3459940ff967e0a347608ae71a7e22ba049c1a501222c3412c81f1034a0504311809313c60b844f08977094e2cdc09c8377139e34fc4e8409384b206ac06c819f01fe09b40f2824f05fa0f3c93092f70126138c281817b083e110c57f92132d5a2f2a049c19f03ca036412c8593049e0bf41e881ab03e2024c0d2814104da0f7c0c38503083e107422191b728e223e40b68af706662da217ec1ab04da103c21f8502849f09b40be83db09c1079612c80d903e203fc0d2809102822d0c17e83cf065205f4051824f03c90ca6136832884b309b406c819f01fe096417e83250653112c148432584da4e2ca4242fd88be05f40b1425984da06640028258851b03048e18b40833f069413681bb033e2d040cf940304da06ec1c48e82833f067c1c4819f2806095e04881d386f637ba0cfc19f280609b40dd80ff0126069404881f116ca2c5cb0381d3166a36ac7d6816b09964ad40fe90c683e302440d2837d1619067e0d280910282500c525837d06f6278a07fc09301220504311826d07aa07c40be869f03f20b4c06282990a0a172c0cf940307761d5435b80ff14c6095c3af887d0f2a4864a16837d0475095e12b8a0c81ff07c40c0920701261a7c0cf8755051a0d241ea817d04da0b5c786839f265a166c35b81f905a6050406282990b960eec06a85050122188c17e8e3b0182566407f42fda806041690c823b06fa0b4207fc07f0182041407f838301b6399c366419f84da07c40be80c505a6481c0c0828d06920f5404981a501220504311835f05f2067c17e8d51064a24ec573432586f611ca17ec9cf06f628920cfc1f10302481c04983d5051a0d240be80c506be0be40a0819f1ada116a0cfc3d5012207c40c0920701260a341a4817d018a0d7c17c82990b9609b40fc850509f60b4c34f807f034a050417e80a3033e00848ee817110421b3406a83750562256c7d380db064a0ca409986c50d820e2474b4329802606342374325a24659920cfc2f91282067c05d801317d1067e0cf86c1213a004c1998bc4833f0c940cf909c85fb0bf405d86c5242e1b041c18e44864b0c946e083331b010c9619483251c1511ce6918d2d2915116e84e841190ca41321afc59b23190d2624c843885fb43b4880836921810a360f8826d00861674143c2ab03f107c634f816303e20a1c2ce8093034a02440a0826d061e07e406c82d308f254249ae83c5030e1c5c0b582df051a3b5417e816d061b27241bd89ea85fb03640b182df051a3b5417dcaf906f62f1216fc241052a46520f8c287012609b4169830f03f255fc23c85fd03e21042143c69f052106f60b5871f0189024e049869f030a05fc23e8193012609b414881bd030a05fc23e8193052216740b182fd01260f540c181a501220504136830d06a20d0440682fb28a2198447e86170c32116c16f83c50e2e0a1c15842fb84da20841b7849f049e0afc271960d05be0bea186c18508fa0bf40bf81930126) (ReplayFast.packedGroup 6 0x12b47ed92472b7600dc17f96e90492356494a90da814f4c6c9ae80cb032902160328039006a05f40a0801100ce0004923905c80cb018c01c803502fa0504008806708c60c6c0218185030206940428fd300ca55749ab913705f23fc48348fa1203a04940d78037059247a410d87d113ce037c54b4065899a06040be8035028200440338463063600e403180851fa6101c049906b1fe241a4831858100ca16b434380af073a204442683ab065e0ea2042c06302fa0504008803500ce117c24f84e508c60c6c08f8043030a060426680e300da491cadd80a5004e0bfcb748249014e4a5417c808481a30b2c6a7408581a240347f0903900ca049404240d181a23f3c7f3821b059635a2068c5ad015e3fbc80980371ab102be03280d080c700e401a817d028200440338463063606140c084cd00c641447eb8ff52112425c923812500ca16b417f80ae810b49e40d780370fd1018e01c817d00220614000924720a100e60a08011006a019c0be8185030200e4031908880cf010c03783fd0149018e021826d099a018c05287e300de0c6c89b90031fb6435492690da80c70ff42569003114e3f6a01cc035008600440be8185030213341e380670b76118c18d80391fea403410a8063080e0e7404990071022403c42685810d0e0ea2031cff5078e118c048800126ae44dc16782f90eaa0e9a01cc03502fa0f1c231831b0b76019c0c084cd00720f3418181e3101e204c91687dd02ae07b409282c480730614850403582fa06148628103006a018c06e8133007202141a590170606252484b4085807206140be810300c603740998035020e0c0c0429002820f00e40c2817d0206018c06e8133006a0214844403981ba018c01a90c502fa06140c084cd0802047c36680a70072400c1819088807306c403385bb073a202c2308fd71fea00e4092878281bb040c838408583ee0bf2031c10320e205f480b81b1006a43140c0801102fa06140d28141099a018c08380011fd6049404281570f761f6c0e48a3d22aa2bf406e8fa924fa3eda0e4c6a30213183484781911715041e03181b1006a43140be818503021334200840b023e1b3405380851fae3f6c7f085bb073a492493e40858072207a01ac103218a05f40c28181034a05042668093010a083401a90e920c63f74803956102121624031963b004a079201ac20d013a02140498103218a05f40c08141099a073c0eb80351fca404488380630b1210ac0f24035830205f48628093041a07540a08181218a040c0498085041a02740e781d7020e00d4342910a820f018c2da81b1084a009421581072ce63f8c7dc80a70072049413987830fae07ba01ac4cd028206940c090c50206024c042820d013a073c0eb80630b6a025c008818503ce00d40d58e890586093c0e44035806a38da0f3c5b504e607bc412824c806b018c01a81071f1a3ee42c481e4806b00d42bf85910b123ee481d80ef051e4dc201ac06303ca3cfc7c6803501de0e84138848883cb00e409287b50741075e7e9906b20da00e42c4868508560e844018855104634cc1a9825100aa115404f8f58839f08340428093020643140c081d71fa641ac0e7906c83af02140be818503ae426c181901083af06140be820d012643140c081d506063f5c0e7909883ab3f2c80781cf80721624342842b052e0e82099d6b906060c1480a4109a0c643ac7ee90072ac23ecc03185b5024a09cc3ec8156810b05f409981e5010a024c86290f1221610ac71b8687220902160498103218a05f40c28181034a02440a0826d0d020214a0182d303f213ec0999467039204240e7817182de0df40eb4109812602440a09673004a38f41be8dd2810b04241ea809303020d240be80910282021414c82dd00de4abcb3986cd004a05c4996825e82670f6c14c408582120f543408093020643140c0834902fa06140d2809102821a64a33829905ba072403792af2ce61b3401281331f0605c49968259010a198c69390ec82130f543408093020643140c08349002206140d28091028209b434c81f905ba13eca3381c9039e0ac414e885304ce098c08441cf801a256c147805483933e847d48f8d1f663ee47db8039085616bc10a858282133efc08486632612409407089eb06ee27a2084d21705f242840849021066a0cdc2158d22821304242088ba2820705f400892470002040c20080c502fa0044923871f0626040c0008401030205c4366933b0b9e02440a0826d2572026c0e2c4fb03f104ce7b1908d010a3ea2081c17d0022491c0c0817100021b34048814109ca117cadd85cd06261c7c280827b0135034609280afa47a0e7204dc95b2496035415c82250a9610a2042c45d01f2024c22a934080ab034406a80af085100ee1d3833307ed008e0068015014900460be81810146004421280550266008c272820b010a011411c8743191e444c862858d207e219401d81c50fa2201462c8fea810b03cc022d0c506be437a011c0950136028c0998045010a009c008845d03020d2402a81ab000205f40c281a50122050403f89c307b64e2c8d98753072e15ac2af81c90046524c224867905ee0ad465380db02061eac8a681cf166e52ac56341cf87123a020e4c3db27161d4c8d995f108da270c1cb91ab11720be46d58d2d079635fa099c0a3012a026c0be8133271646cc1b081e68267))) (q (ReplayFast.packedGroup 6 0x1d54148813d0e2a134cb8b936103ee1a6c77691b31daa3f449e1858f05de140c30f9335031a00e402682af1ef5013675d96231da100ee01d80478d42024a01dc35b04da0b5c0a0803b0e8e17942f8941304bd00ee010801f026a08b4061402184da024400d8021034a00440bf8193061e0b4c14c80c507a200eca0185fd082e1c641ae820726ba36ac487403b8042006c048830f034a050401d8161008e013419e80ef00a336547df404d9bc637b46f7967b1a4a0d0467c404780360f540d28021061e011c19e837b166e2d041be967b1b560d0457b40478022008401d801b061e0c8c0d2814106f62cdc077801b07aa068c282838d0fea45348978047119a4e4413c40479f6a3b3407e818e807705040488a4b028200ec8ee833d0ca900ee048801b00420c3c0a083d500760d049d3837d1ba100ee0a08091034a00ce6d58a4a804309b4169801b012200ec30081a50282024c0198021008e012e6d58bc4808f18042f9801b034613ec19e86990562536c92d4021803600ec3008011009a103c1e8803300c20084023828f0615011e00d803b0c020044026840f07a200cc03080210282024430085e70be6006c0d184fb0d320ac405e88751912096c130951c8067006c048803b0c02179c2f981410126068c0de84fb00c61a6412c402180360044026840f07a2024401d85fd061e18042f385f3034a05041ea809304da003438b80471b8e012c25581430cc6014401081a309f6018c102887503b23f1c82690191f1643e479390cb00ba00ca028c5fd0c02006c030887500b20bec0b640478282069400d8011009a1c5c20783d1012200ec2fe830f0c0217cc049816b02f61374030805100ca011c43a406580ca298c0a7807180e20cdc1958a4280e329441978a3680cb05b457c8699254a037411940518e2e0144023805902da2be434c92a507122fb202cca6313ee27a44f5832d029d014638b83d500a2035402c8663246a074202cc3d505f201c41ea828f01c20164080404d807617cc00d80910bfa0c3c3008011034a05041fd83c526ba05a40058049009a12540b5806107aa1c5c43a866307d20194038c9f313d227ac4fc926d13cd01960b6807110ca0e9a01dc0110282006c1ea809304da058c148803b030e05ac26a84dd00ca03ac05983b7009e0b7c9c98ed50ea601240ba8663246a07440c68f8282eb04a45f440eb8036058c26e84d505220f5413685a10b4a0ed4b0b812905f20b7c05d93931dc22fa2059c26d00360a1a032c01b0022058c26a826d02ea067c57f403b80360044148806501b200ea032c01f25fe585a01dc01100360a44026817b02c60f44b2a81a502820f54049826d01220c3c03281ab06760ec40cf80eb28e2113416081e10166018476a810119f600ec0b6406582f609b4271801100360a44187804d2caa0f142b082a723ba0194172827d0cfd0b9600d80930d4906360c689e4854f004400d829101220c3c9ae82a702c606940a0860f05be0cf45bf92911daa2fa490d80e106190a9e2d0801b241e0a9c354918d238a0f5439442c58e5a171439486b106310a0e16281f1871207c20b8c091034a2c3207fc0ff012205c207fc283012203fa141c1a513f905c60b881a5167a0dec07f417188d20d9c07f40098122010c0c28009063644dc3aa4009830a06040a082cf039e002416984ff01b2010c1dc93b508261b440b8955d014a4c8403682830ea61794567825e850706140b8818101b2104c36886b705a6050411881ab06da1d0c1f982e506fa05bc2be86a5050636aa172c1850462016c0a08a4b1b2a0a3c2be86a50c460b9490c8dec85cb03e405f906516e105c60a082d3046206ac1b685ff052a03bc0b883f280130b3c0d5836d21e20d0c0d581a506da0dfc0a080090712276216ac49b0d52104a167c043115a4b841e086e1030a1d52162ce3d070629f2161c26d05c90a5e15c8955056d0a360f491c8850b0ec41454273abb20baa12fc6990bfe018c12cc0bd056108b67ae826d045a0a14006800b236622a42af83bd09660f2208bd1c9022d093e2d093cf078200340058f5d115211d2126cbb102be08de2e59395045a46cc005828482bf06ac21d815e845b0d643c241c983923dda106c073211907ce8788f1906c6437a0f6c2a51341079e12e81ab26bd07967bb8f6d068e3dd20f1d105218a0da4878403f8abe00fc0cc41d78b7a06620eacf6d06d23dea0e7c011253107267ba83571ef506c625c83bd115a0efc2af948902c506a65ec8dd306560cdc1988d931c7234f418f8d310e863df20abc023034a44b20a4c08505ba024411f84ba823f06ac089c45309fe07e2087c2d30bfe045427f842f0173044ca3440858172021477f83471e09041e5f687051769040e035947b0149038e2df9114814f024421b40698b7e1a8c05390ef014e05042df86a30bd21a7c2e185bd20de43748868363068e3c5c861818507ba01a4989817d05a6566c7de96d9063e04cc139828f1955037e147829c814f050408785bf0d4603640d480a7086d037619b832b1b5102be0be90a6814f437c87884cf06c6405c0be8f18810b02e41b1836b2159017e02f87b880cb24f4241814a80c706d42be814880732a641bd8bae806f2c048014011828206040be8011006a019c23184e508be047c24f803900c6019404284070d9a024c053903320ba) (q (ReplayFast.packedGroup 6 0xec59b8171167e4e4443e879506f25244569405d80ba07c40488dee80cb52543e088290f7a145c24b86bf09ea109c90c4061812237aa02ec1a500ba0dec9fa405d80c2004c01d82bb003606ec0d2837b06fa2b2c02e8aaf066e225c4dd87f50a2214548a68b3703122cd2030c37b034a004c01d801b00c20df45578b6916d60cdc1c687f5229a44bca489391166a25dc59b4061834a017614a8fac80af007c048804d828210da01dc141006e0df401b837b034a278c19e8379139900de0488a4a8067004c00d81da8027004c351801f0026089c01992991eba04d2019c141003e029c0228037018600cc00f8013044e010c8de83c10b4209dc0594037802608f40a84033803e00cc01b8753272a030a01bc033026a0d341ae835506b600cc00f80130282016c3168227237a00dc3a5804d0782157c631833d040600ea026c74b237a0d74005925f00770d341ae835b00733b6c5e28377176900de7ae91bd02820fd493b85a1108a0f040d280290e2e51ec20a82a924e600dc1b28ffc806f06bc1548f051fb63dd4801821d00ad00ce0c28013044e1d540198043276100ce00f9299008900861688a4a8027007c00980210012061401980ab24721d4a019c01300420504004810f0be2024434c80330ae2234414190f080671a7c2f885e504be13fc0264021803e0084b7c81f28043004c0d2801f0282024421b803902c60a4403d91b5272a0e549628f5d26ea2684005874b0ea61a9432793bd03824fe41ae803304222d6c01d81071f91004e048801f0072004c0c2817f006e01ecb7c8291236a0e541eb92c51eba002c35282f10c9e4ef402e80b1172650fc010405d98364c6a01bc013030a07ca009c091002600dc02e801f00f646d41eb96f925324dd4005855f054209040c383c3028e488a02ec01f028210dc030805d00c7058c0be82a908a20d5c86f405d806e01840b1804300ba0cec00f82770786004c0308163046a017401b801300c2058c04a80390676007c39680ed026e10fc0218027034a05040318147073e02d414a80ee80c70174030816300720cec00f82f104de03640c0841280bb00dc0308163008601740098141237a22b41e085a10542535c106809f25a5018601b8013003e050421b80390b2e1a7c14a807d034a097494881f9047a566c16d828300c2018a02ec0130072017411f81c880bb3ddc7ba83631d7900de009801f05ce02ac11f8084804b07547bb4013803e004c173801321e2007c0a08437007202ac042811f02fa00dc0f2818d00ba009418f83d9083210b40998bb280bb170c1479718806f004c042818108d602ac01b85c30c161654146964f098e01741f14037802602140be8039023e11ac878801f028210dc012831f07b201c41a38383006e35d419b8d9a804b00e400980ab023e02140c0817d08d616fc3058593004a06a2009d0f1028201a403991bd017201940b18043115a0f04052903f0b4201b4a6b801303720b2c51583831a7902e601c80650282058c0e480432aba0fcc07c89f080e701a4878803900e602e40a080432aba0fcc19d8141039203e417b40b980d20192039c06900ca058a034c141003e01ec931806700e63b549ab9321028e01a2039c14100ce4e549318be9025249dc034d375030d0196034925680c7018c7d9405d81760cdc69640598356115a01cc05d007a050401c80d51fa20a84052403980ca00e40a0805d0156079c0d280b92c760fcc01e927500b201ccb6c80df00ba00e402c803d00ca02ac0f39275017205040d2963b00e65b64147805d030a019401c8141003e02ac0f3927505c6016401e80b9034a58ec039806d067605f41f9816f0dfe02f2062c37d1b2902f635282c5222901ce05583b9067605040528185030205f404883f30282007c17181a500e602f414a829c817b06140be83f30156050400f820d017a4a14154873b027502f614a816f0dfe1a942e2911480e70fcc0a0841309360a540b7829d242e04a4396872900e61734698943906fa365496940b98282007c01c80650156079c93a82e300ba00f402c913707864d7c9ab85630abe0cec39480b382fa06040c2822124e60be409480d1214d019602e803d0072050403296bf0292017401e81411fa208fc052406580ba01941ee818101b210e2032c06500720504227814880cb00e402c805d047e01a492b82dc80c705040b796fd0539018616a857a80bb00e40f940598072017402c81f301720024030405d82823f4402e82cf007a0294030c5ff01550176042843502c5016601c8115001207ca01cc01f0072016432792c52df21a9202cc141209500e60a08fd12369008676d82e91789007e13682d300b2008400f849900b2008401c800104da0174209817b09c208dc920405d84da126412e92770b420f8400693d1049e0a8c2198218803f22b425c80c30042007c772805980420164008813480b31a8c010801102b5011e4798a3713d60c9c512403b81f203ec75e4039804200e4008809100764d4413696970be20504023804c807705fc3a983df018500e6008803b030e00840008039010217fc93b813d054250c416f403980b2011c01c40598076061c136805b003e008412e8fcd2482100c93b88e1026900e601d8091034a061c13682d7003e00840008141092600e40c8804d8bca1a8c0e2825e8073007c0a0826d0ea6) (ReplayFast.packedGroup 6 0x1f540358f9308ee4894a498755098e031a011c0910026082c15b401b803604f45eb8296803708a414b40038026082c0118033030a006c2e180030c1a064430440038066008c00d808d034a0504105806d2626170c0c080910026089404e800308ee431c6a48e8904a5000e001912c803700cc01180610416006c10582250282055c1058013044a054c048804782820a5a00dc01300ce015c2df801b08120024306401b834a02440098477056e0504008843703020614054826b04d210bc20f912d02fa457c20a808f08a2429c00d82f301f2011a054c1a50122004c23b82b70302050474484552c76032c0a4817d22be04bc36640578122004c23b8057036a431c2cb82dc80cf050433b883f05b9015e2b08569083a2714321852f107e10a2019c02300ae018401980a91c66082c033819c815302440a081ab034610dc04285970026082c30395ed0b7e3c6443a817f24e6083c20c40678122004c15b847704fa271202bc06103e600ce01181410122019c02b84370026082c11280330c19015e011822500ce133402b40678026082c11285970c12170c0ce402380c2008c0338163088e04f2033c17d012205040088437030a008c01e80610416409403687d5044a103481f83b1089e019c85385cd2b76244c0da886d268d019e03680910282004c008843700c2082c10d82a908ee21b42e6898e8047018403381850046033c6eb81b88047008c0308225081a0ec403380910282004c0088437030a082c23b80c5207e1734054821b015d02a60488141002210dc0be82a8804701840338181030a004c008814101221094105802314ee042c056806d0faa003c0148043060e04847f09039059206bc15b8477034a21b413d8251138a0fac05480c90f4a1e9c1c987d1038e20242bf8fff036a07f465740ad8282004c0118a7702160342011c141041601840338023034a44b405680cc81a30184067c067030a0e3c0dc40cd830a050405581c907e640fc02180f925b6413a056c067030a4094105814100ce01b498e804480df004c6f4406782c608940614061819a01bc2e7820b01a2019c03080ad0026033c76d40cd8122018406883b1015a004c11280c50199034603080ad04ea13fc1f240cf8b820fec13a828b083a38cc97b40ad802602b404880cd841611da05cc1412db102b60308225019e02b42e090c705b902b606780cd00c2089410580b90026024400881a5232e02b474282968173033c05c8060819f06ac03080cf0196082c03383fb0882034403780dba32e3b6a068c26d07a2220a062c1ab036a431c46e406f841601840378225035617041fd8599036a107488f9477085d01be030820b018a01bc1fe8041002246742af80bd03b9031603082250356082c14883b107664c8498d931927c60dbc12d8fdf2552566c6d181b507a625aa05ec26504c60a2a05dc1b5138a0772030c141041602ec8298060817702ec05e801100c3018405d8134817b46ac94c8eda81770184b7c85c10176004c0cc8013006502ee030820b28e60b72041c01300f9018610580612df209b405d40618282082c03085c7017a031406885a526ae4c6404140c5a58a09b410484470876004c957807900164b14105806723563b540af82a525160e441e1947d22ce0dbc19080e880c3082c03391ab1db6031421d820b05b21694027932103ba27140da85cb054a1ddc0fa843b096621a40888e8106fa0182062c20b0356031406885a526320366acd81f881a3082c03391ab1db503161058067235651fc76d40bd8b3a23f205dc2d324c9019e0a08066810b103c04240b9844a0a42059c59b07dd02c60a0801301fd029654b8a9925461fd48a694912c622a7c1d78b36812b0dec20d8a9e811f061418f403f881616fc01f8608810300140eb839680fb17040cc407b848a092415940778ac6597203acbb32c0e2ef2038c01306aa0d44306406986f60392032c225080e4bfc0c3405d8026123202dc01328d5015e09a96f908b100ce008803308b246ac01dc201033900ce10580110066082c09a8749021200e69a88458806704d40c28c82803f2f8cb3d8bea80373e0474e8f748027004c02b85fd0036007c01984171c9236ea019c03300ae00ec1aa93210026006c0c28d03069a17f4048880d007100ee02b80130036585c2d085fd00ca4cc41f88d0300fe1adc8d6805b00d2024401d81a500ba01cc03895d507ce03041be8b3480e703d4062816e80e3024403b406980ba004c02b85fd012200ec07a801b051e15f435286230209016e02b80130036585c2d085fd00ca4cc415581f909fe0fc4681817d00fe46b401980d900b60694048803b01ea0ebc45595fd0d9a01a4047828f0afa1a94a84895b01b6024401d805d29f601c41bd943480e306940488acb06fa2ada034c0750561019602b8013003617f4b0b85a10ea646b400f919707fa172c1ef950b233a061c1f88017097e1cccaee814a8067004c02b85fd003e028c019808106ba0a843a983df232e061ca18833e80bb0174048805700b637b202ec37b034a015c02d8b4080af0694009801b00ba0b8402b8b4106f6015c009805d00360b8419e8091070a331a02bc05d00d201c403080570a62004c11e8345067a069401d809100e60304032814d197d01ce19e833b01220e1465d407186f601a6009805d047a0d1419e833b034a)))) (q (q (ReplayFast.packedGroup 6 0xe2c9ef8733028a051c0258e9b03d621d418981fb028208ac025809b0add003e0098141030e0e2cb97804b057205dc6d59141003e06fcb89400d80b6066c010800d02d636aa006c14100420e2c0bf805b0bee102c1ff860303ee0024850800d094a3d44025800f0e2e09ec74d819d03d5003e78c917300260504010838b0572094400790c52e2606dc81f400f8026050401b802107160ae4025824319124c641308265005251ec4a58311001e43142c483a4801f201c3d1801d042641c2006c0450282004c1c5805b0bd617dc3018039001a003c38b947b007e4f7c2bc91a9286e0a5a01fc0450282004c3a7885700960ae4211914102ee501a01cc013028200dc01c838b00b617ac2058603007e0574013804100960ae403d914102ee007c43a8311045609a41338f191296247c1988d510c5634f2020d32b19124504025403f80b6066c6d5403980b6066c0b38daa8013008402e837b00260df41bb80088043024403780911bd605040288b0d004210dca0182328043011403081bb03d21334010805b000600fc01c8040804301140dd83ad023200847c14061808a05040dd83152926014cadf817700c2190402d85eb0526022c21b82ad00e20e8c04491970802172c8ba8465178902260a08437027a05f40c280a3013a00bc5e281df0111022e2f581590e2a0f3c4a84071a92626046f18057057a1adc18a8497006e03040c581391a490106020817d08b101465868ded071201443d48dea80a300dcb0380570116004c0d5822500ee4dd40bf817d0186116421d8def01020bd402280370b2e51ecb5f80070a0600cc24d874f0b7e1ccc0b98050800f0504003403780e200da046c079006101c60d280708077050401d407980ee0f7c03c92af072d00c601880c2811701141844087808a0f9203ec14128cd01de02283e5000500e602281ab24761b741d68281037618fc01c802b087a3fdc2df873080e3050444e4037828200da024c0450282012422680d280db07a408b406b85ea0682033c22512ed001610a800480c7004c06b406183d25a3202fc013167901760098e7880af02446e9405383d24e6a027c6ab032d012e00982b6804305040104045812201141188b0d06fa08f41188b43008b08f41c481d28087004c23b403f8056055201dc013056900e60158754806b0244025403182fa000a00fc01f174500ae0bf8002803704d400cc0390005002e112801a80132c0c17a8b64800b16bc18181ad2465000e0058003000a073c022400580160f6c00180090282002c01a80a7005e004c0028743222600fc11c820b0056405c8628559003100be88a804f21bd00ae0c0800a8013000c0f1800b07b60504001801321e2021c0d581490225000e0a0800b202e000c00980090022029c94c90f121be133c1ab9115000a4412001c00b0086004c0c081850056082c98e806d005e40941ee8cdb000500be10582d9237a16949908003057e1b64b53402b801607dc00881f5030a060480b805d0876111c94c802b05b22f5c25290df1fd642847c1907100660494018883122261f5c16687b08057002c008805d087607dc0fa81850302405c015831b094a006401991128057441481f8feb214200cc16491130eaa0be40784019a07e00647f5400b801607cc0ad8053048e3c62005d017001604d478c910506ca437c015911500b610ec22284472356442c7c19071042e06cc3eb87db23761e840e1808b207e3efc0f682d880573c641b2824d21bd002e00583c708b24b0c80b8013028200bc053804f222a00142df839b0e86323c39a91130672082c78c8f8300561ecc181822e805f004c07984e508c61d1c0d3400b805e002c3c690de805f437cb7c9017002601f402b8735267e3efc2e084cd04da00bc2ca87490e861824850911509c6490410584a1235641c402f85b9058e48bc0a58fea805f1334009807d222600ec88a908f191e082c1178f19218a00bc009807d0e6a0c0c3d98201207d00ee889801300fa1cd435391ab20e200ec12a4057a5c25afc21d82a52df1014e2d596f900160c3cb5f404f899e405a020c9651d960d3c21d8033a3d6168428184b31229008e30a80b28037006c001820b00ee058c0d581a301b5006e001856304160a6c1d993e32632566c1f2400380c2000c00d82250046103404280bd25c5008e00d82250356000c105802328fe0362011c003041616ca00dc00302820184105801b20361164990931b034a47dc077813f01864d5c99081a5028e050480d80130c1a01c44af8273030d006e001801300c2082c00d8023010a02ac30692e3116a3d444dc40238036000c030935704164c8498d81ab034a0504048801303f20c3c11e93b5086e183402083f308e2018c396914100e6396a00dc00300c2082c00d85a5009e4c849ab931b0876051c1b781f50066010405d8023030a014c25993c08047008c06140538282004c0088bd7136e18342e84041834a050404880130416054c33d80c3228200440c28bd7020610dc8b490a70832085415440338122004c15b88bd04fd008e00981530c1a0b0c4e288d110d1006e00180610416008c00d8459034a09c40a0809100260104008818517ae040c3ea843700a601140b2803f0b52038c8538419060a07bc3ed90df202e20442db401b80c2008c00181410122004c105801b02a604f402081850302) (q (ReplayFast.packedGroup 5 0x4a4c30d80bf1a5d001e02d8005080e10140108009001a003c00987550ea601942d0801503d6005c17a8899000e44942108049003e0e1c06786831f8a022c7c440178716005c04c837d01a23e147c386831f11005e144929100e63f147e186831f81005610591a912f5004e1ae834d06aa4c84882910f04fe0e1c3418035043a4122007c021000a016c202801c801b016c202801d00b60fe41c5804d001a05fc1ae834d005e010c3a2827f057a032c06a8732801b016c203840507f21d543a991ad00ca003418b827f190900361c5800d0076012c132833e801b25ec3aa81eb05120cfc697808f0dd6488a002c05b00420e2c004800d001e00a401c8005027a01fc0c280a3013a012c8828017221e004c00a827b04ca40940f540178716012c3aa802304fa014c00b80cd006e45049129024802f1d5417a81730b4640941bb8074802700348828009221e005408d80210716002402d800d001e00a401c8005027a443c882801504d20994051804b048606140098501016a1b3409683011f2a0112009c02100120e2c006802900b6003c01c8005027a06040be910f220a005413280a3009609fc0c28755235a027404b8013004e256c00b915f063201168128aa107022ed200bc5cd125e441400ac6832215004e09792d1190a457a002c02100120e2c006802900b6003c01c81f7233e10041ef82ed0b96465c00a8017018a0014025801303061d1426393df008a011a009c0150eaa061c0278013008b1f4c028401384fe457cafb92bc800b007c80b81f706ba531c19f91ad030e02ec0e58265009e06d4028861b070e033c3418581000a41ea005c013001500ce0228032806f025401b40a5814a00da03ac075006d01ce0398036808f004c02340558282015206ac01326fd02060098080813f027c01b40d3821a00da068c1410475033e4a58036819b004c8b440cb802637e2064c0452665031e0a08716818b05047e840c1808a265a05fc045096502f602287308177247c01b40b3ac0e00da057cadb006d02b6a4880368157530c01b40a9808a47aa053c04509c5026e05f80368133050406a408f8026197a045c0f7006d02260098b6280f7004c5b2407180262c0a030c013162101760098d4c80a30114281404180262b1201fc04503f100e60a0801305720ad41ae80a3298e04f48cf83df053e0262014c021001a00764da801c803f00dc78f8fc101ee3e1200ed4031b55003e3a9834d073236aa006c14100b600841c583ff001a003c272802f086d003e022800d00b617ac20583ff0336180c0fb80210e861d1c0078503003a5ba46d5401d8d5e1d1c0c381270c06066c2f58743001e) (ReplayFast.packedGroup 4 0x24c0ca80591fbe2bfc20e88f9014d000e0488003010e0dec0028057188e01bc07387c30f260054069866504fd000e004805b001a111c001400d800a3e0c1bd800c8013005c00280190036115405c8055007a002200dc099013e003c0f280830049006601f81ab04ba06c200bc005002e00fc02d84450007000c0be801a802f06ac0f4808e800b00141bd8057012201bc0598ded06e60dc400ac0910465004e1b7811d06824f048a0806b01910016009800f0009004e1c48256801f1cd4000400d8136311a000c1a50001002604285ab05210006010837b0001001e040808c800b01dc043817d010201e40614001967e000401f81ab016243c2000c021000a089403b817d000e0064112838b00ee001c015819102f607dc223844508760004004874f0b7e02f44e29347049600ea004c43b088a08940158191017e0f0c16c80c70012170c2f680468013064403680a9018206d41cf9346800300ac0c8807700fa00243a78033280600046d5400980a204ac2de874309ae0c7405e92f30c3a47fc0138167019a05cc1bc837b2aa5001e0158031251a1d4a002c0210716016c00283f9080a101c0038009009609f4006875302fe1394017804c801b00343aa834d06aa00b41bd80a4801b1d144bd81ea8013101c20283f906ba531c8ba806507da))) (q (ReplayFast.packedGroup 3 0x5469f816b0e4a018c0e68122800b0894142828b07660012004c0910002000c59b804d28ca2ba40018009001a004c0558abc8027000c0038019044a0b845a0400d80060064003822505c22d040008003166e00641bb93c70262004c57e4009812200040018019000e0894170876f001a02240268067166e519435f837700124f1a003c00f000e006200dc00100062ccc8b780ad159245340ff87f5051205e200cc0690122000c58640178006017a00ac0010122000c00a8223162900561bb80030002088c583400d8122000c03d8061061e0b8459b808906ee59ec0388d3f00b900260988071015e01740098040800b) (q (ReplayFast.packedGroup 2 0x2c59b8007000a0064050821f15cd002e0018007000a479459480098006000400b8007003245bc056914d0fea0ab41c683331565001e0018007000a005c0598b28800f000c002801b011100160018019000e0894170800500ce2d02002c0910006003c00c8007044a0b8459b80090022024c0058005016e) (ReplayFast.packedGroup 0 0x6940018091161a00640038001043e0022000c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36948 : (runProg 6 (evenMask 217) (s36948,get4 s36948 0) p36948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h39 h44 h64 h76 h80 h88 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s36948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z7362,(R u1 Z3 1)⟩,⟨Z983,Z4801,Z983,Z983⟩,⟨Z1851,Z5415,Z1851,Z1851⟩,⟨Z2673,Z5744,Z2673,Z2673⟩⟩,⟨⟨Z147,Z3881,Z7689,Z147⟩,⟨Z1186,Z4886,Z1186,Z1186⟩,⟨Z2073,Z5494,Z2073,Z2073⟩,⟨Z2840,(R (R Z5836 u39 39) u103 103),Z2840,Z2840⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4350,(R (R Z7820 u44 44) u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨(R u31 Z1365 31),Z5253,(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u109 Z2322 109),Z5578,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3006,Z6845,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4614,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u31 (R u29 Z1565 29) 31),Z5324,(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨(R u49 Z2523 49),Z5661,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,(R (R Z7020 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,Z7496,(R u65 Z30 65)⟩,⟨(R Z1011 u24 24),Z4825,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u109 Z1917 109),Z5436,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2731 u125 125),(R (R Z5767 u39 39) u103 103),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z186,Z4030,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z186⟩,⟨(R u88 Z1240 88),(R (R Z5200 u39 39) u103 103),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z2122 109),Z5519,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2882 88),Z5863,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u88 Z398 88),Z4408,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1412 u95 95),Z5273,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2361 109),Z5598,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3042,Z6874,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4644 u39 39) u103 103),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5343,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z5680 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3357,(R (R Z7100 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,Z7552,(R u65 Z64 65)⟩,⟨Z1039,Z4845,Z1039,Z1039⟩,⟨Z1957,Z5453,Z1957,Z1957⟩,⟨Z2769,Z5798,Z2769,Z2769⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4222 u39 39) u103 103),(R (R Z7751 u44 44) u108 108),(R u14 Z262 14)⟩,⟨(R u93 Z1292 93),Z5216,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),Z5537,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2959,(R (R Z6730 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z495,(R (R Z4482 u39 39) u103 103),Z495,Z495⟩,⟨(R u76 Z1442 76),(R (R Z5290 u39 39) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5620,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6911,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z901,Z4714,Z901,Z901⟩,⟨Z1761,Z5363,Z1761,Z1761⟩,⟨(R u113 Z2604 113),Z5705,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3454,(R (R Z7162 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,(R (R Z7604 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u88 Z1132 88),Z4867,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2042,Z5474,Z2042,Z2042⟩,⟨Z2785,(R (R Z5820 u39 39) u103 103),Z2785,Z2785⟩⟩,⟨⟨Z308,Z4266,(R (R Z7790 u64 64) u128 128),Z308⟩,⟨Z1342,Z5233,Z1342,Z1342⟩,⟨(R Z2237 u108 108),(R (R Z5559 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2986,Z6803,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z543 76),Z4528,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1485 93),Z5307,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),Z5644,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3201,Z6984,Z3201,Z3201⟩⟩,⟨⟨Z934,Z4782,Z934,Z934⟩,⟨Z1818,Z5389,Z1818,Z1818⟩,⟨Z2651,Z5724,Z2651,Z2651⟩,⟨Z3528,(R (R Z7272 u44 44) u108 108),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7371,(R u1 Z18 1)⟩,⟨Z988,Z4806,Z988,Z988⟩,⟨Z1860,Z5421,Z1860,Z1860⟩,⟨Z2677,Z5749,Z2677,Z2677⟩⟩,⟨⟨Z160,Z3992,(R (R Z7698 u44 44) u108 108),Z160⟩,⟨(R u88 Z1228 88),Z4896,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2077 u103 103),Z5500,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2863 u24 24),Z5845,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u80 Z381 80),Z4362,(R (R Z7825 u44 44) u108 108),(R u80 Z381 80)⟩,⟨Z1388,Z5257,Z1388,Z1388⟩,⟨(R u45 Z2331 45),Z5582,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3026,(R (R Z6855 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z4627 u39 39) u103 103),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u31 (R u29 Z1569 29) 31),Z5329,(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u49 Z2528 49),Z5666,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3325,(R (R Z7033 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7516,Z35⟩,⟨Z1019,Z4829,Z1019,Z1019⟩,⟨Z1931,Z5440,Z1931,Z1931⟩,⟨Z2745,Z5782,Z2745,Z2745⟩⟩,⟨⟨(R u1 Z195 1),Z4040,(R (R Z7729 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u88 Z1244 88),Z5204,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2156,Z5523,Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z5867,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1417,(R (R Z5277 u39 39) u103 103),Z1417,Z1417⟩,⟨(R u45 Z2383 45),Z5603,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3046,Z6884,Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4650,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1735,Z5348,Z1735,Z1735⟩,⟨Z2575,(R (R Z5684 u39 39) u103 103),Z2575,Z2575⟩,⟨Z3385,(R (R Z7121 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R (R Z7560 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z4850,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,Z5457,Z1966,Z1966⟩,⟨Z2773,Z5803,Z2773,Z2773⟩⟩,⟨⟨Z270,Z4228,(R (R Z7762 u64 64) u128 128),Z270⟩,⟨Z1321,Z5220,Z1321,Z1321⟩,⟨Z2187,Z5541,Z2187,Z2187⟩,⟨Z2969,Z6742,Z2969,Z2969⟩⟩,⟨⟨Z505,Z4488,Z505,Z505⟩,⟨(R u76 Z1447 76),Z5294,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5626 u39 39) u103 103),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3093,Z6946,Z3093,Z3093⟩⟩,⟨⟨Z920,Z4768,Z920,Z920⟩,⟨(R Z1788 u39 39),Z5368,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3460,(R (R Z7172 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3857,(R (R Z7612 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u88 Z1136 88),Z4872,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2046,Z5479,Z2046,Z2046⟩,⟨Z2815,(R (R Z5824 u39 39) u103 103),Z2815,Z2815⟩⟩,⟨⟨Z347,Z4288,(R (R Z7798 u44 44) u108 108),Z347⟩,⟨Z1348,(R (R Z5239 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2241,(R (R Z5563 u39 39) u103 103),Z2241,Z2241⟩,⟨Z2990,(R (R Z6811 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4560 u39 39) u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1527 93),Z5311,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z5648,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3207 u125 125) u128 128),Z6989,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z957,Z4787,Z957,Z957⟩,⟨Z1824,(R (R Z5394 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2661,(R (R Z5728 u39 39) u103 103),Z2661,Z2661⟩,⟨Z3534,(R (R Z7276 u44 44) u108 108),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R (R Z7379 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z993,Z4813,Z993,Z993⟩,⟨Z1867,Z5428,Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R (R Z5753 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z166 u12 12),Z4003,Z7707,(R Z166 u12 12)⟩,⟨(R u88 Z1232 88),Z4903,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2081 u103 103),Z5505,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2867,Z5849,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z388 80),Z4375,(R (R Z7830 u44 44) u108 108),(R u80 Z388 80)⟩,⟨Z1400,Z5264,Z1400,Z1400⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5588,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3031,(R (R Z6862 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R Z4632 u39 39) u103 103),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5334,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2532 49),Z5671,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3333,Z7082,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R Z7530 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1025,Z4835,Z1025,Z1025⟩,⟨Z1943,Z5444,Z1943,Z1943⟩,⟨Z2754,(R (R Z5789 u39 39) u103 103),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),Z4196,(R (R Z7740 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u88 Z1248 88),Z5208,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2161,Z5527,Z2161,Z2161⟩,⟨(R u113 Z2934 113),Z5872,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4442,Z459,Z459⟩,⟨Z1424,Z5282,Z1424,Z1424⟩,⟨(R u45 Z2395 45),Z5607,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3050,(R (R Z6894 u44 44) u108 108),Z3050,Z3050⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4660,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z5353,Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z5691,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3413,(R (R Z7138 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z87,Z3810,(R (R Z7581 u44 44) u108 108),Z87⟩,⟨Z1095,Z4856,Z1095,Z1095⟩,⟨Z1971,Z5462,Z1971,Z1971⟩,⟨Z2777,Z5810,Z2777,Z2777⟩⟩,⟨⟨(R Z294 u78 78),Z4242,Z7773,(R Z294 u78 78)⟩,⟨(R (R Z1328 u25 25) u30 30),Z5225,(R (R Z1328 u25 25) u30 30),(R (R Z1328 u25 25) u30 30)⟩,⟨(R Z2212 u44 44),Z5550,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2975,(R (R Z6772 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R Z533 u12 12),Z4506,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1453 76),Z5298,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z5630 u39 39) u103 103),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3102 u108 108),Z6954,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z926,Z4772,Z926,Z926⟩,⟨Z1800,(R (R Z5374 u39 39) u103 103),Z1800,Z1800⟩,⟨Z2626,Z5715,Z2626,Z2626⟩,⟨Z3495,Z7210,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),(R u65 Z125 65)⟩,⟨Z1148,(R (R Z4876 u39 39) u103 103),Z1148,Z1148⟩,⟨Z2050,(R (R Z5483 u39 39) u103 103),Z2050,Z2050⟩,⟨Z2822,(R (R Z5828 u39 39) u103 103),Z2822,Z2822⟩⟩,⟨⟨(R Z351 u103 103),Z4324,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),(R Z351 u103 103)⟩,⟨Z1353,Z5243,Z1353,Z1353⟩,⟨(R u45 Z2303 45),Z5569,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2994,(R (R Z6817 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z554,(R (R Z4591 u39 39) u103 103),Z554,Z554⟩,⟨(R u93 Z1533 93),Z5316,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z5652,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6998,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z967,(R (R Z4791 u39 39) u103 103),Z967,Z967⟩,⟨Z1831,Z5400,Z1831,Z1831⟩,⟨Z2665,Z5733,Z2665,Z2665⟩,⟨Z3582,(R (R Z7325 u44 44) u108 108),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R (R Z7396 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1003,(R (R Z4818 u39 39) u103 103),Z1003,Z1003⟩,⟨Z1871,Z5432,Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R (R Z5763 u39 39) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z177,(R (R Z4018 u39 39) u103 103),(R (R Z7713 u44 44) u108 108),Z177⟩,⟨(R u88 Z1236 88),Z5196,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z2110 109),(R (R Z5513 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2873 88),Z5853,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4392 u39 39) u103 103),(R (R Z7847 u64 64) u128 128),(R u80 Z394 80)⟩,⟨(R Z1407 u95 95),Z5268,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2356 109),Z5592,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3035,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4639 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5339,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z5676,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3341,Z7090,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R (R Z7546 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1031,Z4839,Z1031,Z1031⟩,⟨Z1950,Z5448,Z1950,Z1950⟩,⟨Z2762,(R (R Z5793 u39 39) u103 103),Z2762,Z2762⟩⟩,⟨⟨(R u14 Z249 14),Z4208,(R (R Z7747 u64 64) u128 128),(R u14 Z249 14)⟩,⟨(R u88 Z1253 88),Z5212,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2179,Z5531,Z2179,Z2179⟩,⟨Z2950,Z6718,Z2950,Z2950⟩⟩,⟨⟨(R u14 Z478 14),Z4458,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1437 u12 12),(R (R Z5286 u39 39) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2420 109),Z5615,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3056,Z6904,Z3056,Z3056⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4686,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z5359,Z1755,Z1755⟩,⟨(R u49 Z2590 49),Z5699,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3427,(R (R Z7153 u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R (R Z7590 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z4860 u39 39) u103 103),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1975,Z5468,Z1975,Z1975⟩,⟨Z2781,Z5816,Z2781,Z2781⟩⟩,⟨⟨(R Z299 u78 78),Z4252,(R (R Z7778 u44 44) u108 108),(R Z299 u78 78)⟩,⟨(R Z1333 u30 30),Z5229,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2232,Z5554,Z2232,Z2232⟩,⟨Z2982,Z6797,Z2982,Z2982⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4521 u39 39) u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1457,Z5302,Z1457,Z1457⟩,⟨(R u49 Z2494 49),Z5636,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6964 u44 44) u108 108),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z930,(R (R Z4776 u39 39) u103 103),Z930,Z930⟩,⟨(R Z1813 u103 103),(R (R Z5382 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2646,Z5720,Z2646,Z2646⟩,⟨Z3503,(R (R Z7250 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R (R Z7626 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R u88 Z1178 88),(R (R Z4880 u39 39) u103 103),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2068,(R (R Z5487 u39 39) u103 103),Z2068,Z2068⟩,⟨(R Z2836 u103 103),(R (R Z5832 u39 39) u103 103),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z357,(R (R Z4338 u39 39) u103 103),(R (R Z7816 u64 64) u128 128),Z357⟩,⟨Z1357,Z5247,Z1357,Z1357⟩,⟨(R u109 Z2314 109),Z5574,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2998,Z6833,Z2998,Z2998⟩⟩,⟨⟨Z564,Z4604,Z564,Z564⟩,⟨(R u31 (R u29 Z1555 29) 31),Z5320,(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨(R u113 Z2519 113),Z5656,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z7015 u64 64) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z971,Z4797,Z971,Z971⟩,⟨Z1845,Z5410,Z1845,Z1845⟩,⟨Z2669,Z5737,Z2669,Z2669⟩,⟨Z3618,Z7353,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R (R Z7363 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z984,Z4802,Z984,Z984⟩,⟨Z1854,Z5418,Z1854,Z1854⟩,⟨Z2674,Z5745,Z2674,Z2674⟩⟩,⟨⟨Z148,Z3885,(R (R Z7690 u44 44) u108 108),Z148⟩,⟨Z1190,Z4887,Z1190,Z1190⟩,⟨Z2074,Z5496,Z2074,Z2074⟩,⟨Z2841,(R (R Z5837 u39 39) u103 103),Z2841,Z2841⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4352,(R (R Z7821 u44 44) u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨Z1368,Z5254,Z1368,Z1368⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5579,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3009,(R (R Z6847 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4620,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u31 (R u29 Z1566 29) 31),Z5325,(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R u49 Z2525 49),Z5662,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3319,(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7498,(R u65 Z31 65)⟩,⟨(R Z1015 u24 24),Z4826,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1920 u103 103),Z5437,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,Z5770,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z187 76),Z4032,Z7720,(R u76 Z187 76)⟩,⟨(R u88 Z1241 88),Z5201,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2133,Z5520,Z2133,Z2133⟩,⟨(R u88 Z2885 88),Z5864,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4416,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨Z1413,Z5274,Z1413,Z1413⟩,⟨(R u109 Z2363 109),Z5599,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3043,(R (R Z6877 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4646 u39 39) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1712,(R (R Z5344 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R (R Z5681 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3359,Z7101,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,Z7554,(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4846,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,Z5454,Z1960,Z1960⟩,⟨Z2770,Z5799,Z2770,Z2770⟩⟩,⟨⟨Z263,(R (R Z4223 u39 39) u103 103),(R (R Z7752 u44 44) u108 108),Z263⟩,⟨(R u93 Z1293 93),Z5217,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),Z5538,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2961,Z6734,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4483 u39 39) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1443,(R (R Z5291 u39 39) u103 103),Z1443,Z1443⟩,⟨(R (R Z2457 u16 16) u44 44),Z5621,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3080,Z6912,Z3080,Z3080⟩⟩,⟨⟨Z906,Z4722,Z906,Z906⟩,⟨Z1762,Z5364,Z1762,Z1762⟩,⟨(R u113 Z2605 113),Z5706,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3455,(R (R Z7166 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R (R Z7605 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u88 Z1133 88),(R (R Z4868 u39 39) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2043,Z5475,Z2043,Z2043⟩,⟨Z2786,(R (R Z5821 u39 39) u103 103),Z2786,Z2786⟩⟩,⟨⟨(R Z323 u39 39),Z4270,(R (R Z7793 u64 64) u128 128),(R Z323 u39 39)⟩,⟨Z1343,Z5234,Z1343,Z1343⟩,⟨(R Z2238 u108 108),(R (R Z5560 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2987,(R (R Z6805 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z544 76),Z4532,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1486 93),Z5308,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),Z5645,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3202,(R (R Z6985 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z936,Z4783,Z936,Z936⟩,⟨Z1819,(R (R Z5390 u39 39) u103 103),Z1819,Z1819⟩,⟨Z2652,(R (R Z5725 u39 39) u103 103),Z2652,Z2652⟩,⟨Z3530,(R (R Z7273 u44 44) u108 108),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R (R Z7376 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z989,Z4810,Z989,Z989⟩,⟨Z1863,(R (R Z5423 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2678,Z5750,Z2678,Z2678⟩⟩,⟨⟨(R Z162 u12 12),Z3996,(R (R Z7704 u64 64) u128 128),(R Z162 u12 12)⟩,⟨(R u88 Z1229 88),Z4899,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2078 u103 103),Z5502,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z5846,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),Z4364,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),(R u88 Z382 88)⟩,⟨Z1389,Z5259,Z1389,Z1389⟩,⟨(R u45 Z2332 45),Z5583,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3028,(R (R Z6856 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4628 u39 39) u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1606,Z5331,Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z5667,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3327,(R (R Z7035 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,Z7519,(R u1 Z36 1)⟩,⟨(R u88 Z1020 88),(R (R Z4830 u39 39) u103 103),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1936,Z5441,Z1936,Z1936⟩,⟨Z2748,Z5784,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z4044,(R (R Z7731 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u88 Z1245 88),Z5205,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R Z2157 u44 44),(R (R Z5524 u39 39) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2927 113),Z5868,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4432,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1418,Z5278,Z1418,Z1418⟩,⟨(R u45 Z2385 45),Z5604,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3047,Z6887,Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4652,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1736,Z5349,Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R (R Z5685 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3393,Z7122,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R (R Z7563 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R (R Z4851 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,Z5459,Z1967,Z1967⟩,⟨Z2774,Z5806,Z2774,Z2774⟩⟩,⟨⟨Z283,Z4232,(R (R Z7767 u64 64) u128 128),Z283⟩,⟨Z1322,Z5221,Z1322,Z1322⟩,⟨(R Z2188 u108 108),(R (R Z5543 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2970,Z6743,Z2970,Z2970⟩⟩,⟨⟨(R Z510 u78 78),Z4494,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1448,Z5295,Z1448,Z1448⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5627 u39 39) u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6948,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z922,Z4769,Z922,Z922⟩,⟨Z1789,Z5369,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z5710,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3488,(R (R Z7181 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R (R Z7613 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u88 Z1137 88),Z4873,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2047,Z5480,Z2047,Z2047⟩,⟨Z2817,(R (R Z5825 u39 39) u103 103),Z2817,Z2817⟩⟩,⟨⟨(R Z348 u103 103),Z4292,(R (R Z7799 u44 44) u108 108),(R Z348 u103 103)⟩,⟨Z1350,Z5240,Z1350,Z1350⟩,⟨(R u45 Z2297 45),(R (R Z5564 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2991,Z6812,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z548 76),Z4564,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1528 93),Z5312,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z5649,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z959,Z4788,Z959,Z959⟩,⟨Z1825,(R (R Z5395 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2662,(R (R Z5729 u39 39) u103 103),Z2662,Z2662⟩,⟨Z3564,(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R (R Z7380 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z997,Z4814,Z997,Z997⟩,⟨(R Z1868 u108 108),Z5429,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2687 49),Z5754,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z167 u12 12),Z4004,Z7709,(R Z167 u12 12)⟩,⟨(R u88 Z1233 88),Z5193,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2082,Z5507,Z2082,Z2082⟩,⟨Z2869,Z5850,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z390 80),Z4376,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R u80 Z390 80)⟩,⟨Z1401,Z5265,Z1401,Z1401⟩,⟨(R u45 Z2337 45),Z5589,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3032,(R (R Z6863 u44 44) u108 108),Z3032,Z3032⟩⟩,⟨⟨Z724,(R (R Z4634 u39 39) u103 103),Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5335,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z5672 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3335,Z7084,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R (R Z7532 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u88 Z1026 88),Z4836,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1946,Z5445,Z1946,Z1946⟩,⟨Z2757,(R (R Z5790 u39 39) u103 103),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),Z4198,(R (R Z7741 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u88 Z1250 88),Z5209,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2170,Z5528,Z2170,Z2170⟩,⟨(R u113 Z2939 113),Z6713,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4446,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1426,Z5283,Z1426,Z1426⟩,⟨(R u109 Z2409 109),Z5608,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3051,Z6895,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4662,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z5354,Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z5692,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3417,(R (R Z7145 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3811,Z7582,Z88⟩,⟨Z1114,Z4857,Z1114,Z1114⟩,⟨Z1972,Z5463,Z1972,Z1972⟩,⟨Z2778,Z5812,Z2778,Z2778⟩⟩,⟨⟨(R Z295 u78 78),Z4244,(R (R Z7775 u64 64) u128 128),(R Z295 u78 78)⟩,⟨(R (R Z1329 u25 25) u30 30),Z5226,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨Z2229,(R (R Z5551 u39 39) u103 103),Z2229,Z2229⟩,⟨Z2976,Z6776,Z2976,Z2976⟩⟩,⟨⟨(R Z534 u12 12),Z4509,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1454,Z5299,Z1454,Z1454⟩,⟨(R u49 Z2490 49),(R (R Z5631 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6956,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z927,Z4773,Z927,Z927⟩,⟨Z1801,Z5378,Z1801,Z1801⟩,⟨Z2628,(R (R Z5717 u39 39) u103 103),Z2628,Z2628⟩,⟨Z3496,(R (R Z7220 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,Z7618,(R u65 Z126 65)⟩,⟨Z1167,(R (R Z4877 u39 39) u103 103),Z1167,Z1167⟩,⟨(R Z2051 u39 39),(R (R Z5484 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2828,(R (R Z5829 u39 39) u103 103),Z2828,Z2828⟩⟩,⟨⟨(R Z352 u103 103),Z4332,(R (R Z7807 u64 64) u128 128),(R Z352 u103 103)⟩,⟨Z1354,Z5244,Z1354,Z1354⟩,⟨(R u45 Z2306 45),Z5571,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2995,Z6830,Z2995,Z2995⟩⟩,⟨⟨Z555,(R (R Z4592 u39 39) u103 103),Z555,Z555⟩,⟨(R u93 Z1535 93),Z5317,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),Z5653,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3254,(R (R Z7000 u64 64) u128 128),Z3254,Z3254⟩⟩,⟨⟨Z968,Z4792,Z968,Z968⟩,⟨Z1834,Z5401,Z1834,Z1834⟩,⟨Z2666,Z5734,Z2666,Z2666⟩,⟨Z3613,(R (R Z7331 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3674,Z7490,(R u65 Z27 65)⟩,⟨Z1004,Z4822,Z1004,Z1004⟩,⟨(R Z1894 u39 39),Z5433,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2719 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4019 u39 39) u103 103),(R (R Z7714 u44 44) u108 108),(R u76 Z181 76)⟩,⟨(R u88 Z1237 88),Z5197,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u109 Z2115 109),Z5515,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2876 88),Z5854,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u88 Z395 88),Z4393,(R (R Z7851 u64 64) u128 128),(R u88 Z395 88)⟩,⟨(R Z1408 u95 95),(R (R Z5269 u39 39) u103 103),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2357 109),Z5593,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3037,Z6869,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4640 u39 39) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5340,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z5677,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3351,(R (R Z7094 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R (R Z7547 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u88 Z1032 88),Z4840,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1951,Z5449,Z1951,Z1951⟩,⟨Z2763,(R (R Z5794 u39 39) u103 103),Z2763,Z2763⟩⟩,⟨⟨(R u14 Z255 14),Z4212,(R (R Z7748 u44 44) u108 108),(R u14 Z255 14)⟩,⟨(R u93 Z1281 93),Z5213,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2180,Z5533,Z2180,Z2180⟩,⟨Z2952,Z6720,Z2952,Z2952⟩⟩,⟨⟨(R Z483 u12 12),Z4462,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1439 u12 12),(R (R Z5287 u39 39) u103 103),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2421 109),Z5616,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3061,Z6906,Z3061,Z3061⟩⟩,⟨⟨Z883,Z4692,Z883,Z883⟩,⟨Z1756,Z5360,Z1756,Z1756⟩,⟨(R u49 Z2591 49),Z5701,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3428,(R (R Z7155 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,Z7591,(R u1 Z92 1)⟩,⟨(R u88 Z1122 88),Z4861,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1976,Z5469,Z1976,Z1976⟩,⟨Z2782,(R (R Z5817 u39 39) u103 103),Z2782,Z2782⟩⟩,⟨⟨Z300,Z4256,(R (R Z7779 u44 44) u108 108),Z300⟩,⟨Z1335,Z5230,Z1335,Z1335⟩,⟨Z2233,Z5555,Z2233,Z2233⟩,⟨Z2983,(R (R Z6799 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4522 u39 39) u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1458 76),Z5303,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u49 Z2496 49),Z5637,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z6965,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z931,Z4777,Z931,Z931⟩,⟨(R Z1814 u103 103),Z5385,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2647,Z5721,Z2647,Z2647⟩,⟨Z3505,(R (R Z7258 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R (R Z7629 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u88 Z1180 88),(R (R Z4881 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2069,Z5489,Z2069,Z2069⟩,⟨(R Z2837 u103 103),(R (R Z5833 u39 39) u103 103),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z360,(R (R Z4339 u39 39) u103 103),(R (R Z7817 u64 64) u128 128),Z360⟩,⟨Z1358,Z5249,Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z5575,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,Z6836,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4606,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u31 (R u29 Z1556 29) 31),Z5321,(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R u113 Z2520 113),Z5658,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z7016 u44 44) u108 108),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z979,Z4798,Z979,Z979⟩,⟨Z1847,Z5411,Z1847,Z1847⟩,⟨Z2670,Z5739,Z2670,Z2670⟩,⟨Z3619,Z7354,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3639,Z7364,(R u1 Z10 1)⟩,⟨Z985,Z4803,Z985,Z985⟩,⟨Z1856,Z5419,Z1856,Z1856⟩,⟨Z2675,Z5746,Z2675,Z2675⟩⟩,⟨⟨Z151,Z3984,Z7692,Z151⟩,⟨Z1193,Z4888,Z1193,Z1193⟩,⟨Z2075,Z5498,Z2075,Z2075⟩,⟨Z2843,Z5843,Z2843,Z2843⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4354,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨Z1369,Z5255,Z1369,Z1369⟩,⟨Z2329,Z5580,Z2329,Z2329⟩,⟨Z3018,(R (R Z6849 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4623 u39 39) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u31 (R u29 Z1567 29) 31),Z5326,(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨(R u49 Z2526 49),Z5663,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3320,(R (R Z7026 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R (R Z7500 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u88 Z1016 88),Z4827,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1924,Z5438,Z1924,Z1924⟩,⟨Z2736,Z5773,Z2736,Z2736⟩⟩,⟨⟨Z190,Z4034,(R (R Z7722 u64 64) u128 128),Z190⟩,⟨(R u88 Z1242 88),Z5202,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2136,Z5521,Z2136,Z2136⟩,⟨(R Z2887 u128 128),Z5865,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4420,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z5275,Z1414,Z1414⟩,⟨(R Z2381 u78 78),(R (R Z5600 u39 39) u103 103),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3044,(R (R Z6880 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4647 u39 39) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1723,Z5345,Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R (R Z5682 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3372,(R (R Z7106 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R (R Z7556 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4847,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,Z5455,Z1962,Z1962⟩,⟨Z2771,Z5800,Z2771,Z2771⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4224 u39 39) u103 103),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),(R u14 Z264 14)⟩,⟨Z1304,Z5218,Z1304,Z1304⟩,⟨(R Z2185 u108 108),Z5539,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2962,Z6735,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4484 u39 39) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1445 76),Z5292,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5622,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3082,Z6913,Z3082,Z3082⟩⟩,⟨⟨Z907,Z4730,Z907,Z907⟩,⟨Z1763,(R (R Z5365 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z5707,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3456,(R (R Z7169 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,Z7606,(R u1 Z103 1)⟩,⟨(R u88 Z1134 88),Z4869,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2044,Z5476,Z2044,Z2044⟩,⟨Z2787,(R (R Z5822 u39 39) u103 103),Z2787,Z2787⟩⟩,⟨⟨Z340,(R (R Z4282 u39 39) u103 103),(R (R Z7795 u64 64) u128 128),Z340⟩,⟨Z1344,Z5237,Z1344,Z1344⟩,⟨(R Z2239 u108 108),(R (R Z5561 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2988,Z6807,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z545 76),Z4548,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1493 93),Z5309,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),Z5646,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6986,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z941,Z4784,Z941,Z941⟩,⟨Z1821,(R (R Z5392 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2659,(R (R Z5726 u39 39) u103 103),Z2659,Z2659⟩,⟨Z3531,(R (R Z7274 u44 44) u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R (R Z7377 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z991,Z4811,Z991,Z991⟩,⟨(R Z1865 u108 108),Z5425,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2679,Z5751,Z2679,Z2679⟩⟩,⟨⟨Z164,Z3999,(R (R Z7705 u44 44) u108 108),Z164⟩,⟨(R u88 Z1230 88),Z4901,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z2079 u103 103),Z5503,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z5847,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z385 88),Z4368,(R (R Z7828 u44 44) u108 108),(R u88 Z385 88)⟩,⟨Z1390,(R (R Z5260 u39 39) u103 103),Z1390,Z1390⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5585,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3029,Z6857,Z3029,Z3029⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R Z4630 u39 39) u103 103),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R Z5332 u39 39) u103 103),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),Z5668,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,(R (R Z7046 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R (R Z7521 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u88 Z1021 88),Z4831,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1937,Z5442,Z1937,Z1937⟩,⟨Z2749,Z5785,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),Z4048,(R (R Z7734 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u88 Z1246 88),Z5206,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R Z2158 u44 44),Z5525,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2928 113),Z5869,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4438 u39 39) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1420,Z5279,Z1420,Z1420⟩,⟨(R u45 Z2386 45),Z5605,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3048,Z6888,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4654,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1737,Z5350,Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R (R Z5686 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3395,(R (R Z7127 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R (R Z7565 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),Z4852,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1968,Z5460,Z1968,Z1968⟩,⟨Z2775,Z5807,Z2775,Z2775⟩⟩,⟨⟨Z289,Z4236,(R (R Z7768 u64 64) u128 128),Z289⟩,⟨Z1323,Z5222,Z1323,Z1323⟩,⟨Z2189,Z5545,Z2189,Z2189⟩,⟨Z2972,(R (R Z6747 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨Z512,Z4496,Z512,Z512⟩,⟨(R u76 Z1449 76),Z5296,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u80 Z2470 80),(R (R Z5628 u39 39) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3100 u128 128),Z6949,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z923,Z4770,Z923,Z923⟩,⟨(R Z1791 u39 39),Z5371,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),Z5712,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3489,Z7204,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R (R Z7614 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1140,Z4874,Z1140,Z1140⟩,⟨Z2048,(R (R Z5481 u39 39) u103 103),Z2048,Z2048⟩,⟨Z2818,(R (R Z5826 u39 39) u103 103),Z2818,Z2818⟩⟩,⟨⟨(R Z349 u103 103),Z4316,(R (R Z7800 u44 44) u108 108),(R Z349 u103 103)⟩,⟨Z1351,Z5241,Z1351,Z1351⟩,⟨(R u45 Z2299 45),(R (R Z5565 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,Z6813,Z2992,Z2992⟩⟩,⟨⟨Z550,Z4568,Z550,Z550⟩,⟨(R u93 Z1530 93),Z5314,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),Z5650,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3209 u125 125),(R (R Z6994 u44 44) u108 108),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z960,Z4789,Z960,Z960⟩,⟨Z1828,(R (R Z5396 u39 39) u103 103),Z1828,Z1828⟩,⟨Z2663,(R (R Z5730 u39 39) u103 103),Z2663,Z2663⟩,⟨Z3566,(R (R Z7291 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R (R Z7381 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z998,Z4815,Z998,Z998⟩,⟨(R Z1869 u108 108),Z5430,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),Z5757,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4008,(R (R Z7711 u64 64) u128 128),(R u76 Z175 76)⟩,⟨(R u88 Z1234 88),Z5194,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2083,Z5508,Z2083,Z2083⟩,⟨(R u88 Z2870 88),Z5851,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4390 u39 39) u103 103),(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),(R u88 Z391 88)⟩,⟨Z1402,Z5266,Z1402,Z1402⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5590 u39 39) u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3033,(R (R Z6866 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u31 Z741 31),(R (R Z4635 u39 39) u103 103),(R u31 Z741 31),(R u31 Z741 31)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5337,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z5674,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3337,(R (R Z7088 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7538 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u88 Z1027 88),Z4837,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1947,(R (R Z5446 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2758,(R (R Z5791 u39 39) u103 103),Z2758,Z2758⟩⟩,⟨⟨(R Z244 u77 77),Z4200,Z7743,(R Z244 u77 77)⟩,⟨(R u88 Z1251 88),Z5210,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2171,Z5529,Z2171,Z2171⟩,⟨(R Z2942 u125 125),Z6714,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u14 Z466 14),Z4450,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1428,Z5284,Z1428,Z1428⟩,⟨(R u109 Z2411 109),(R (R Z5609 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3052,(R (R Z6900 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4666,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,(R (R Z5355 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2588 49),Z5695,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3422,(R (R Z7151 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,Z7585,(R u1 Z89 1)⟩,⟨(R (R (R Z1116 u21 21) u24 24) u30 30),Z4858,(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨Z1973,Z5464,Z1973,Z1973⟩,⟨Z2779,Z5813,Z2779,Z2779⟩⟩,⟨⟨(R Z297 u78 78),Z4246,(R (R Z7776 u44 44) u108 108),(R Z297 u78 78)⟩,⟨(R (R Z1330 u25 25) u30 30),(R (R Z5227 u39 39) u103 103),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2230,Z5552,Z2230,Z2230⟩,⟨Z2978,Z6793,Z2978,Z2978⟩⟩,⟨⟨(R Z535 u12 12),Z4516,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u76 Z1455 76),Z5300,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2491 49),Z5633,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z6958 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z928,Z4774,Z928,Z928⟩,⟨Z1811,Z5380,Z1811,Z1811⟩,⟨Z2635,Z5718,Z2635,Z2635⟩,⟨Z3498,Z7240,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,Z7620,(R u65 Z127 65)⟩,⟨(R u88 Z1175 88),(R (R Z4878 u39 39) u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2056,(R (R Z5485 u39 39) u103 103),Z2056,Z2056⟩,⟨Z2831,(R (R Z5830 u39 39) u103 103),Z2831,Z2831⟩⟩,⟨⟨Z353,Z4334,(R (R Z7811 u64 64) u128 128),Z353⟩,⟨Z1355,Z5245,Z1355,Z1355⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5572,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2996,Z6831,Z2996,Z2996⟩⟩,⟨⟨Z556,Z4596,Z556,Z556⟩,⟨(R Z1552 u78 78),Z5318,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2517 113),Z5654,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7002 u44 44) u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z969,Z4795,Z969,Z969⟩,⟨Z1837,Z5402,Z1837,Z1837⟩,⟨Z2667,Z5735,Z2667,Z2667⟩,⟨Z3615,(R (R Z7346 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R (R Z7494 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1005,Z4823,Z1005,Z1005⟩,⟨(R u109 Z1905 109),Z5434,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),(R (R Z5765 u39 39) u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4020 u39 39) u103 103),(R (R Z7715 u44 44) u108 108),(R u76 Z182 76)⟩,⟨(R u88 Z1238 88),Z5198,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 Z2116 109),Z5516,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2878,Z5858,Z2878,Z2878⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z4399,(R (R Z7852 u64 64) u128 128),(R u88 (R u80 Z396 80) 88)⟩,⟨(R Z1409 u95 95),Z5270,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2358 109),Z5594,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3038,Z6871,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4642 u39 39) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5341,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z5678,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3352,Z7096,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R (R Z7550 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u88 Z1033 88),(R (R Z4841 u39 39) u103 103),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1953,Z5451,Z1953,Z1953⟩,⟨Z2764,(R (R Z5795 u39 39) u103 103),Z2764,Z2764⟩⟩,⟨⟨(R u14 Z258 14),Z4216,(R (R Z7749 u44 44) u108 108),(R u14 Z258 14)⟩,⟨(R u93 Z1286 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2181,(R (R Z5534 u39 39) u103 103),Z2181,Z2181⟩,⟨Z2953,(R (R Z6724 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z488 76),Z4466,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1440,(R (R Z5288 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2424 109),(R (R Z5617 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3067,Z6907,Z3067,Z3067⟩⟩,⟨⟨Z894,Z4700,Z894,Z894⟩,⟨Z1759,Z5361,Z1759,Z1759⟩,⟨(R u113 Z2602 113),Z5703,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3451,(R (R Z7156 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R (R Z7598 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u88 Z1124 88),Z4864,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2030,Z5472,Z2030,Z2030⟩,⟨Z2783,(R (R Z5818 u39 39) u103 103),Z2783,Z2783⟩⟩,⟨⟨Z302,Z4262,(R (R Z7780 u44 44) u108 108),Z302⟩,⟨Z1337,Z5231,Z1337,Z1337⟩,⟨Z2235,Z5556,Z2235,Z2235⟩,⟨Z2984,Z6800,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4523 u39 39) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u76 Z1459 76),Z5304,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u49 Z2505 49),Z5638,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R Z6970 u64 64) u128 128),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z932,Z4780,Z932,Z932⟩,⟨Z1815,Z5386,Z1815,Z1815⟩,⟨Z2648,Z5722,Z2648,Z2648⟩,⟨Z3506,(R (R Z7265 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3878,(R (R Z7631 u64 64) u128 128),Z139⟩,⟨(R u88 Z1181 88),(R (R Z4882 u39 39) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2070,Z5490,Z2070,Z2070⟩,⟨(R Z2838 u103 103),(R (R Z5834 u39 39) u103 103),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z366,(R (R Z4340 u39 39) u103 103),(R (R Z7818 u44 44) u108 108),Z366⟩,⟨Z1359,(R (R Z5250 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2318 109),Z5576,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3002,(R (R Z6838 u64 64) u128 128),Z3002,Z3002⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4608,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u31 (R u29 Z1557 29) 31),Z5322,(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨(R u113 Z2521 113),Z5659,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3263 u95 95) u125 125),(R (R Z7017 u44 44) u108 108),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z980,Z4799,Z980,Z980⟩,⟨Z1848,Z5413,Z1848,Z1848⟩,⟨Z2671,Z5740,Z2671,Z2671⟩,⟨Z3620,(R (R Z7355 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R (R Z7370 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z986,(R (R Z4805 u39 39) u103 103),Z986,Z986⟩,⟨Z1857,Z5420,Z1857,Z1857⟩,⟨Z2676,Z5748,Z2676,Z2676⟩⟩,⟨⟨Z154,Z3988,(R (R Z7696 u64 64) u128 128),Z154⟩,⟨(R Z1200 u95 95),Z4894,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2076,Z5499,Z2076,Z2076⟩,⟨Z2852,Z5844,Z2852,Z2852⟩⟩,⟨⟨Z380,Z4356,(R (R Z7823 u44 44) u108 108),Z380⟩,⟨Z1380,Z5256,Z1380,Z1380⟩,⟨(R u45 Z2330 45),Z5581,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3023,Z6853,Z3023,Z3023⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4624 u39 39) u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u31 (R u29 Z1568 29) 31),Z5328,(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R u49 Z2527 49),(R (R Z5664 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3323,(R (R Z7030 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R (R Z7515 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1018,Z4828,Z1018,Z1018⟩,⟨Z1930,Z5439,Z1930,Z1930⟩,⟨Z2738,Z5778,Z2738,Z2738⟩⟩,⟨⟨Z194,Z4036,(R (R Z7726 u64 64) u128 128),Z194⟩,⟨(R u88 Z1243 88),Z5203,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2145,Z5522,Z2145,Z2145⟩,⟨(R u49 Z2895 49),Z5866,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4422,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1415,Z5276,Z1415,Z1415⟩,⟨Z2382,Z5601,Z2382,Z2382⟩,⟨Z3045,(R (R Z6882 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4648 u39 39) u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1727,Z5347,Z1727,Z1727⟩,⟨Z2574,(R (R Z5683 u39 39) u103 103),Z2574,Z2574⟩,⟨Z3378,Z7120,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,Z7557,(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4848,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,(R (R Z5456 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2772,Z5802,Z2772,Z2772⟩⟩,⟨⟨(R u14 Z267 14),Z4226,(R (R Z7758 u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1307,Z5219,Z1307,Z1307⟩,⟨(R Z2186 u108 108),Z5540,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2965,Z6737,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z501 76),Z4486,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1446,Z5293,Z1446,Z1446⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5625 u39 39) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3087,(R (R Z6925 u44 44) u108 108),Z3087,Z3087⟩⟩,⟨⟨Z908,Z4732,Z908,Z908⟩,⟨Z1765,Z5366,Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z5708,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3458,(R (R Z7171 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R (R Z7611 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u88 Z1135 88),Z4871,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2045,Z5478,Z2045,Z2045⟩,⟨Z2796,(R (R Z5823 u39 39) u103 103),Z2796,Z2796⟩⟩,⟨⟨Z343,(R (R Z4284 u39 39) u103 103),(R (R Z7797 u44 44) u108 108),Z343⟩,⟨Z1346,Z5238,Z1346,Z1346⟩,⟨(R Z2240 u108 108),(R (R Z5562 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2989,Z6810,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z546 76),Z4556,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z5310,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u113 Z2510 113),Z5647,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3206 u125 125) u128 128),Z6987,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z945,Z4786,Z945,Z945⟩,⟨Z1822,(R (R Z5393 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2660,(R (R Z5727 u39 39) u103 103),Z2660,Z2660⟩,⟨Z3533,(R (R Z7275 u44 44) u108 108),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R Z7378 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z992,Z4812,Z992,Z992⟩,⟨(R Z1866 u108 108),Z5426,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2680,Z5752,Z2680,Z2680⟩⟩,⟨⟨(R Z165 u12 12),Z4002,Z7706,(R Z165 u12 12)⟩,⟨(R u88 Z1231 88),Z4902,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z2080 u103 103),Z5504,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z5848,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4371,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1395,Z5261,Z1395,Z1395⟩,⟨(R u45 Z2335 45),Z5586,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3030,Z6860,Z3030,Z3030⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z4631 u39 39) u103 103),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5333,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2531 49),Z5670,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3331,(R (R Z7061 u44 44) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R (R Z7524 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u88 Z1022 88),Z4834,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1940,Z5443,Z1940,Z1940⟩,⟨Z2750,Z5788,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z4192,Z7738,(R u65 Z227 65)⟩,⟨(R u88 Z1247 88),Z5207,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R Z2159 u44 44),Z5526,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2933 113),Z5871,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4440 u39 39) u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1422,Z5281,Z1422,Z1422⟩,⟨(R u45 Z2394 45),Z5606,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3049,Z6890,Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z5352,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z5689,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3399,(R (R Z7130 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,Z7580,(R u65 Z71 65)⟩,⟨Z1091,Z4855,Z1091,Z1091⟩,⟨Z1969,Z5461,Z1969,Z1969⟩,⟨Z2776,Z5808,Z2776,Z2776⟩⟩,⟨⟨Z292,Z4240,(R (R Z7769 u44 44) u108 108),Z292⟩,⟨Z1327,Z5223,Z1327,Z1327⟩,⟨Z2209,Z5548,Z2209,Z2209⟩,⟨Z2973,(R (R Z6757 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨Z531,Z4498,Z531,Z531⟩,⟨(R u76 Z1451 76),Z5297,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u80 Z2476 80),(R (R Z5629 u39 39) u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z6952 u44 44) u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z924,Z4771,Z924,Z924⟩,⟨Z1799,Z5373,Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z5713,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3493,(R (R Z7208 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R (R Z7616 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1146,Z4875,Z1146,Z1146⟩,⟨Z2049,(R (R Z5482 u39 39) u103 103),Z2049,Z2049⟩,⟨Z2820,(R (R Z5827 u39 39) u103 103),Z2820,Z2820⟩⟩,⟨⟨(R Z350 u103 103),Z4322,(R (R Z7801 u44 44) u108 108),(R Z350 u103 103)⟩,⟨Z1352,Z5242,Z1352,Z1352⟩,⟨(R u45 Z2302 45),Z5568,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2993,Z6815,Z2993,Z2993⟩⟩,⟨⟨Z551,(R (R Z4590 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1531 93),Z5315,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z5651,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3211,Z6996,Z3211,Z3211⟩⟩,⟨⟨Z962,Z4790,Z962,Z962⟩,⟨Z1830,Z5399,Z1830,Z1830⟩,⟨Z2664,(R (R Z5731 u39 39) u103 103),Z2664,Z2664⟩,⟨Z3581,(R (R Z7313 u44 44) u108 108),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R u65 Z25 65)⟩,⟨Z999,Z4817,Z999,Z999⟩,⟨(R Z1870 u108 108),Z5431,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z5761 u39 39) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4016,(R (R Z7712 u44 44) u108 108),(R u76 Z176 76)⟩,⟨(R u88 Z1235 88),Z5195,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u45 Z2084 45),Z5509,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,Z5852,Z2872,Z2872⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R (R Z4391 u39 39) u103 103),(R (R Z7841 u64 64) u128 128),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1406,Z5267,Z1406,Z1406⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5591,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3034,(R (R Z6867 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4636 u39 39) u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5338,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z5675,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3339,Z7089,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R (R Z7539 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u88 Z1028 88),Z4838,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1948,Z5447,Z1948,Z1948⟩,⟨Z2760,(R (R Z5792 u39 39) u103 103),Z2760,Z2760⟩⟩,⟨⟨Z247,Z4202,Z7745,Z247⟩,⟨(R u88 Z1252 88),Z5211,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2172,Z5530,Z2172,Z2172⟩,⟨Z2946,Z6717,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z476 14),Z4452,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1431,(R (R Z5285 u39 39) u103 103),Z1431,Z1431⟩,⟨(R u109 Z2412 109),Z5613,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3054,Z6903,Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4670,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,Z5358,Z1753,Z1753⟩,⟨(R u49 Z2589 49),Z5698,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3424,(R (R Z7152 u44 44) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R (R Z7587 u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R (R (R Z1119 u21 21) u24 24) u30 30),Z4859,(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨Z1974,(R (R Z5465 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2780,Z5814,Z2780,Z2780⟩⟩,⟨⟨(R Z298 u78 78),Z4248,(R (R Z7777 u44 44) u108 108),(R Z298 u78 78)⟩,⟨(R (R Z1332 u25 25) u30 30),Z5228,(R (R Z1332 u25 25) u30 30),(R (R Z1332 u25 25) u30 30)⟩,⟨Z2231,Z5553,Z2231,Z2231⟩,⟨Z2979,Z6795,Z2979,Z2979⟩⟩,⟨⟨(R Z536 u12 12),Z4520,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1456 76),Z5301,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u49 Z2492 49),Z5634,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3158,Z6960,Z3158,Z3158⟩⟩,⟨⟨Z929,Z4775,Z929,Z929⟩,⟨(R Z1812 u103 103),Z5381,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2645,Z5719,Z2645,Z2645⟩,⟨Z3500,(R (R Z7241 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R (R Z7622 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u88 Z1177 88),(R (R Z4879 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2067,(R (R Z5486 u39 39) u103 103),Z2067,Z2067⟩,⟨(R Z2834 u103 103),(R (R Z5831 u39 39) u103 103),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z354,Z4336,(R (R Z7814 u64 64) u128 128),Z354⟩,⟨Z1356,Z5246,Z1356,Z1356⟩,⟨(R u109 Z2313 109),Z5573,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2997,(R (R Z6832 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z557,Z4602,Z557,Z557⟩,⟨(R u31 (R u29 Z1554 29) 31),(R (R Z5319 u39 39) u103 103),(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R u113 Z2518 113),(R (R Z5655 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R Z7009 u44 44) u108 108),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z970,Z4796,Z970,Z970⟩,⟨(R Z1844 u44 44),Z5408,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2668,Z5736,Z2668,Z2668⟩,⟨Z3617,(R (R Z7352 u64 64) u128 128),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,Z7495,(R u65 Z29 65)⟩,⟨Z1009,Z4824,Z1009,Z1009⟩,⟨(R u109 Z1906 109),(R (R Z5435 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2726 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4024,(R (R Z7716 u44 44) u108 108),(R u76 Z185 76)⟩,⟨(R u88 Z1239 88),Z5199,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 Z2121 109),Z5518,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2879 88),Z5859,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u80 Z397 80),Z4404,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1411 u95 95),Z5271,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2360 109),Z5596,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3041,(R (R Z6873 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R (R Z4643 u39 39) u103 103),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5342,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z5679,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3355,Z7099,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R u65 Z63 65)⟩,⟨(R u88 Z1034 88),Z4842,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1956,Z5452,Z1956,Z1956⟩,⟨Z2768,Z5797,Z2768,Z2768⟩⟩,⟨⟨(R u14 Z261 14),Z4220,(R (R Z7750 u44 44) u108 108),(R u14 Z261 14)⟩,⟨(R u93 Z1287 93),Z5215,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,Z5535,Z2182,Z2182⟩,⟨Z2958,Z6725,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z489 76),Z4470,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1441,(R (R Z5289 u39 39) u103 103),Z1441,Z1441⟩,⟨Z2435,Z5618,Z2435,Z2435⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z6910 u44 44) u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z900,Z4702,Z900,Z900⟩,⟨Z1760,Z5362,Z1760,Z1760⟩,⟨(R u113 Z2603 113),Z5704,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3452,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,Z7599,(R u1 Z100 1)⟩,⟨(R u88 Z1125 88),Z4865,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2041,(R (R Z5473 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2784,(R (R Z5819 u39 39) u103 103),Z2784,Z2784⟩⟩,⟨⟨Z305,Z4264,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z305⟩,⟨Z1341,Z5232,Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z5558,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2985,Z6801,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4524 u39 39) u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1461,Z5305,Z1461,Z1461⟩,⟨(R u113 Z2506 113),Z5643,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3183 u30 30) u61 61),Z6982,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨Z933,Z4781,Z933,Z933⟩,⟨(R Z1817 u103 103),Z5387,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2649,Z5723,Z2649,Z2649⟩,⟨Z3512,(R (R Z7271 u64 64) u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R (R Z7632 u64 64) u128 128),Z141⟩,⟨(R u88 Z1184 88),Z4885,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2072,Z5491,Z2072,Z2072⟩,⟨(R Z2839 u103 103),(R (R Z5835 u39 39) u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4344,(R (R Z7819 u44 44) u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨Z1360,Z5252,Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z5577,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3005,(R (R Z6841 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4612,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u31 (R u29 Z1564 29) 31),Z5323,(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨Z2522,Z5660,Z2522,Z2522⟩,⟨Z3317,(R (R Z7019 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z981,Z4800,Z981,Z981⟩,⟨Z1850,Z5414,Z1850,Z1850⟩,⟨Z2672,Z5743,Z2672,Z2672⟩,⟨Z3632,Z7356,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36948 ok36948)
