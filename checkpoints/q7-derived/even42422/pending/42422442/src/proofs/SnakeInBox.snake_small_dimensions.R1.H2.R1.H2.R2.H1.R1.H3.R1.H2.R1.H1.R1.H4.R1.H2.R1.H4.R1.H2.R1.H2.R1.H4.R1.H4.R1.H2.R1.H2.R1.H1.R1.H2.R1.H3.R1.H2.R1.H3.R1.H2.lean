import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s31026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 999903581552459918) (lf 12080234548) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074909) (lf 1107970729880502284) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 8560036924712169029644) (lf 15101321375) (lf 15101321375))) (node (node (lf 110511187370117) (lf 3408183) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637880969) (lf 7379400274593406222360) (lf 15637880969) (lf 15637880969)) (node (lf 5436416009) (lf 138005084799008) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 9076843000750429503508) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (node (lf 131404458746023) (lf 7822320301741961707564) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 1071971070926241872) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 9076770953051996094502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143619751945) (lf 116558433779736) (lf 18143619751945) (lf 18143619751945)) (node (lf 65424633258023) (lf 9298122893429356281928) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509769) (lf 828737101985218568) (lf 123709622509769) (lf 123709622509769)) (lf 1112522164304265398))) (node (node (node (lf 1335443) (lf 3490067) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 12214845494) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 1062934733740933134) (lf 4362592311) (lf 4362592311)) (node (lf 123709823844560) (lf 9076870017950147264524) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 42333143932939) (lf 3162439) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417261) (lf 864774696573861912) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1098968479434702884) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 8560262110191096102934) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136348821) (lf 12215148598) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369155863667154988) (lf 8855301942174068244526) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 121510599237781) (lf 1071984265065775208) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584161841) (lf 8781695115361749106744) (lf 7584161841) (lf 7584161841))) (node (node (lf 101715094462601) (lf 117658213859356) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 1130484879457419272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 7969930263337716285448) (lf 778315) (lf 778315)) (lf 7852597337))) (node (node (node (lf 11074183301) (lf 3440927) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 138551887888456) (lf 1368103) (lf 1368103)) (node (lf 35738221944865) (lf 1071941933398343700) (lf 35738221944865) (lf 35738221944865)) (node (lf 1089999768121016482) (lf 9076626824669780443150) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 7527046286980775231620) (lf 3408215) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 6641602571436743295004) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980237) (lf 1130538757541249062) (lf 13758980237) (lf 13758980237)) (node (lf 139104127639725) (lf 1098979471933243424) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84023517438318590189256710) (lf 1008895937198424092) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16308936883) (lf 9298239976024551850036) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881943) (lf 1130538762373087342) (lf 122610110881943) (lf 122610110881943)) (node (lf 1990771) (lf 9003056061838852423768) (lf 1990771) (lf 1990771))) (node (node (lf 221203) (lf 131951999451166) (lf 221203) (lf 221203)) (node (lf 12953526455) (lf 1062934733338279944) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 639588115048153100) (lf 2056395) (lf 2056395)) (lf 1139548161054703804))) (node (node (node (lf 11208302727) (lf 3326247) (lf 11208302727) (lf 11208302727)) (node (lf 15637733541) (lf 131955623329876) (lf 15637733541) (lf 15637733541)) (node (lf 15369576581) (lf 1071941933532561430) (lf 15369576581) (lf 15369576581)) (node (lf 16443547813) (lf 828743699054985236) (lf 16443547813) (lf 16443547813))) (node (node (lf 95668115988618) (lf 3195235) (lf 95668115988618) (lf 95668115988618)) (node (lf 34637904994343) (lf 900806795349000222) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523156041) (lf 1130517868027969592) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 7969786163542802956324) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 112161125417036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025317) (lf 900825487046672448) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401673) (lf 639585916024897544) (lf 5973401673) (lf 5973401673)) (lf 139104664330421)) (node (node (lf 846763051944411276) (lf 98967723868206) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056381) (lf 1130500272888872972) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 738667307118886924) (lf 16980353237) (lf 16980353237)) (lf 1024065)))) (node (node (node (node (lf 90119) (lf 3260681) (lf 90119) (lf 90119)) (node (lf 35736342749209) (lf 131953475846196) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559221) (lf 85221680873486) (lf 12953559221) (lf 12953559221)) (node (lf 6510288977) (lf 8560081960708442816524) (lf 6510288977) (lf 6510288977))) (node (node (lf 1138699) (lf 3277113) (lf 1138699) (lf 1138699)) (node (lf 1044936279761125512) (lf 7379409281792660979736) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333810761) (lf 138005219033120) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960349040712) (lf 972859988789952534) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 8855355984270085161004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1107999867945271376) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 9002839867066505691184) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48929945329673) (lf 138548666662936) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407855638) (lf 1135017065716875336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622493337) (lf 1062924286098145288) (lf 123709622493337) (lf 123709622493337)) (lf 7986913385))) (node (node (node (lf 1409359877) (lf 3277079) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 116561118134336) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 1107970730014720014) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 828740400520101902) (lf 876647) (lf 876647))) (node (node (lf 9887797121270128132100) (lf 3342663) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538393350181) (lf 8855337958876459368472) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 1130504672680280102) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 9076861016248450646038) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7822230218758660702340) (lf 16107044899) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460911) (lf 963865983540903982) (lf 12953460911) (lf 12953460911)) (node (lf 14832803989) (lf 1108013062084804712) (lf 14832803989) (lf 14832803989)) (node (lf 132507192107217) (lf 9076861034940148318264) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119307280490633) (lf 10470015004) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515577) (lf 738675560167014408) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 8560262102494514708488) (lf 1827037) (lf 1827037)) (lf 860217))) (node (node (node (lf 1006706695) (lf 3244321) (lf 1006706695) (lf 1006706695)) (node (lf 12282355879) (lf 117661435084876) (lf 12282355879) (lf 12282355879)) (node (lf 4362543137) (lf 738675561106538518) (lf 4362543137) (lf 4362543137)) (node (lf 7047258149) (lf 9076770939857856561166) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789794827) (lf 3178841) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304007577741) (lf 9298023790048298139676) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432077) (lf 972874286937866288) (lf 14027432077) (lf 14027432077)) (node (lf 139104396091597) (lf 1071971067906097184) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118207768879251) (lf 819744752982736926) (lf 118207768879251) (lf 118207768879251)) (node (lf 8929043885775664726162) (lf 864791189248278582) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917878962176150) (lf 5239505895649074839560) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577880275) (lf 9076870059731589120088) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269899) (lf 98967589650476) (lf 1269899) (lf 1269899)) (node (lf 106115288703129) (lf 1098963530357309448) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 8781289767206029213708) (lf 6510321741) (lf 6510321741)) (lf 8523800687))) (node (node (node (lf 747680011046158471) (lf 3457327) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 12416508041) (lf 131955757547606) (lf 12416508041) (lf 12416508041)) (node (lf 125358017413252) (lf 1107967979960582166) (lf 125358017413252) (lf 125358017413252)) (node (lf 860263) (lf 1098959680723746836) (lf 860263) (lf 860263))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 25841409253391) (lf 6641611587432091074604) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434569) (lf 1062950677531951160) (lf 62127843434569) (lf 62127843434569)) (node (lf 61030076637231) (lf 8560226089090658467876) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7896026205551422750854) (lf 1135030262339436640) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424759972) (lf 954868682575216704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 5534689829625983565832) (lf 6510288981) (lf 6510288981)) (lf 1103514964915290292)) (node (node (lf 8117414155484147122316) (lf 112161863598126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056383) (lf 1130517865075179532) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 1044912086343483404) (lf 16980353181) (lf 16980353181)) (lf 925761)))) (node (node (node (node (lf 1138821) (lf 3490059) (lf 1138821) (lf 1138821)) (node (lf 53328528777241) (lf 109963377180726) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685058221) (lf 792718756098211854) (lf 12685058221) (lf 12685058221)) (node (lf 106389051217826615441096736) (lf 8560262104693537964044) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 9597722763) (lf 3440955) (lf 9597722763) (lf 9597722763)) (node (lf 3154468875) (lf 7379481339386699038744) (lf 3154468875) (lf 3154468875)) (node (lf 14564335817) (lf 936838887815544859) (lf 14564335817) (lf 14564335817)) (node (lf 16175145161) (lf 9076536757075279380502) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 1135001672554086444) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711230546) (lf 1062968269717995608) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129856716849) (lf 9076843016143592292400) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48932092911641) (lf 95667980976156) (lf 48932092911641) (lf 48932092911641)) (node (lf 101717107859607) (lf 1080981566769725526) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905638552) (lf 9076536749378697986056) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 974937))) (node (node (node (lf 2483200005) (lf 3375389) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 138551351017536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341855) (lf 747682760227078164) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 1071934784021987342) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3539279) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538124849165) (lf 963853888912998424) (lf 33538124849165) (lf 33538124849165)) (node (lf 128656552321162) (lf 1130522264866586662) (lf 128656552321162) (lf 128656552321162)) (node (lf 110016824881924623630630988) (lf 936838887815544864) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 30238650343447) (lf 734173610880778264) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686381) (lf 7379517383576880857140) (lf 16174686381) (lf 16174686381)) (node (lf 5973401683) (lf 1099008061853302892) (lf 5973401683) (lf 5973401683)) (node (lf 132507191877809) (lf 8560262142076933308496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972861642219094152) (lf 100066161770526) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543159) (lf 1130500272620437512) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 9076842994153359736840) (lf 1810587) (lf 1810587)) (lf 1040507))) (node (node (node (lf 1543626759) (lf 3227941) (lf 1543626759) (lf 1543626759)) (node (lf 15503646887) (lf 13691240524) (lf 15503646887) (lf 15503646887)) (node (lf 869299194305118384) (lf 1130500273559961622) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 9003083042754686468110) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593097067773902854) (lf 3440987) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 6936768500368374268044) (lf 8855392004271011168284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 1062946279485440048) (lf 5436465227) (lf 5436465227)) (node (lf 139104127590573) (lf 1108004263508508704) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118207768879239) (lf 1008900885470511148) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339638464533) (lf 7896107283534492270646) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 6124949611188743929864) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 9076897090125446414440) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537319477261) (lf 112161729380396) (lf 33537319477261) (lf 33537319477261)) (node (lf 516157) (lf 698136016963354636) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 6051198665889813790732) (lf 8389369933) (lf 8389369933)) (lf 8523849825))) (node (node (node (lf 1188989884648439812) (lf 3244337) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879620745) (lf 138553498501216) (lf 11879620745) (lf 11879620745)) (node (lf 5839118343) (lf 137999849668640) (lf 5839118343) (lf 5839118343)) (node (lf 974951) (lf 9002803822876323872788) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943849737030778894) (lf 8855247897879028072492) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716473473078771784) (lf 1107986673805738040) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192058031) (lf 9076734923155465437220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31337759301653) (lf 94568200896536) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857885867424645268) (lf 9298239982621621616704) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385241) (lf 8707529810309797806088) (lf 5973385241) (lf 5973385241)) (lf 8523800631)) (node (node (lf 86441664369572614550798358) (lf 123156980039726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1400987) (lf 1130522263121756172) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1107962482066194444) (lf 6510338079) (lf 6510338079)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884652056) (lf 117659958689846) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16980091053) (lf 972862741193359374) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764496) (lf 9076770938758344933388) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624270987) (lf 3350935) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 7379508360984463310872) (lf 11745452171) (lf 11745452171)) (node (lf 14564270217) (lf 972867689868099620) (lf 14564270217) (lf 14564270217)) (node (lf 16040960235) (lf 9076590800270807924758) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525703317) (lf 10940022812) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 9297978763947629002798) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704738771155) (lf 1108004265991782488) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194641) (lf 9076734934150581715000) (lf 7584194641) (lf 7584194641))) (node (node (lf 84628054252200188107194376) (lf 109961632350236) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015642742935) (lf 129752774959212) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 7969822176946659196936) (lf 778333) (lf 778333)) (lf 7986683961))) (node (node (node (lf 1122437) (lf 3490077) (lf 1122437) (lf 1122437)) (node (lf 15369347237) (lf 116561655005256) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 936833944576983060) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 8781442890692871716878) (lf 1892515) (lf 1892515))) (node (node (lf 774704907278172292) (lf 3391829) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292645) (lf 7896161310237346398232) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 1071947981182058534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 1062946276330831904) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 47832446984211) (lf 89620399243288) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466419) (lf 7527172400960118521908) (lf 1466419) (lf 1466419)) (node (lf 7986667543) (lf 1108015258960576620) (lf 7986667543) (lf 7986667543)) (node (lf 132506789224625) (lf 9076843033735778336848) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972878684850651272) (lf 10603839518) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543129) (lf 972862740790706184) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 9076870015751124008968) (lf 1826971) (lf 1826971)) (lf 2072701))) (node (node (node (lf 188423) (lf 3211559) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 16107044942) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115490054320) (lf 1130522263792844822) (lf 106115490054320) (lf 106115490054320)) (node (lf 16443613413) (lf 7969669061156398088212) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 3375457) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 864777995108745246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989263) (lf 1107982273275625499) (lf 6375989263) (lf 6375989263)) (node (lf 8855504637150434525356) (lf 1108016358136594464) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488007) (lf 1008906383028650038) (lf 100615985488007) (lf 100615985488007)) (node (lf 93091568025198314593337364) (lf 963870384271835190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603545) (lf 8559919828922833928200) (lf 48934106603545) (lf 48934106603545)) (lf 139104664576213)) (node (node (lf 85837127663781805736280076) (lf 123156845821996) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 85221546655756) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 9002677717688710758412) (lf 15101305037) (lf 15101305037)) (lf 1040449))) (node (node (node (lf 10268778631) (lf 3391797) (lf 10268778631) (lf 10268778631)) (node (lf 15637717129) (lf 16912466044) (lf 15637717129) (lf 15637717129)) (node (lf 1468229559387799558) (lf 127553751547936) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 16577798375) (lf 8707800032884510294036) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221903) (lf 7822284272944942678060) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353737) (lf 1044949473161969744) (lf 132506252353737) (lf 132506252353737)) (node (lf 131957436268718) (lf 9076861023945032040484) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 48930482233367) (lf 105563317338136) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339772698647) (lf 1135017065582280776) (lf 31339772698647) (lf 31339772698647)) (node (lf 103971162662587912732344344) (lf 6789077433839769534472) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 135805189939383)) (node (node (lf 122606218043535) (lf 100067638165556) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575925) (lf 1071941932861472780) (lf 4362575925) (lf 4362575925)) (node (lf 8523604047) (lf 8560027917512914272268) (lf 8523604047) (lf 8523604047)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 90117) (lf 90117)) (node (lf 18144022470681) (lf 116560312827956) (lf 18144022470681) (lf 18144022470681)) (node (lf 4094009373) (lf 1130538755796418572) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 8707610877302113878028) (lf 14967038111) (lf 14967038111))) (node (node (lf 13490004101) (lf 3424567) (lf 13490004101) (lf 13490004101)) (node (lf 828759099600830600) (lf 702645109988229144) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7047159881) (lf 135247849324571) (lf 7047159881) (lf 7047159881)) (node (lf 1108016365787996326) (lf 9076861015148939018260) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403384938639) (lf 7896107278036934131756) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1130534362313244752) (lf 16309199059) (lf 16309199059)) (node (lf 7584211053) (lf 9076843010646034153510) (lf 7584211053) (lf 7584211053))) (node (node (lf 31338296188949) (lf 117657945423896) (lf 31338296188949) (lf 31338296188949)) (node (lf 34638307581975) (lf 963880279876485192) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 936823494652723208) (lf 123709622509721) (lf 123709622509721)) (lf 135805122822326))) (node (node (node (lf 729663413244969092) (lf 3195157) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1351843) (lf 109964048269376) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 1071941932995690510) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 7969669057857863204878) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3227975) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 9298023787849274884120) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906121) (lf 1107975678689460260) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 9002983967960930648086) (lf 15772246187) (lf 15772246187))) (node (node (lf 6641530511650192507012) (lf 12886237248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 864786794422992942) (lf 11879702701) (lf 11879702701)) (node (lf 16443449557) (lf 1130534363923857512) (lf 16443449557) (lf 16443449557)) (node (lf 62129454063665) (lf 9003056044246666379320) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119307280507017) (lf 123155772080156) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 698140414741495816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 8560226073697495678984) (lf 778267) (lf 778267)) (lf 7852597305))) (node (node (node (lf 1220741) (lf 3473695) (lf 1220741) (lf 1220741)) (node (lf 10846928735012479320070) (lf 13422805064) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362575921) (lf 1130534358286712852) (lf 4362575921) (lf 4362575921)) (node (lf 1876069) (lf 9076734911060837531662) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707908) (lf 3424599) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511141) (lf 7379472334386467536924) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 828759098861748272) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 1107986671322202144) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 84023517546404981246148614) (lf 774708756708950046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 1080962875072053300) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 1108019656671526939) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 9076843038133824847960) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286299) (lf 138549069316126) (lf 1286299) (lf 1286299)) (node (lf 106115288719513) (lf 1130533257969762312) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 7969633027961332547596) (lf 1663131) (lf 1663131)) (lf 1139548161054572732))) (node (node (node (lf 10134610055) (lf 3375405) (lf 10134610055) (lf 10134610055)) (node (lf 12416589991) (lf 138552693194836) (lf 12416589991) (lf 12416589991)) (node (lf 15369674957) (lf 1130534358420930582) (lf 15369674957) (lf 15369674957)) (node (lf 1876133) (lf 972858889278324756) (lf 1876133) (lf 1876133))) (node (node (lf 95668115988614) (lf 3178857) (lf 95668115988614) (lf 95668115988614)) (node (lf 26941189316623) (lf 963857187447881758) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1130522266074546232) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 9002803831672416895012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7896026205551489900690) (lf 1008918477656555596) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702591025301) (lf 954868679756595264) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106505241) (lf 7969633025762309292040) (lf 48934106505241) (lf 48934106505241)) (lf 1135041812513980628)) (node (node (lf 990878240020267148) (lf 100067235512366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 828747552983023628) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 747674506507845644) (lf 14832803997) (lf 14832803997)) (lf 8389533793)))) (node (node (node (node (lf 155659) (lf 3293449) (lf 155659) (lf 155659)) (node (lf 53328528793625) (lf 138550545711156) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953559213) (lf 738675560569667598) (lf 12953559213) (lf 12953559213)) (node (lf 53332287299617) (lf 9002803818478277361676) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1006739467) (lf 3309881) (lf 1006739467) (lf 1006739467)) (node (lf 1044936280432230536) (lf 711652309242986520) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 48933703852041) (lf 747687708499165220) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145191) (lf 1062931982679539734) (lf 16175145191) (lf 16175145191))) (node (node (lf 83418980840614172431630340) (lf 3408255) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781442908838841073806) (lf 9298077842039919706156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309182611) (lf 1130538760359821392) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 9076734929752535203888) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48932092846101) (lf 10201579544) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107957927) (lf 1080976068271784012) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307448473) (lf 1107960283042938888) (lf 119311307448473) (lf 119311307448473)) (lf 7986913369))) (node (node (node (lf 2483101701) (lf 3375385) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 117660629778496) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 1130538755930636302) (lf 8523341879) (lf 8523341879)) (node (lf 13060808272824844976162) (lf 936826793187606542) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 9887797121271134789636) (lf 3457357) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 26941055082509) (lf 9298059816646293913624) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 936839992360697894) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930605) (lf 9076870023447705403414) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230220957683957892) (lf 16107462768) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686383) (lf 954858786970566702) (lf 16174686383) (lf 16174686383)) (node (lf 16443416725) (lf 1130538761970434152) (lf 16443416725) (lf 16443416725)) (node (lf 132507192107185) (lf 9003083065844430651448) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119309428007061) (lf 94568603549726) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558581) (lf 747682759421771784) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 8707836055084459556872) (lf 1810643) (lf 1810643)) (lf 729145))) (node (node (node (lf 1543577607) (lf 3326241) (lf 1543577607) (lf 1543577607)) (node (lf 11745419399) (lf 123158993305676) (lf 11745419399) (lf 11745419399)) (node (lf 4362477601) (lf 747682760361295894) (lf 4362477601) (lf 4362477601)) (node (lf 7852630117) (lf 8781695092272004923406) (lf 7852630117) (lf 7852630117))) (node (node (lf 43433863536651) (lf 3277145) (lf 43433863536651) (lf 43433863536651)) (node (lf 103915460010125) (lf 864776898818342940) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 1130522265537675312) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 1107999865461932064) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 87421443301511) (lf 1134996726899245086) (lf 87421443301511) (lf 87421443301511)) (node (lf 1482805) (lf 7822284278442500816950) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 5460866824533992112136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 9076897081329353392216) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 1130537656016338952) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 9076437672385918910476) (lf 6241820749) (lf 6241820749)) (lf 115457101795695841518534718))) (node (node (node (lf 1122313) (lf 3506479) (lf 1122313) (lf 1122313)) (node (lf 15637880999) (lf 138552827412566) (lf 15637880999) (lf 15637880999)) (node (lf 125358554284164) (lf 1130538756467507222) (lf 125358554284164) (lf 125358554284164)) (node (lf 7047274535) (lf 1107966880112705556) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 3342697) (lf 3422724115) (lf 3422724115)) (node (lf 34637770711055) (lf 7084333445201925619756) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 1130533261190987832) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438094895) (lf 8707800041680603316260) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253401) (lf 123156242088032) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 963875881829974080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332377) (lf 666607513789169672) (lf 53332287332377) (lf 53332287332377)) (lf 1135041811574325428)) (node (node (lf 1302559) (lf 11677581358) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 972854491231772684) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1062926485121400844) (lf 1826911) (lf 1826911)) (lf 794689)))) (node (node (node (node (lf 1204357) (lf 3522827) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 112162400469046) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058205) (lf 828747553117241358) (lf 12685058205) (lf 12685058205)) (node (lf 123710025179345) (lf 8707836057283482812428) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11476770955) (lf 3473723) (lf 11476770955) (lf 11476770955)) (node (lf 11745468587) (lf 783709903281045528) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 936838892849070116) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110461640) (lf 9002758787979561713686) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117108525670547) (lf 3539327) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622125) (lf 819750794927980590) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544200349672429731860) (lf 1130533263338471512) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7584194665) (lf 9076861030542101807152) (lf 7584194665) (lf 7584194665))) (node (node (lf 48932092846089) (lf 98966515908636) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802102669479) (lf 1135030259856408672) (lf 135802102669479) (lf 135802102669479)) (node (lf 977398781112287384) (lf 8707610875103090622472) (lf 977398781112287384) (lf 977398781112287384)) (lf 974905))) (node (node (node (lf 9463472261) (lf 3391773) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 12885934144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575607) (lf 1130494775867523092) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1098956382188863502) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3178833) (lf 112710479093893) (lf 112710479093893)) (node (lf 59927477723173) (lf 1080947480969461784) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 1044926383417786406) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 1062939679260966944) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47830836387863) (lf 783709901133471768) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607917) (lf 7822284277342989189172) (lf 132504104607917) (lf 132504104607917)) (node (lf 7986683991) (lf 1130537662727225452) (lf 7986683991) (lf 7986683991)) (node (lf 132507057856721) (lf 8707836094666878156880) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 972878684850667668) (lf 105563719991326) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825655833) (lf 828747552714588168) (lf 3825655833) (lf 3825655833)) (node (lf 1827027) (lf 8781713103371979554824) (lf 1827027) (lf 1827027)) (lf 2072827))) (node (node (node (lf 2617368583) (lf 3260709) (lf 2617368583) (lf 2617368583)) (node (lf 15503515783) (lf 14227767374) (lf 15503515783) (lf 15503515783)) (node (lf 106115624304824) (lf 1130504671606538262) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443580645) (lf 9076870019049658892302) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593105863866925062) (lf 3490139) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8707709976289488486564) (lf 1134992876461064220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 1071953478740197424) (lf 7449747535) (lf 7449747535)) (node (lf 139104127393965) (lf 1062977062656868384) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782161559) (lf 1080958479508570156) (lf 118209782161559) (lf 118209782161559)) (node (lf 64325255864357) (lf 8855337975369133785142) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 6493884492663606050824) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 9003083094431732973676) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521677) (lf 11543363628) (lf 51129505521677) (lf 51129505521677)) (node (lf 499755) (lf 698139315498287116) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 6493920523659648335884) (lf 6241755165) (lf 6241755165)) (lf 8523849793))) (node (node (node (lf 9740205143286557491204) (lf 3309873) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637815461) (lf 15033417824) (lf 15637815461) (lf 15637815461)) (node (lf 1468220762757857286) (lf 96767425511456) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 7986798631) (lf 7969822183543728963604) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 3342703) (lf 12013707411) (lf 12013707411)) (node (lf 97318524510351) (lf 9297969755648862617644) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716473473078755400) (lf 1130538758749208632) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 131957436268774) (lf 8707836070477622345764) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 48929945346069) (lf 95667712540696) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499191) (lf 1135012667670364224) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 9076464691784659927048) (lf 53332287234073) (lf 53332287234073)) (lf 7986667575)) (node (node (lf 86441664369572614550798350) (lf 131953073193006) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2056363) (lf 1044920335097200652) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 6493992581253686394892) (lf 6376054863) (lf 6376054863)) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516225560) (lf 123157516910646) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 16980091037) (lf 1130522263255973902) (lf 16980091037) (lf 16980091037)) (node (lf 123709958095064) (lf 8707908114877520871436) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 810731501045317656) (lf 15772016811) (lf 15772016811)) (node (lf 15638012041) (lf 1044925283906158628) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 7969822184643240591382) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 11544059948) (lf 117110136316053) (lf 117110136316053)) (node (lf 1369129474381430828) (lf 819750798149206062) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 119311307530389) (lf 1130538760896692312) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194609) (lf 8560262128882793775160) (lf 7584194609) (lf 7584194609))) (node (node (lf 84122774184073) (lf 112160655638556) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 698134917183275016) (lf 135801968320663) (lf 135801968320663)) (node (lf 761939) (lf 8707691939896383438856) (lf 761939) (lf 761939)) (lf 958569))) (node (node (node (lf 10000375941) (lf 3522845) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 117661166649416) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 1044920335634071572) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 9076590795872761413646) (lf 1990891) (lf 1990891))) (node (node (lf 918820095354028164) (lf 3424597) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304007577771) (lf 1134990677437808664) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027432139) (lf 1130534359494672422) (lf 14027432139) (lf 14027432139)) (node (lf 132507057873101) (lf 1107982273275625504) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 30238650327047) (lf 734173611149213724) (lf 30238650327047) (lf 30238650327047)) (node (lf 3691421747) (lf 7822320306140008218676) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1130538762238869612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587504) (lf 9076861048134287851600) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 116558836432926) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617616408) (lf 1130522262853320712) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1728715) (lf 9076897037348888281096) (lf 1728715) (lf 1728715)) (lf 8389566573))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 16912449614) (lf 11879637157) (lf 11879637157)) (node (lf 14295867593) (lf 1044920335768289302) (lf 14295867593) (lf 14295867593)) (node (lf 1941733) (lf 8707538824106122330132) (lf 1941733) (lf 1941733))) (node (node (lf 783713206178758790) (lf 3408225) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707709976289488437388) (lf 8855301933377975222302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731087) (lf 1107982275759226928) (lf 7449731087) (lf 7449731087)) (node (lf 9298240007368015970476) (lf 1108019656671526944) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171532423) (lf 1135007172595253302) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322573461) (lf 1080963974583681078) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348809) (lf 8707493781512778776584) (lf 53332287348809) (lf 53332287348809)) (lf 139104664576181)) (node (node (lf 85837127663780156267462668) (lf 131952938975276) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 738675560435449868) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 9076464693983683182604) (lf 16980386013) (lf 16980386013)) (lf 8523751521))) (node (node (node (lf 110511187370119) (lf 3424565) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416589961) (lf 5829873772398985314328) (lf 12416589961) (lf 12416589961)) (node (lf 1646665) (lf 138004279394336) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9076734914359372414996) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 9298023798844391161900) (lf 96218744414351) (lf 96218744414351)) (node (lf 131955422757064) (lf 1130531063778312272) (lf 131955422757064) (lf 131955422757064)) (node (lf 131957436235950) (lf 9002803832771928522790) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 31337759301641) (lf 109961363914776) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508519) (lf 8855392028460266979400) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509781) (lf 7969669054559328321544) (lf 123709622509781) (lf 123709622509781)) (lf 135805928259798)) (node (node (lf 855771350710796430) (lf 105565196386356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 1130534357749841932) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 8707601870102859120652) (lf 6375989279) (lf 6375989279)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 155653) (lf 155653)) (node (lf 35736342749213) (lf 117659824472116) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389107757) (lf 698139315632504846) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 6789194529629104635916) (lf 1843297) (lf 1843297))) (node (node (lf 13490135177) (lf 3506487) (lf 13490135177) (lf 13490135177)) (node (lf 1044936280432230564) (lf 6420178589958019465240) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5973286921) (lf 135250333057056) (lf 5973286921) (lf 5973286921)) (node (lf 1908841) (lf 9076897043945958047764) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 131404458745999) (lf 8855337969871575646252) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 1098992668690514000) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 9076861025044543668262) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48930482233365) (lf 123155503644696) (lf 48930482233365) (lf 48930482233365)) (node (lf 65424633159703) (lf 9298167929425630068808) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441666201) (lf 972852292208558088) (lf 119311441666201) (lf 119311441666201)) (lf 1112522164304265398))) (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 112163071557696) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 1130534357884059662) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 9002686725987477143566) (lf 876645) (lf 876645))) (node (node (lf 9887652997285959254020) (lf 3260743) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 24741897609229) (lf 864774699795087384) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874766045320) (lf 792724804284579878) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 9224444023324234301610) (lf 9076770944255903072278) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822122132367603810436) (lf 13423108168) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 8855337970971087274030) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564368533) (lf 1099005862830047336) (lf 14564368533) (lf 14564368533)) (node (lf 7583965233) (lf 9076843020541638803512) (lf 7583965233) (lf 7583965233))) (node (node (lf 119309428007063) (lf 131951865233436) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651826838) (lf 1130485978969063432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 8707800026287440527368) (lf 680011) (lf 680011)) (lf 7852466233))) (node (node (node (lf 1351813) (lf 3490079) (lf 1351813) (lf 1351813)) (node (lf 10847144907794593103878) (lf 13690847308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35737953509409) (lf 1130537656821645332) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315726437) (lf 8560262105793049591822) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 7379508363183486566428) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832771277) (lf 1130504673351368752) (lf 14832771277) (lf 14832771277)) (node (lf 132507057823949) (lf 1044949469739221024) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87421443301523) (lf 783715955963707422) (lf 87421443301523) (lf 87421443301523)) (node (lf 16308953267) (lf 1135006070600597556) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164759) (lf 1108019659154571380) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 8781713147352444665944) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302683) (lf 10604232734) (lf 1302683) (lf 1302683)) (node (lf 12416639129) (lf 1071941932593037320) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956932425629850) (lf 8559928838321111941132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1139548160517701820))) (node (node (node (lf 11208351879) (lf 3440941) (lf 11208351879) (lf 11208351879)) (node (lf 11879637129) (lf 14228111444) (lf 11879637129) (lf 11879637129)) (node (lf 125358554317000) (lf 1130537656955863062) (lf 125358554317000) (lf 125358554317000)) (node (lf 1892455) (lf 1044916484389994516) (lf 1892455) (lf 1892455))) (node (node (lf 783713206178758790) (lf 3211625) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060967) (lf 963857190132301854) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434573) (lf 1044936279022436408) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574767) (lf 7674674287159932289060) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7896026202252887867526) (lf 1008922875703066708) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702322458773) (lf 105561572622400) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401625) (lf 8559928836122088685576) (lf 5973401625) (lf 5973401625)) (lf 1135041812513980596)) (node (node (lf 990895282651873428) (lf 105564793733166) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 1130504670935449612) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 792710503452639244) (lf 16980353229) (lf 16980353229)) (lf 8389402689)))) (node (node (node (node (lf 9518673074317735018500) (lf 3326217) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 53330676293663) (lf 12080627764) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559197) (lf 747682759824424974) (lf 12953559197) (lf 12953559197)) (node (lf 6510288929) (lf 9076590794773249785868) (lf 6510288929) (lf 6510288929))) (node (node (lf 5033271307) (lf 3359035) (lf 5033271307) (lf 5033271307)) (node (lf 1044936280432214152) (lf 9297870665461944008728) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874249) (lf 792723704772952100) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 1107967979624333334) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651726) (lf 1080958476085739564) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1089988771796639890) (lf 1044953871208480856) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7584211025) (lf 8707836077074692112432) (lf 7584211025) (lf 7584211025))) (node (node (lf 31338296188937) (lf 86871887822876) (lf 31338296188937) (lf 31338296188937)) (node (lf 101717107957911) (lf 1080980466318344270) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622395033) (lf 7674584199774221926408) (lf 123709622395033) (lf 123709622395033)) (lf 7986913337))) (node (node (node (lf 1409392645) (lf 3408153) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 123158187999296) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4228243487) (lf 698140415546802196) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 972855590743441422) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3408207) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416805) (lf 900803496814116888) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 1130517866820010022) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 9076897045045469675542) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957885309060) (lf 16912769148) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607919) (lf 963865986225324078) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834406036) (lf 1071986464089030764) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 9076870042139403075640) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428007049) (lf 95668115193886) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772813337) (lf 1130494775062216712) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 9076770936559321677832) (lf 1810635) (lf 1810635)) (lf 7047159865))) (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (node (lf 15503581351) (lf 131955086458956) (lf 15503581351) (lf 15503581351)) (node (lf 96716463925156082222497824) (lf 1130494776001740822) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315693605) (lf 9076842997451894620174) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863667727) (lf 3359067) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884133) (lf 7822320292945868685340) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 1044931880975925296) (lf 15906480269) (lf 15906480269)) (node (lf 132507057627309) (lf 1044953867785797664) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615985504407) (lf 89620801896478) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638579237) (lf 9298023804341949300790) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108004270019068054) (lf 630578716770140168) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9224480056519836713138) (lf 9076861061328427384936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143888187405) (lf 105564659515436) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 1107970729612066824) (lf 12953526425) (lf 12953526425)) (node (lf 8389369941) (lf 5534689831825006821388) (lf 8389369941) (lf 8389369941)) (lf 1040509))) (node (node (node (lf 1188963496369373188) (lf 3178801) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637733513) (lf 14362329174) (lf 15637733513) (lf 15637733513)) (node (lf 125358554316932) (lf 90170355646496) (lf 125358554316932) (lf 125358554316932)) (node (lf 909415) (lf 7674584206371291693076) (lf 909415) (lf 909415))) (node (node (lf 5570207763) (lf 3195245) (lf 5570207763) (lf 5570207763)) (node (lf 61026049777679) (lf 7379508371979579588652) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396644407632502292552) (lf 1130534360702631992) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 110620845065368920025317422) (lf 8781587017975575740452) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143619768341) (lf 85772107743256) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002839869819446395028) (lf 9298167925027583557696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 6789068426640514777096) (lf 5973385289) (lf 5973385289)) (lf 2023543)) (node (node (lf 18144022421519) (lf 116559910174766) (lf 18144022421519) (lf 18144022421519)) (node (lf 1466523) (lf 972862741059141644) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1071933684510359564) (lf 6510338135) (lf 6510338135)) (lf 14167666970339222224960)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 12214452278) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980091061) (lf 1130504671069667342) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 8781623033578455236620) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624254603) (lf 3506491) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 6715425574329711493144) (lf 11611234443) (lf 11611234443)) (node (lf 14027399305) (lf 936838890701586468) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 9076545764274534137878) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657349) (lf 3342721) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695688749) (lf 7896026214343152943150) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632852) (lf 1071975468972752984) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 9076870037741356564528) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84628054252200188107210772) (lf 100066027552796) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 135802102669463) (lf 1135039055949430896) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905540248) (lf 6789194527430081380360) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 7986815065))) (node (node (node (lf 10000343173) (lf 3440925) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 112163608428616) (lf 12148121765) (lf 12148121765)) (node (lf 12953575599) (lf 792718756500865044) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1107963581577822222) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3244369) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403915789) (lf 1134990677303214104) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1130531060959739942) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630434348) (lf 1107975676205760544) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 47832447000599) (lf 900803493189935128) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174817457) (lf 9298023803242437673012) (lf 16174817457) (lf 16174817457)) (node (lf 5973401623) (lf 1108015258624950299) (lf 5973401623) (lf 5973401623)) (node (lf 132507057856689) (lf 9076770976141740277840) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822186296669536392) (lf 109961766567966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543157) (lf 1130504670667014152) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 9003074032256896827400) (lf 1827019) (lf 1827019)) (lf 2056435))) (node (node (node (lf 122887) (lf 3309861) (lf 122887) (lf 122887)) (node (lf 100617059360903) (lf 14362001486) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304816) (lf 936833944711200790) (lf 106115624304816) (lf 106115624304816)) (node (lf 1908965) (lf 9076897040647423164430) (lf 1908965) (lf 1908965))) (node (node (lf 9961593105864873598982) (lf 3539291) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8707655931444491223180) (lf 783713201815928862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465167) (lf 1098975076504469552) (lf 5436465167) (lf 5436465167)) (node (lf 9298240007368016167116) (lf 1108013059601661984) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615985488019) (lf 1008905283517022260) (lf 100615985488019) (lf 100615985488019)) (node (lf 64325255864341) (lf 900819989488533558) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348821) (lf 6789032397843495747592) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 9076870070726705397868) (lf 7852433461) (lf 7852433461))) (node (node (lf 85837127537679366701088780) (lf 116559775957036) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516147) (lf 1130484879725854732) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 7969660049559096819724) (lf 8389369885) (lf 8389369885)) (lf 1040497))) (node (node (node (lf 1188989885655097350) (lf 3326257) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12416491657) (lf 138554572243056) (lf 12416491657) (lf 12416491657)) (node (lf 1468229558850879494) (lf 101165472088096) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 843815) (lf 8707691946493453205524) (lf 843815) (lf 843815))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 97318524477583) (lf 810742499382820908) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556937) (lf 972891879123910736) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796782) (lf 9076770951952484466724) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18143619768329) (lf 98966247473176) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772796967) (lf 7822338331533634011208) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 675614713043927048) (lf 6510288921) (lf 6510288921)) (lf 65428660084791)) (node (node (lf 86441664369572064459407374) (lf 138550143057966) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150015983770) (lf 1130531059214909452) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 7674584201973245181964) (lf 8523604055) (lf 8523604055)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 3244303) (lf 1204363) (lf 1204363)) (node (lf 10625756967207516209176) (lf 131953610063926) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808193998979228) (lf 1044920335231418382) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709958095056) (lf 9003056020057410568204) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 15771984011) (lf 7084369463003828371480) (lf 15771984011) (lf 15771984011)) (node (lf 128107668971721) (lf 1062939682415673380) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 9076626829067826954262) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 11678277678) (lf 99516339626117) (lf 99516339626117)) (node (lf 1369155862660497452) (lf 7822284274044454305838) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14295916693) (lf 1062977065811017832) (lf 14295916693) (lf 14295916693)) (node (lf 62129722499121) (lf 9002983986652628320312) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101715094462613) (lf 10469621788) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 698136016694919176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 8781478916191355863048) (lf 761931) (lf 761931)) (lf 958553))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 123158724870216) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 1130531059751780372) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 7969822180245194080270) (lf 1925283) (lf 1925283))) (node (node (lf 918828891447050372) (lf 3539285) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 7084261378811794538524) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 1130537658029604902) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873069) (lf 972878680487821344) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832447049751) (lf 810737553593761820) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 9298059832039456702516) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748119) (lf 1130537662861443182) (lf 119311441748119) (lf 119311441748119)) (node (lf 8892402629997261095088) (lf 9076897076931306881104) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 237595) (lf 117658348077086) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 1044920334828765192) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 5460875833932270125068) (lf 2056403) (lf 2056403)) (lf 114852565098911132447113276))) (node (node (node (lf 9597689991) (lf 3260711) (lf 9597689991) (lf 9597689991)) (node (lf 12416508069) (lf 1032270) (lf 12416508069) (lf 12416508069)) (node (lf 13758963845) (lf 1130531059885998102) (lf 13758963845) (lf 13758963845)) (node (lf 15906676901) (lf 738671705165398036) (lf 15906676901) (lf 15906676901))) (node (node (lf 86871016292486) (lf 3514795) (lf 86871016292486) (lf 86871016292486)) (node (lf 1433647) (lf 864777998329970718) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 1130538758212337712) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 7674593222366639472676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782210711) (lf 100066497904694) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447573) (lf 8855337980866691924032) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288983) (lf 9002641686692668473352) (lf 6510288983) (lf 6510288983)) (lf 139104664461525)) (node (node (lf 103914386137229) (lf 138550008840236) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 747682759690207244) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 6493929530858903093260) (lf 15101304989) (lf 15101304989)) (lf 1024113))) (node (node (node (lf 13490004103) (lf 3522869) (lf 13490004103) (lf 13490004103)) (node (lf 15637881009) (lf 6346382606463792283672) (lf 15637881009) (lf 15637881009)) (node (lf 5973352521) (lf 129752774836256) (lf 5973352521) (lf 5973352521)) (node (lf 16577847527) (lf 9002983966861419020308) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 131403384971431) (lf 7527172396562072010796) (lf 131403384971431) (lf 131403384971431)) (node (lf 131956429430984) (lf 1062963871671484496) (lf 131956429430984) (lf 131956429430984)) (node (lf 131407344877742) (lf 9076590809066900946982) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48929945346057) (lf 112160387203096) (lf 48929945346057) (lf 48929945346057)) (node (lf 65424767508503) (lf 9298113886230101524552) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441764553) (lf 8707538817509052563464) (lf 119311441764553) (lf 119311441764553)) (lf 135805928259766)) (node (node (lf 999886538786652302) (lf 109963242962996) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575901) (lf 1098963530625744908) (lf 4362575901) (lf 4362575901)) (node (lf 8523603999) (lf 9002749775282748817420) (lf 8523603999) (lf 8523603999)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 286725) (lf 286725)) (node (lf 53328528793629) (lf 123157382692916) (lf 53328528793629) (lf 53328528793629)) (node (lf 8389107741) (lf 698140415144149006) (lf 8389107741) (lf 8389107741)) (node (lf 53332555735073) (lf 7969786150348663422988) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 900803497552822404) (lf 3178809) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1044931881714614408) (lf 7084261376612771282968) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7047028745) (lf 135248185573408) (lf 7047028745) (lf 7047028745)) (node (lf 7584161865) (lf 828744798566613014) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010555477762724118670) (lf 9298059827641410191404) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309215443) (lf 1130537660848177232) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 9076897053841562697766) (lf 7584211049) (lf 7584211049))) (node (node (lf 31337759285257) (lf 131951596797976) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 9298239987019668127816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622493385) (lf 1044909887320227848) (lf 123709622493385) (lf 123709622493385)) (lf 974965))) (node (node (node (lf 872488965) (lf 3162391) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 12885540928) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 1098963530759962638) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 9076473702282449567758) (lf 827427) (lf 827427))) (node (node (lf 9887797112474035109892) (lf 3293511) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 59926403964965) (lf 7822320290746845429784) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 1130500274633703462) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9076843001849941131286) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 1335374) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030849709) (lf 9298059828740921819182) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704738771093) (lf 1130537662458789992) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107241) (lf 8781713129760258621496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094446217) (lf 138548935098396) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 85221278220296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 9076734907762302648328) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 860249))) (node (node (node (lf 1105927) (lf 3522847) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 116561923440716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362543153) (lf 1130538756333289492) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 8781623034677966864398) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603750411) (lf 3539287) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304007577765) (lf 7379562406379015110684) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906513101) (lf 936845489918836784) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823917) (lf 1062963868517138464) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615582834835) (lf 810737553727979550) (lf 100615582834835) (lf 100615582834835)) (node (lf 16308920467) (lf 7379562420672666271798) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568621101266) (lf 1130538762775740532) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16443662515) (lf 9076861052532334362712) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269907) (lf 95669054717996) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 1130534357481406472) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 8707502790911056789516) (lf 6510321749) (lf 6510321749)) (lf 9335178535360133824700))) (node (node (node (lf 11208417415) (lf 3457325) (lf 11208417415) (lf 11208417415)) (node (lf 15637815463) (lf 123159664394326) (lf 15637815463) (lf 15637815463)) (node (lf 116561924391044) (lf 1107970730551590934) (lf 116561924391044) (lf 116561924391044)) (node (lf 7449944167) (lf 1062930883167911956) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 3228009) (lf 1204243) (lf 1204243)) (node (lf 61026184060943) (lf 1080950780444147742) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412361) (lf 1130531062167699512) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856700463) (lf 7969930278730879074340) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7896026205551489900678) (lf 116559172321364) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 6936804533563976614036) (lf 9298113881832055013440) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 9002650693891923230728) (lf 53332287332425) (lf 53332287332425)) (lf 1135041812513849524)) (node (node (lf 990895282651873420) (lf 109962840309806) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 936833944040112140) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 972854491231813644) (lf 14832738461) (lf 14832738461)) (lf 925793)))) (node (node (node (node (lf 1106053) (lf 3457291) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 105565330604086) (lf 35736342732825) (lf 35736342732825)) (node (lf 16980123837) (lf 1130494775464869902) (lf 16980123837) (lf 16980123837)) (node (lf 6510223393) (lf 8560117989505461846028) (lf 6510223393) (lf 6510223393))) (node (node (lf 80396297311661228071944203) (lf 3391803) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 7379472332187444281368) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 828752501791981604) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145189) (lf 7674584207470803320854) (lf 16175145189) (lf 16175145189))) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715618958) (lf 954857687458938924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 1130531064315183192) (lf 1744981) (lf 1744981)) (node (lf 7584210993) (lf 9076770958549554233392) (lf 7584210993) (lf 7584210993))) (node (node (lf 48930482233353) (lf 94568469331996) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091735) (lf 1135039055815114830) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008925627905638600) (lf 8707601867903835865096) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 974953))) (node (node (node (lf 2483134469) (lf 3424537) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927599370608674) (lf 131954281152576) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523341871) (lf 738675560972320788) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 1044913185855111182) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 3457359) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416781) (lf 954846689524039704) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 972868789379727398) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 792723697592205344) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 1335422) (lf 1237015) (lf 1237015)) (node (lf 12953460909) (lf 7084369478396991160372) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 1130534364192292972) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 9076897063737167347768) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 828746454143238280) (lf 98966650126366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655861) (lf 792718755695558664) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 8707908112678497615880) (lf 2056413) (lf 2056413)) (lf 1024123))) (node (node (node (lf 73735) (lf 3195173) (lf 73735) (lf 73735)) (node (lf 12282290311) (lf 138552156323916) (lf 12282290311) (lf 12282290311)) (node (lf 869299194305118384) (lf 792718756635082774) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564517) (lf 9076861011850404134926) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448981879698046982) (lf 3391835) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130303739076749) (lf 1080949679992717340) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1130531061630828592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 1098997064119549984) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615582834823) (lf 94568939372588) (lf 100615582834823) (lf 100615582834823)) (node (lf 29140480991253) (lf 864791192469504054) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568621101206) (lf 6051162634893771505672) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2007157) (lf 9076870068527682142312) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521685) (lf 109962706092076) (lf 51129505521685) (lf 51129505521685)) (node (lf 864792845495992472) (lf 1130538755527983112) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820701) (lf 666609712812425228) (lf 6241820701) (lf 6241820701)) (lf 8523849841))) (node (node (node (lf 9740205143286557491204) (lf 3211569) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 131956428636256) (lf 12416589989) (lf 12416589989)) (node (lf 5839118409) (lf 91269867290656) (lf 5839118409) (lf 5839118409)) (node (lf 7449927719) (lf 9002749779680795328532) (lf 7449927719) (lf 7449927719))) (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91277957943850287122169870) (lf 7527082324569524437036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226540220488) (lf 1130537659237564472) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192090799) (lf 9002947946860493013028) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13745439023113) (lf 86871619387416) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 1008911878103760960) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972287513) (lf 7969660047360073564168) (lf 48933972287513) (lf 48933972287513)) (lf 8523800663)) (node (node (lf 86441664234464075638292494) (lf 117659421818926) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2056371) (lf 972854493581082636) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1098955282677235724) (lf 8523620447) (lf 8523620447)) (lf 3162371)))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1138823) (lf 1138823)) (node (lf 10625612834976808796184) (lf 116560447045686) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12684992669) (lf 936833944174329870) (lf 12684992669) (lf 12684992669)) (node (lf 1013431976714764496) (lf 9002983962463372509196) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476787339) (lf 3522875) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 7084360455804573614104) (lf 15772000427) (lf 15772000427)) (node (lf 15638143177) (lf 1130517866685792292) (lf 15638143177) (lf 15638143177)) (node (lf 7449976939) (lf 9002803823975835500566) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339658901) (lf 10939990040) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446959) (lf 8855256906177794457646) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564368595) (lf 1130534362850115672) (lf 14564368595) (lf 14564368595)) (node (lf 62129722695729) (lf 9076897059339120836656) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84628054252200188107210760) (lf 105563585773596) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 100617327796375) (lf 96767426125872) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627771322520) (lf 8707655911099364409352) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 7986815033))) (node (node (node (lf 11074084997) (lf 3473693) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 13422411848) (lf 11611185285) (lf 11611185285)) (node (lf 12953575583) (lf 1130504671472320532) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 7674584203072756809742) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3342673) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307651596) (lf 83571340066840) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249052440094493458444) (lf 1062940781927301158) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 110016824881924623227781164) (lf 1107976775717404704) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 47830836371475) (lf 1134996726496591896) (lf 47830836371475) (lf 47830836371475)) (node (lf 1080969475564880044) (lf 864790092957876276) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839151127) (lf 1108015261108060268) (lf 5839151127) (lf 5839151127)) (node (lf 132507057660081) (lf 8707908152260916215888) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 972878684850667656) (lf 112160789856286) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825639449) (lf 936833943771676680) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 9076861008551869251592) (lf 2056415) (lf 2056415)) (lf 2056427))) (node (node (node (lf 2617434119) (lf 3162407) (lf 2617434119) (lf 2617434119)) (node (lf 127005875364007) (lf 15033172046) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115624272048) (lf 972862741730230294) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241445) (lf 675621310113693716) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 819742002056183838) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197556239) (lf 1130537658700693552) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368016167084) (lf 1108015258624950304) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118208171532435) (lf 98966986276916) (lf 118208171532435) (lf 118208171532435)) (node (lf 64324987297813) (lf 8855401025763917086774) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 7969624018563054534664) (lf 5973401685) (lf 5973401685)) (node (lf 68727329169461) (lf 9076897092324469669996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280084) (lf 117659287601196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558540946620442) (lf 698140415009931276) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 8559955859918876213260) (lf 15101305045) (lf 15101305045)) (lf 1040481))) (node (node (node (lf 1188989885655097348) (lf 3375413) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 15637880997) (lf 16107159664) (lf 15637880997) (lf 15637880997)) (node (lf 1468229559387750406) (lf 138003205521440) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16040927463) (lf 9002839851673342902292) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 131403519221927) (lf 7379562415175108132908) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353741) (lf 1130522267685158992) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796782) (lf 8781713118765142343716) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 31338296188951) (lf 100065759117336) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638441930791) (lf 9298077857433082495048) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973286937) (lf 6124994647185017716744) (lf 5973286937) (lf 5973286937)) (lf 69826975031351)) (node (node (lf 105014031999119) (lf 11677974574) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 1062934733606715404) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 7969732107153134878732) (lf 6376054815) (lf 6376054815)) (lf 3227907)))) (node (node (node (node (lf 1335435) (lf 3424531) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 138550679928886) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 1130531059349127182) (lf 1564735) (lf 1564735)) (node (lf 123709958062288) (lf 9076861010750892507148) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 24740957888523) (lf 3547567) (lf 24740957888523) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 7379517368183718068248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 1071946881670430756) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 9076734915458884042774) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670533) (lf 12080930868) (lf 117108525670533) (lf 117108525670533)) (node (lf 1369155863667154990) (lf 7896071250339426730030) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 134705007239381) (lf 1130533264412213352) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584161873) (lf 9076770962947600744504) (lf 7584161873) (lf 7584161873))) (node (node (lf 119307280507029) (lf 116558702215196) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925158) (lf 698139315229851656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 9076626821371245559816) (lf 778323) (lf 778323)) (lf 958521))) (node (node (node (lf 1155205) (lf 3408159) (lf 1155205) (lf 1155205)) (node (lf 8412526040113556504708) (lf 131954818023496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 1062934734143586324) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 8560117990604973473806) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707914) (lf 3359063) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130303739125925) (lf 711654511487467548) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 1107976778201088038) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 1062950674377408544) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84022336846697872777953286) (lf 89620667285532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 900818889976905780) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 1108016360619688046) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085497268139327664) (lf 8707908156658962727000) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 253979) (lf 123155906297886) (lf 253979) (lf 253979)) (node (lf 12416639157) (lf 1130531058946473992) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 5534662810227242549260) (lf 1728667) (lf 1728667)) (lf 1139548161054703836))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (node (lf 11208532105) (lf 123159530176596) (lf 11208532105) (lf 11208532105)) (node (lf 14295834757) (lf 1062934734277804054) (lf 14295834757) (lf 14295834757)) (node (lf 2007269) (lf 792714901499150356) (lf 2007269) (lf 2007269))) (node (node (lf 95667109314694) (lf 3162467) (lf 95667109314694) (lf 95667109314694)) (node (lf 26941189349415) (lf 9298059819944828796958) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 936849887965347896) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 7674638258362913259556) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6715326495144419672198) (lf 109962102161480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973625493) (lf 9298059838636526469184) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348761) (lf 9076428662987640897544) (lf 53332287348761) (lf 53332287348761)) (lf 139104664461493)) (node (node (lf 121506572181645) (lf 11543756844) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548443) (lf 792718755963994124) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 9076473701182937939980) (lf 14832804045) (lf 14832804045)) (lf 1024097))) (node (node (node (lf 10268778629) (lf 3359031) (lf 10268778629) (lf 10268778629)) (node (lf 15637815433) (lf 7084252369413516525592) (lf 15637815433) (lf 15637815433)) (node (lf 7047094345) (lf 130852286480416) (lf 7047094345) (lf 7047094345)) (node (lf 16040911015) (lf 8707908119275567382548) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944596496403) (lf 3416479) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015105872015) (lf 900814488709169196) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 1130533262801600592) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 9076734924254977064998) (lf 1974385) (lf 1974385))) (node (node (lf 48932092846103) (lf 10201186328) (lf 48932092846103) (lf 48932092846103)) (node (lf 30239992635415) (lf 954873080621727816) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441764505) (lf 9076473698983914684424) (lf 119311441764505) (lf 119311441764505)) (lf 135805928128694)) (node (node (lf 999903581552459926) (lf 112162266251316) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074925) (lf 1130537656284774412) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 6494001588452941152268) (lf 15101321431) (lf 15101321431)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p31026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec37e453d8a8214f42e250a39ffa238a003c0671dba19d40318e370006000400382e3210609140f58861113222a423b852f0a66058c1ca8ef0a143125c773847b213f01d484ec18f1d61426e1728244a13318ec3b15097849a0924252854f88f6125c2a7509586aa042a2a7cd8d1dce064c0278075101a22644548d8d009e3b9c84a84770ce2153a84acee70a66153e778877d0e861e94777454d8a9a16cc2a750938e86197c320509182ee3ac2847c65f0a464022002c143000a01ca846c1751d61422e1c29078a11300ac0138df486e311dc0a083711149421e338853908ed0e9646b880a87470e8c1f183a4a10b00cc8274feb843e3faa83cc22120f1420e11082e3048a033c840c85b103b23dc40e507f8026003c0af507d801e058283dc221048a409c03950798cd6015c1235077844203a40b88379048e41d60a1885d06e323c4414436d86e20f6c1b650738bae17fc30c50718232178c296506f892641b632a86929cc3059c73081891d79059e0c381931cc5058e0b3801902c51dae07881228ecf1dac31887668dbf00740578f7a8db71b7c31786da90cf23d44334b678ea61d545b3506b83c603c47bd5069851e0bba833c663047d419628e85c4a0c71a6437a5061812202e2100c3df07b21804100505f887610f412c505d8cc608fc0888121004602bc236505b88720e7282cc0f102c1415e21b8452a0ab22644754231843e00bc15a8230a0a703c409450518122037a827c09101794136078809100451e0e3a187688eff1dfc31b87829f1310dc22a4aa5838a3e242e24aa38d020962489caa30f9a2a92310c3dd07ca0cbc22a461f8c4216a430f489792260f5c44f8896a0970e24486888391f2220a824c65f08da178c2958f5c8227198c7e7811308d9079e0e181e6a08f180430c5045812202ea821c1c9038602ea820c09101b90a561138295004540fe4b7896d040e261281ec475202201d280ac04f202940ee7b283cd024540e61bd8246a06f10d422750358cea11d2819d0330f461e8478f50339e5e1eb47a5503180b611da78dc78d0f163c6a817c043024940b6112867f0c8140ae1108175070a01b4814c247204f1be4401502581f214f428650238902403a810c3df0b89407e17189eaa03b40745058751140540763a9875514c5406e038884f909e23f4402487191ee21c280cc6f911c5405e47d886ca01f400c807807091673ff4459501588ea404e03890119142403e47d8802a01b006400e80dca017135451b48bb91f222ea804c499200f00e42355005945e269410289c0a007088442b88a1048e1dcc23b5001892e1a4a7ffc84d1ffb23ec4504ffb801202a27fcc21f04613fde02f80869feb25bc10289789fe7092c37b4c2d985a2e8c0b68b9e985b06040ba8c2c9fe319dc3494fed8f6a3fb27f7c81710a13fb63a285c49fd70d44324803104653fa642b88fb110d3f9e3b087c2818703c409240bf817e0044061414d887605327f2c1bf085204c40f84fe3837e10b406681f28ebb1d743ac864083ff07140ff47c58a761fe442044598bca1f12096c7b30f861f143a186590c81049e09380130259115e22c83d908ad3f8602184669fbf20143fac00d0fea1fca7eec69f09613f6e04a84bf01793e561928f94905f23e44174fd98caa11927ebc64904613f5639880e29fa71d0c1ca87809fa30d141fa4e41808604a271fc0f102c938f671e8e4d1c921eb47204e3d9c7e39143cb8e3c9c7f1e643ca8e3e911323c44444fcf844601140114fcd898e1cdc27d4fcb91fa208a611cc25184617127e4c663008a11a27e3c8fd109d3f163a187809f8703cc1fa4fc180820d94094409b8392026a465c8f111953ece7d18c10907b3ecc41e4fbf8ff6210a7dec6990de53eee11282588e971d2c3204fb981e2057a7dbc4f50c3120e62ee88389f6b105c0f24fb3921223627d8c11f0226008a0f2c5e303c93ebe1e68fae9f53070c7d44faf8816114a40bc8f7102d3eb620784549f4f070c7d3482591e22092477c8f711dd21f63a187628fff1ffc43e4fab8bb6105445fc7b30f8922be48488be8ff71fec45748c591ba23123fcc7f91185221646288dd11093e860e18fa09f53179c7d3c40d03cd3d7e2f38f5e9f4b21ec47c88349f4317a47d04fa3838a072406e4fa18836079a7c9c3291f253e7e14983089f3b19e43494f9b8c5a1df27ccc6370c761bca481c62d0c5e1bca3fec7fd12053e5e33e877c9f2b102c2274f93879a113a7c8c22704520fd27c7c29305ad3e363c6878b1d7910862108f78913b2274419c8ff10653e2e11a841105a13e2607c81fe90f323fc43c4925924a008a7c3c33b06b13e162ab84ff0a2908ee27f853a816b02d411d82d89f070a4c20883f49f0306f42ea81d69eff104c08b8f5c9efb28dc06689b49003200445f853a9ef7079c0f1841302513de619d83889eef046c0dc414d838a05340ff48df8ca61a4a37dc65f08d51be647d885681c71be431a86fa81c3038400b80e28fe31fc446f862a9eeb053c0db4f7385de243c434c8f510d13dc607880229edf07141004f6d8a0214b244dc89b1ed7242441e4f699222211646e8844920f24244834f6787b60e7a7b2c3c71ec710242274f6188220b4a7afc1c3016e20e620b81e68ffb1ff441c41e5838604640f24f5d838607927adc08503713d6635283f10b89) (ReplayFast.packedGroup 6 0x42fa885d10b1dca125c862510f80e6409c886510ba21606da87dc67521f64432885c0471dca3a3c0b58d8d219a01cc40588d710be443476e80651c6e203444c88a9210e3bc46498eb1221614fc0f681fd136944361bc90c6a217093c3bf51098352441e01a8086a143016c850510588160b42876ce6d1dca3bbc1b68355153103260648d8d1dd20a0487651038c021872880c52f0a663bc487fc6791f8943f67368df519263ac40e68a8103c6178c2ee8596a1f70bcc23b50f981a6207445150f78bc6078a87ad05b08720fac18350f3848a0c7c80bd01710ad43b677290ed04fe3b7c7728eb1088a115c51150ef87ba0c1a876c4a3218943ae47d8826a1cf0de412342bb807e0aea376c4db0dd9437e2a1839502c5428685a82f300ef088403b509f8c72008a84bc2dd01bd153e1c29087218e0bce85288a68577133423440c99dd203242a7409785e60aec04b829ea01f01341bd824710ae23ec401800100e2064c8764627a02200022c7c04f21690326311804f201e032484f8ef1009e163c86680711016235c42f90971dba189c8638edf06f609f477250979de209ac445c7931dc903262c786430192222c76e90971dca013c321827d1dbe189c03880252112133485084688c4f189c311880b11ae217c12282dd05ca3bb484ec72720c5425e06490c49117439c1128ee7009e01ac84b40c9809e163c32186270c46433480a8071100a2034405880311fa226446b88fb0fe622a442f888b104e11dc29780c91dba091486f90008193439c86682671dbe436432186270e861e041b9824907363a3c0bd80c901d239b429387690696111c1dd458f8c46013c2c7900f8cf619e476e8ef1213e4334807458f809e3bac3258eef0c86188c2c78ee7213a203444c88a9216a3bc43a190eaa13b427400050eb8c462034405889911ae22a442f8477217e14bc29a90eb1db9163e02790cd092e148c038846b1fb2203401f8899115211dc297858f0bb2133c478c5b50c3922968628ee4905314ac1b18768800b013c29a84771142229447d88f1100620a400250e99cda40e60c08eb080ef19cc81c40758d321b62000c075000201da86fc7270e6a43a477650cf833a38fa374c7270cee1bda2a7cee90dd2153a84bc19300ea2034405889911ae22a443990cf04b2099c84b82dd1dbe400c34950cfa16a3bc433d839b1d1e14d423b866d1dda1c9c34c82490ded400e37f90ce8dd3194486f8ee504d63b743748025005242248668e6d1dce1334236852b21851ba633a8221009e43bc12282dd00e24054402880d100623f444c88fb11c222a48018ef10cf242fc31d87410c561ba477690f18e4e1bda877c04f10c2215c44c88fb1152200c23b807500e21594876d0cd1dcd437e02787ab1dce4334038880d1016200c44c88d711f622a442f90df1dba19d48018ef10cf2436c85f50df809e1eac77390cd00e2202c46b887311161944112867b21be0dcc1d8825904ce0b7476f831f0dfe400286fd0df21a9426684c86d4a1bf099c76f90ed21be05ac0bd81871d1e39b42a18e3ea1db099c76f839b1d1e05ec86f50eb8f020e6c74750e985ca3b7a873c26b1dc943963c88ef0a1c320cc41f50d383ba04aa862c7ab1dcd153e7758ee9009e43148668071101a202c44c88d71152217c2a78373218e3b748698ee507260e4477890871d1d434e0278ee9219a01c440688991152434c747908702f6202c46b885f0a9e0dcc8638edd11164382871c445077543867788ee906e6099c86f8edea1af435c1dd50cb8086432a86fc79f088e3bbc1dd86530e860d2c86ec5230ed1434e02790cd00e2202c46b885f0a9e0dcc8638edd10e6434c86ac7931de1431e1108675048d153e02790cd00e2202c46b8873101a2264454806b0a9e3a3c8438ef121aa3b7433a90b988ee1dd6297877e8a9f202c46b8873100623ec2a78ee5034a42e43ba90c6a173202c46b887310be434c2a18edd02ca088433a90b9003a091476f82dd05c6037c71b454fa1ba3bc433890030f1a3b74777865304ce3b7c86b867b044a099c76f825905ba0c7c37f854f0d25437633c85430f02436e3a190d98f3e3bba86bc4451d61032609f800d03d6022406480e51c6d435633d822504b2099c13582dd1dbe434477250d38cf60894135839b1dca096413382dd1dbe434638d90cf888e0c7a866c025005243323bacef10cea0884402880d101623f444c88d711c222a442f8477048e09143ba82dd0c561a5434b8eed0cee1bf2866ce6d0a4a1954865c49708d540a6110817b06f240a403a50c9831a3ac2862cee70f563b9486290c784d63b72862cee7218a427a85cc6790cea0884402880d101642e447e889911ae1cbc47088a910be3bb485f86970e8218aa862c679009e427403a880d1016226446b88a910be42fc3a190c38f3a3bba860c2e3048942fe1108675048e11dc1b9852f0f0142f616e80e4a17319d41108805101a202c47e889911ae2384454885f08ee091429782dd2171427e773804f1de242d445088fb1006427a85dc8a7214a091285cc7810c761d0437b862b0d2e3bb285bc2dd09b6150477650b58ce214cc23b50b3801e197c291846aa16323ec4018072a15f149409250ad8f363bba855c00f003242a629383630251429e3c78ef0a14b235c42f46f58c761bd2164c2c9099a02f22a0c67d0f0a)) (q (ReplayFast.packedGroup 6 0x19d400d800508f63ba434990db0dfe190434a86ed1dda1c9c8688eea818f0234023800508f63ba42428ee7219a42cc3158eef1cda031c332867b0cee19e476e8eed1de208843c68ee5111a222c76f40c7800a1214773808d1dd218ac73690cd008e031c446826b1dbe3b7433a853f1de2050474780631c6e1ac4306453f811a011c00284851dce3ba423d86550d26031c4468edf04d63b7433a857f001e11ac28b84690bbe42cc7778c97192614fc74780630a861d2c71b859503d6180484185c5011613046fa453f8cea088437f84b30c5639b48668c97192605bc45290c7048a0dcc1728eed0e4e3bac32587bb119237d426085c50a7e1dfa464c2af00da1adc40288ad91fa23b2452c62b1cda05bc86681428aff06942bf8e8e818f0234002847b090a3b9c8598eef0f3e3b92046c0051dd2031c0468ee7090a0a046c6408d911a023240dc8fb1035223613e8ee8811b3ba41408edf1dd2363402790cd0c5639b404686650cf619dc76e8eed0442222e17282450d63215c47d88031d6206040364141809e05bc0748140811b3b7c6c6808d034a3ba4002847b0caa09ac76e867504421a4c37f862b1cda43340278c9719263ac40c0806d1016235c42f88730c1a091471b82e51dda1c9c775844b06420abc6fa803f08d211ac2ef84c10a2e1ac40fc85c4910f405c18e47f381ca0b7418e474b834a437a358c6750442431c122837305ba057c221c01d01c90236774862b1cda3a3c0b7826b1dba19d4866804f00da023440590a50c1905061c2853920ea431a046c04f000a3ba423d86550d2609ac76e86751d1e15fc3158e6d01d205bc11086ff219a3254648806d100a2034405880311fa226446b88fb11da1fcc41188a910be21cc413800d218e09140448373070a0dfc1c182df05ca3bc477687271dd61ac401f8df5011a0abc190843f08860f3c1eb834b111e042c47f850f115a164c2978479028217ec26e46b19dd6325c649846908d612cc2ef85170a463bbc3df87bb0c9624dc35880230d2a1d2c07d457f9dd218ac736816f04d63b7411086ff0caa4334002847b078a3ac4036902b10163bc446b885f10e609141728eed0e4e3bac2258321055e37d401f846b0afe1dfa063c0c71149032611090f2818f3ba406480c704fe3632063cee9018e18ae32a888c818f031c76e8ee91dca433402d8e6d030e18ac33c8ef1028601da315c0c71dba221c7478ee9000a195477290cd0192016c23d86930e5e1cd47768eeb0d2e01b433a805b0442201440588fd11ae238442f8077218e3bc41b985430f021d043a1862b0c963bba443cee91dca433402d910d02f6050e42b88fb100601b2064c0c7019236340a181a3000a11ec01c80868287001423d80c71dba016c7728edf1d1e443442b88fb110e0de40648d8d221239b40b8908f1dde0d5486b40c980d60a0a063cee902863b9c063804f0191050e0028ee9090a0322063cee904ce3b7c77280c70286222c778488d8a4a432a12cc909111a0f5a0a1cee90cf6001423d854307361e04318826d0d263634866814300da05ac0c385930a4a39b20a1c67b044a0e6c12c82dd1016235c4399002819309b46c640c79dbe3ba41368e8f1dd219ec1128ee51b1a43340bd8655200201b4402880b100623f446b88fb104621cc41380c7219603241b9825905ba400a064ce8f1cda03a47728d8d02f6001423d81430a5e06bc2c940c78a1e14942918e6d1dde03a484a40078ca64362002c0c91dd2031c1408ee90192031c6c68a911dba19d48488005000e2322350c6a10ded001e0318e37008e183442b88fb100601c486680071dcd232613e8ede8c1b088486040059b1a3a3c8468a911d1e3b740638047217e19d4773853508ee228447d88c910063634002806f070a00a47788e6d0c1a3ac285fcd8d219a011c039880d1016226446b88a910be42fa861c7430ef542fe0238e8f210e3bc433c8a911dba19d48488221018e09f412290bf1dbe0b7431d82e51dda1bdc348897aa12305ac5488edd0cea36340638047212206940a7819d1dce39b4014806f101a226445484772202430a848c16b15223b7433a8d8d018e011c74790911dce14d423b88a111f6232475881b121ca1836773860d0af21e742878eef0ca60d8c3c1509182d643340378e8f101a226445490871de219d423b852f078a1dfa548c26b018f031c77290c500f2018402e805f1d1e3b9425190911dba3b9474783791c6e2a7c13f8edf05c643d4548500f8a6a43ea063cd8d201e22947728047018e019c0318edd1c6e4334864867520f601cc16e82e305da20344058edf1dda226446b872f0cee22a442f847700ee431c2978ef106e61bdc31d8780818f433477280471d1e442c0638edca21705ec88740c79dca3a3c0bd90cd008e003c00c80651c6e3ac40f6806f100e031c47b88490a4a04940e58449042d43b632890b78d321c9c36c49358cda136c23a40c7808e2014406880311fa226447d87f31152209c8438ef1092e39b407480651c6e19ec023893521da00343a1824f04961e04548852f018e0502807c0472216019c0318151029e3b747728d8d1c6e403c77390a11de219d4110816b00022034405889911ae22a442f9035216e0912807c675044205ac866907b00e60b7417182ed101a202c76f8eed1132235c80786770e5e22a442f8ef10dea) (ReplayFast.packedGroup 6 0x2c4a81cc679218540d650e813d14d140ae50083b5144d408e2f381e2a03314d451d500f908e169a801c60103f94006074802d01161fd27f3c52b0df53f8e256809a898302542608fdc9faf19a423a464b80a6192a7cac66b048913c6334872308ea22cc2784f7b80a60b8c122908101a93d6664b82f31c6d3c6e32886929de323f464b4eef8cb611a2776cedf0cea3bae17188fc9dd33e643bd490392063fc2773c6011edd3b9633b8fbc921317740f148ff81a6420412248fd9152218412248fb8ce6408a1b8c05906e123e6029908291ef013483d48f5838641aa46ec22320b9235e0e18f7a8aff19142bf46f58cfa1bd229fc66d0a7d235602d900e8227011408948d38f6e3d62467c1ab21512336024864a916b0134306454f80b6153a44fc05b221922663c48f1a8f7b087c7eb4167831a059a3d7c7b31fcd075e32a9000837b06f40eb41f3837e07ca210c7af0f7908be10f822e845b087c1164233843e08ca0ecc1bd03b1076e0de81da83ab06f40ea43ab875610820fac1bf03e907c60df81f083df06fc0f742438442090a122c22104891f2e3d887ca811f227c0474847913e211a41dc89f1075224646e889081df2374077480f91ba203a43ac89910e9212e44c884a901b226440648a791ae229a40cc8d710311fde47a87f6915723d4455481191f2204243dc8f910f5223e47f888e902723fc40948939212224a43fc90910fd225647b88b4909323dc424481591fa20523f7c8fb0fdd169e46a85a6912723342d3489191a6169a447c8cf0b4d0f5e44a83d6904322441eb481f91260f5a409c88f07ad03be41080ee9023207c077408f9026023a407c811011d1fde407808e801b1fdc00647ef8fde003276fc67500b63b7626a84749d63070c87b493580aa24d2747c1ab215539b62bd90729c6f016c863458f890a163a6fac22520bd36361119066846319341184c9780b640d222cc7b308b132562fd8fe2992710d47ca4839838620e207dc1c701f51d363da874c853f089c14f41e1838607820f1c1c303c507a60e181e8847f088c11f46a58f6e1a923e1c7b30f851f063d987c08f7f1ecc3df434984520d220fec1c503f907ee0e281fa8f8f1ecc3e34097844e025a648c9eb13de11bc4f34b31899211a2551c3eb07ca0e7a54fc5010a8d2a460a2802285b71bfc37942d585aa0f7416d41b381fa06ca479c5a707ae23cc46942bb8cb60aea479c8dd112923b615080a490c3226443048a58b56151a002c0050f4e3b9c00290ad211e2292475d0190d11238647488d18e421a22464c01d01bd230e00880de9173428c34446df8bce1b7a450d0b1114122966c68005090e0b0244ec8db111b23fc45c4857913a1132160c2c110ae3b9a1c9c68107263f12439cfed0b8a202e07c850c8deb1bd43bd45298a52419234ac7070d11091e11082468c4f088433590e68583001416086270a86429a313ce8f1b1a0b04297908d0c4d025e34e80968c4f00143348d8d009e189c23b42c18d2a0b0443983950efd14fe110893505da42ea160c2c11dbe21cc1318edd1d1e36348468e8f101621cc6c6804f000a01cc014853e9017001440588d710be41e41b9877e911719f4831439b80ce08941cd8aa290e700143d48ee485830b0442bc7a7000920a6014818900e5209e29a84769047088484d47818b4e230c47c88d08c9719ac30642c185823b9a2efc02900e114fe73690ad0e86197c41442c186220014342828d0a7e3a3c0d2828700ce08946c68c97192619a4243804f0c960b042ef852f0afa11dc45088fb100640e473680f10086030c01180712112077c04a853c8bbf0b041c881a500ce1e02160c64b009e001424386690722069403385df08ee14bc0b28163003a004c07380f101ee07ac736802900e62014406880711fa226447b882311d6212475882c10b221814225821a8583001464b8c930a1e148c22d810902163bbc0e581cd0696191c6fa83cf0d12030421b871708163bac16083f48c97013c00284870cd20e440d28067044a324c32588270a5e11dc45088fb100640e473680f100e2009429284670046165c06185d90dbd209e0d2878182ca03c4874464b809e00142438669072206940338c971926177c54f84770a5e1dcc32585950b2605940b18ef10bae004c07c86010d021e042e2863121fa1304234453f9b1a423429f46959de21e3c002453f8a7e11ec6c6804b06220014342828d050e19a42ef908708ee3bc4297868107261a52358c80d20aa1a2229fcd8d06220014342828d050e14fc1b986b08e97415440646ed8ee22ab2358c04b000a19a424385df210e11dc778852f0d021a567e290ac8c9706ac29285928bbf001424386268aff1c5c344453f8afe39b407480290096001433484870a7e01cc1e583cd078a201440688031d622d1c59888fd113223ec41188a9104e421c23b813f1de214bc10286811f8a04243aa8eee8aff06ac29fc04b000a121c54f83931de2189c843451b90160c7446b8872818f146c2e2408d80ae41da002cee9018e3634140808d018e36340308edd0cea017471b805f1d1e011c7748ee5221a218444c88a9000a19dc33c8eed1de2136c003c53908f1001600380051dbd001e0638d8d04fe3ba2002cee521aa3ba4003808d018e3634023805f1d1e018476e910d10ae23ec4368861113223cc02e8e3705c6))) (q (q (ReplayFast.packedGroup 6 0x18c82850e5801a36dc86fc18d1dad1eae3d58f469de30b7477850db8bb622fa86cc85f074a01c286ac071218f409c12250c19eaa00346db909b8cda42462699014a11b060476b48a18cda013c01384d3114211d27fbc00d1b6e11ec240908c81ab012406a4a3b801a36dc251c1751dad03564508934801b0354794800d0cd2128a006c0d51e520034251c2811e9900362518033001a035479490c11e2628ec7fb801700c201747828e4f0c96216437c8fc711c623f479d849f04ea3be42648467017a14941508e8300621ef2468c8e311a13fde2518033001a035479481ad010e126400644a381aa3ca48608f131c3e128c7548275050209a477c8f4d1e0a0aac017866b00ae1ef442686f90c1a393c02e8ff708f6426a7fbc0d51e5209a478290c11e26128c754805705023d3433582751df2387c01782ab0f7a213437c860d1c9e017412282dd001a06b47f4c8c3010d128e70f80d51e5243047898275050209a477c8f4d1e0a192433590ab109a3f1c37c88e50c96393c2518f3b11fb1c8c23f86888947003424f909081ab003486684a301aa3aa41aac03909cd035609790c11e26035470f90cd075209e41368ef905aa3c141d182ab06f2272a06ac0d5001a433425183a9006609b4782827909ce3aa41d18379211e195431590091eae3a0c1b6858906aa05c454a44e783463fda06ad0cd11fa3cec00684a309ce393c26a90c11e26431c1368f0500a60b8c306885b10be207445380d50b2a14bc23c44e7801a433425190c721823c4c02e84e7006609b404391091dae09e4782816b03463a0c2228ef91d520d441bc8eeb1fd20eea273c05d09cd29f60e68a7c89cf430447e8f3b001a433425190d504f23c4c70f8ef905aa0aac4e784e713b1435600690cd0946442474183a9211e3d5c13c835506da280247ed0d51e0a003486684a321823c4c3cf8f570ca623f41728f5521af19dc396869291fb430478990cd001a128c3cf8f570ca623f486a8f0500b63b5c22290c7019123f637f870f11fa1a4a06ac00d0346035286ac26d219922e645c8474a19301740489094a18f431c3348f4ca18f19d41368f04a15700bc1558ff8a1530d44119509180b6017c00681a321823c4c0438011004a00dc0198ef91c3e0aac7fc909110993bae02b8379048d28ee0068647211e3d5a47ec6771ea9214e8548f46904b3f1c472868889e31354278400d807200320d0c1cd131d00367a3800d104a06822a6c1cd212a024470f41a18a9a3d3442981a10f563ca2411c6751045214e02f849b010d153677c80392156068432484830cd2017c8608f13010e09a4782805b092a3cec3918eed0a9a1a22412c8251e8d153672788e31ffa41d4297847680a3132479d400d9d521534727800d1c3e3d1c4298a3b0a6a014401990c11e260b8c33a88fd1e9a3bac2b6908d9e76195459848fd8cea120c47e847690a73aa429a8e4f00a24304789847b10a63d34334847711522184846860d1e0942364298f4d04d242aa429cea91c9e12848638f3a8a9b003470f8ea91e8e15344298a3b9e0a09a413690c890a711ec02b809100ba14d433a847711522184846454d9e8e3aa43d58f2905023d342a68483203115b629a847d08ed00367548f47001a393c51d856d104b09d413c90c88adb017404e90c11e263be416a802f0556273c01c808702d643547948281034e3d3476b8e830f7a07342b680e910a6209408450d582d600e486a8fe70f4a3d5a86ac3a91df23a0c0748351139208b41b688530cbe2094235850f021541ee01b82d4947700347278f47010a11ec02e8ea921823c4c51d8f0520f63ca413a82811df23d3401782ab0f7a426c42650d18e463cea83dc3a902fe0de41d18976947702748608f1304d2097c7948ef905aa05fc0d9c2ab12e1003600680851d523d1c2a68535130605e476b400d801a06ca2adca3b12f604cc4da41b39e8e15340d98a3b0aca25ea0d9cea9090641ec7a682811e5100368608f13018a3aa47a3800d1d06069c76b8f29088a07b40d98457136506ce0fd81fd200610dc3018a23145a156c515400da1823c4c0458ea900a203a401681b31dae073413a8ef9043e0aac05288170019035675480d51dad43363d48f4ca1973f1c1d78232a19342ac7a650c7825e154c26a85350a9a2952862c82510a5430e3d38f46a18309fc7a6827b217f1ea479450bb8f463d5a858c7ad1e8d42b617c9050a1571eb479450a98f423d5a1a7c80510063f1c37c82331ff2091412383ff069e0a3c2138813214f22041c450a5809a20a283ac6f9212a38dc00e9074a13719d402d82210df23ff484a8e3708ee022409c87eea12f19d402d82e509a63bc284ac67500b6424637c908da12e0912290c3030cfe3eea063c521018d42260748171027d209e02c88268d3b0f0c22740938d3a024a841c055126a0b9c87c507b8a6a41ea840c0f11c8141ce14d86409dd341cc23a429f8a5611b2049c093053d035602880d4916719f477440d583da0352276cc97116613b283dc17f130523ce29a8a5483a307440e988f2a0f3176c3df438d871a0592313c0570c4d3bb60298eec826f04dc3fa50778d32424a83ac37302c941ce45984eea0d704d423b506787b20e9a832c03920bf1954234505d839a2a0a47fc2e311fd41562068f5c9eb310dc0fd4b2986f23d62589cb29027a) (ReplayFast.packedGroup 6 0x1b440288071f8e21c487a8f570ca60e641a583511d0603c476b844506360aac3508e1e91c30fd41a4c74706911a8601d852b004611b4057812a873300346db802b009201b44028fc721ea3d5c32988031ffa08cc11686230556387c8488f3b05fb1a4c0068db7009211ec76e410980163d340b590b11c9e044c33f8109221600346db8049005601b440288031f8e3ff411986230c861a4c249847b226504261cb83992162044c33f8d3b1a6e04241fa82fd0d4104260a383dd0696002c7a6826b1e52019c112865504c23be41a983511eae3a0c021852b0212008c7f1846c821300ec86940cf807e119a005c00d1b6e43dc7898e4f090e19a40058f47019e00ac0138ef91c3e09748a08f290992434477440cf8cd200346db84871c9e405426a8f3b0922033c32186490c8e3be48958f56819f00346db84870cd2393c02490f71e2601c41d288e0801700346db84870cd2393c02490f71e2644644018ffd104e3aa4033847509aa3cec23b852f103620147e381130cfe1eb4794825d07223be47dd90cf043e00ac3de913f05ba3a0c1508e1f0312155c01f84c90212039c00580cf03d605a2858c00d1b6e393c87b8f1300921bfc89d91351df2097479490b11dd300346db8049226a3be402286630cd2121c8a084b3217611ac2488f3b09aa3ba285dc523217545060068db71f9244f424885251e763a0c26a8029202904267e587f5021202240e580c0a23300346db8071000200ac0c991191df144fe32490aaa27b198c022846ca2771bfc0068db700923d34348868f04c209ac77c8f290056111c8738805100e3f1c43890f506423d5c1558e1f007e11ac29187aaa273112c76b513790e20c7289ac669090e00ac3249126a1ef43dc1338f4ca2673b7479d5123805601c287bc263217d3d561d288e9022600346db84870cd21a243d686ff1e8e1bdc29386958c7618bc3b441138d2a00346db804f001a36dc0898e1f224623a41d2913091871924333870b104a42aa34acf552246230c7a690f71df2192434a512f804e44b60248070a22b03c41af8128a1ef3d544618f4d0e0e44bc7a39115074a23a489181131c3e3d544618f4d0cce00346db912d21ed44be88a88030df23d544618f4d001a36dc8998f05009a208c897513391863d343d69118a22b00346db804f224600346db8113222944c60138070a1ef43dc79d512f9e261eb41378f28a25b448c7aa88c31e9a199c34486430c8e3d5c248912b8a4644a6022846a8947128c0394709804e199c38491278d6201c2892c00d090e36da891c00d1b6e230c2438f4c8227230c7a6800d1b6e121c08950c5a18a08ca88fc3a50001446e00680711b6d4236006908d1b6d446612e8f28a1833ca40c98000822700fc089473da11a01ca089c00d1b6e013c7aa88c31e9a199c0898e4f0a7e136c78290151eaa393c26d88c31e9a00346db802b22323be479d870914b2096c39e41139eaa230c7a68667001a36dc0488ed721823cec88d911f005600a477c8e830cc6132459890450922044c7a38063104e3aa288fc00d1b6e013c4618f4d1dae430479d911f1d06060403988051f8e1324822904f0542105c3de8f5d1df2178c331846ca23f3b5c88d90c11e76024488f91231e8e12447f35123801a36dc0278f5511863d34333818f104e01cc754880300c603c484a8f05044a008a88fc8c31e9a43047ab911f22431e847a3511f9e761324248911d8a4a3f8234ac6670d29446e8608f3b001a36dc0278f5511863d3433388a9114e2034474911900e606340ba8181031e3ca47548e831e8e03c44678f570c8e1a5288cc8c31e9a00346db802b00523be4741866309922cc4236849110a714ac42950c1801a36dc0278f5511863d34333870909a622e486084750c86191c01488a31eae3a0c44a852b09de12cc236511784de439479448b98cce1c2426988b8a12319542498b309187230c7898f55001a36dc02790911fee121470f8f47004e18ac7419117100a200c7e386f910463c141308ef9055608b41a89110a22f18ac741800d1b6e387c013908d00d942467aa866d001a36dc02788c31e2619548488f0505ca425c1228f3b10be124c1d28b31222b01c40138e1ea1233d54336800d1b6e013c46182611df2445401590911e75445632a84931662387c789800d1b6e3be40158071100a3f1c15590ab045a193c1358f571e520d44741911380863f9a598c03f166144461358f28a21f193c855510d801a36dc245862b1e8d442e1308ef8a2030aac05450fb801a36dc01582771df143d61a99100a1cf00346db806d0326061c7a3862b1d05230e7aa90f521ce387c139827d04ce3be47948f050cde43ec4618e4f01160bb4122885b103a136c06948c388f600346db802721ea12147a386550c563a0c1a8818700da20144018fc70df208cc1228eeb0c9e0b747548f5700c6148c461846aa1f7099c782800d1b6e439c70f802721ea43ec79d87391eaa19bc0068db700e2200c37c8ffd048a11d437386eb14ed44063278232a1fb43a403950fb801a36dc8738e1f1eaa43e633690f7804e424287ac00d1b6e01341338f04a1e7018c84a50c5a18a042a874c18f1dad439e13e8f2921ca3d541338f050cde00346db804d04e63be413e8f2921d2091477582dd05da3aa48738e4ea1d300346db802b02853fde01f8ff6a1cf)) (q (ReplayFast.packedGroup 6 0x3c4c04781d10155023e255808f101e22c42d383d709ba181c220821a83ef3b5c0058f4d0cd200346db8487103a3be488d88031ffa11dc2978ea90df20ba47828e3706e63e5416e82b903d6018c4028815100e21241d288e901da07dc79490cf1d0609bc78982c31c3e0cf40488fce867b0cf475442c3839a02aa15cc063088605a2055c00d1b6e3d342438669103a3be410b8219062e0c4c34480ab0c8e15742598f571e8e148c89e41f78df23c1471b83730016018c0068f4d103a3be40898d3b1a6e0ea43d1828b1eae42b43308e1f067a05a40f581f71dae1a84741804106ca08fc15c82c311c11a860e683b1042d0cf60058063003a4252174c00b00c6207477c800d1b6e3d34243911b10061be43348ffd08ee03b44048889100e2124402881502261484181825b04ba3c4c79482e91d06207477c8f4d0f463d5c33083730016018c76b844507760d2c19e8445039a085c0f580e500220224476823e85d3207477c8f4d04ba3ca43d18f570cc2096c0058063044601041b280f1047e1a84295829505ae105c09540ed8a5e207477c800d1b6e28ec7aa8ea901da097417440ed903a3be400691171e0a0a2c71b8373219e03b27aac00d1b6e05ec09a8f291c6e09747824a3b801601940318f051d5204d471b481d9e9a002c06281130dc200346db8d351a7208ac015804f090e20740328f05050e0c447278a3b00e5393e324802b100a200c7e386f90f7a08cc7ca83ff051e204251dc00b00c628ec754481d801a36dc7a684870cd2013c0058e4f1c3e3f9c7aa8f05103a213442a86f91ffa0e9471b8477000214bc0b5813520ea3aa27aac00d1b6e013c2438fe71e26002c089867f0606098c7948f5521be00027aac00d1b6e192401588051f8e08cc87a8feb06963d5c7aa8e829fcf00ac80d913e9c9f0034115800b02260244856828711470c0c06f4863801a43f46db4821809a01c240ecf4d001a36dc01587bd054a0ac432482330226002c06286e11a6a34e402690d9102319ac0268f95048e0cec21384ed85de21a440f44d9807602f219ed0511c3d074e0c7821b043a07d40e9900e85d7002c0068db70122039476b81eb031e086a174d0df1e5103b68468e8281a3198c2488b30819721dc1ac40518c761da2005c0cb00163c140068db71c9e012469a8d3901da387c19e8f470c5614947a680d11df200ac174807108f612340288fe085d31924015866b009220144018fc70df21ef411988cd1f2a091c19d83ff05d20bac12c8863056d03460058f050196010c19e8f470c563d34335852501da387c0068db71c9e0124331913d08d612cc264847b1e763b7c26a88a311524054276881d101a000c068800104163b5a19ec0ed1c3e032c26c8f4d21223cec886833c89b300346db848f067b0cf40068db721d2000219ec33d10063ff40768e1f0196002c7828e4f21223cec8868ede81db032c02180ed1e9a13647f38f57224203b47a680cb008613647f38f570c8e002c782866b001a36dc727808b004e0124089852508d6119c316862f0cc612cc77c8811100a21640388245116a123416e8f131e761cc437b4811801a36dc01388151f8e029c87a823303963ca41a581ab024d13660058f05001a36dc727847b225e200c7fe84d91e8e124476f8f3a89b303b419ec7a71e9903b6727800d1b6e009c065800b1e0a18ac7a38675090a03b42498f3b05fb135480a40ed819618ac7a3800d1b6e12140058f050cea1954727808b004e010c07e8221009234d469c8469096644bc4028803102a1fd437c8ffd0152029c1228e37104e11dc20182e905d60cf429888111041032e741800d1b6e032c794818700163c140148e4f009203b479d806d10061be426c860d1e260bf4866828885fb00346db80290092061c03690c310063ff44028fc7022619dc1398ef906a208cc32182fc89b3002c33a8f0481db13647898e8301da00346db80cb1e52061c0148e4f009201b487390cd1df1439e4028fc702263fac7a6867720dd433613990cca187044c39790cca1630d4411644d99d0600346db80cb1e52061c0058f050052393c024806d10061be408440ed82261cc43968f1321ce3d32065ce8321623d34861855321623d340058f050cd600346db83a9005208847278049224a01c440186f91f2a091c17580ca81d7198c89440cb8052012403888031ffa201480a847709b2032c3fa80e901da03ac1c488850a75439e0058f05001a36dc0148e4f21a70124325885f074a43462438070a16300346db802900163c147278049022619dc33a827d1e26183442f83a500e23ba62408f3b1dbb1cb483741098cea1832005c00b1e9a042488843998c9e0d5c03681b3909e08ca084c00b1e9a42c40068db71c9e43dc78981130cfe3ba477c81091d5205ec76e4109801a36dc86f806700163d340068db721ee3c4c7748ef90056393c02490e7100a3f1c87a8f570ca6042485881130cfe08941cc834b06a23a0c07886a11c3e0b540d950bb8c063dba774c00b04c23d32084c00b1e9a42c472790f71e26044c33f816b02123aa41358f2922163b760068db70caa0124015839906a2439c1a98e8310063d5c315852b00863ff47a3846b08f6124c79d853509aa11ca084c16b00163d34858800d1b6e393c87b8f13022619fc112804900ce09ac79481091f76098416e8ef90056) (ReplayFast.packedGroup 6 0x115451b84df086a10cc25489e714223df4375813105d1169e7df84dc8a9b10cc22a414d8c020532251c7b10eee0cec25142e985d2137229bc1010379148687081bc89db113c1f282d289a304847ae44c18f9a2e1a255c8911221128e44b87ca888710d422a4441886a0c321ddc5190b890eae2ee9054870716cc30d42eb8bfe0baa1bfc3ff0b96028c1a6c10703b50cf62eb861a85bf0b7c0ed42eb8af6186a174cfbf03e90b8625c82df915620da165c8c512210b0e25885c4857b240445584b8855320cc41642a388660ef47b142918a4e1d9a10dc249060d08662ee8fa6842f2c345c580a3159d077e2ee81e6827f10cc1e18452826f013c02d80591aed044e02684850cea01cc8088476821f25fc4b980cd12dd02ae024806c811f213c000400d807604ac0e181df0b89002e047800b0cea3c14133826b1e2604fc089400b857a086c10b8219001602ac04780c5001a36dc69a8d39021e3aa409b8f1301da044c1358f05094607de10f880510063f1c37c8ffd1ff238dc23a847705520a8c1c1837f0272207c3fa84ab0fed044e005800d1b6e02ac10d8219057a085c75481371e2603b470f80910456044c14181af80ca228a09bc08f04ce09f409b8f051e52200c37c889e821f0af410b82190226002c055808f018a1b8469a8d3900c6043c40288031f8e1be47fc8233027e0ffc789826704fa42b47828f291c3e38dc122834d054a0ddc276413f8226002c09f810f10061be40fb82911d06018c15e821b042e0864055808f001a36dc69d8d3701da387c04880e503f200ec32a84c1035d0af61488e83042e04fc32791131ead043e10d810e826f086c10c808f04fa04dc794410f8432043a148c217043202ac047800d1b6e34d469c821b057a3ca41358f050cea0b0c148834f0e790a46148813f0226023c33b86430d250b0e1488113027e023c10d8219015619dc0068db702de0b0a148c2cb0226002c04782bd1e5209ac782867504fa3c4c10d8217043e086405580c5001a36dc69a8d390dfe1cb479d8071202a03244028803100e134416f82e10df221c471b832105560aa414880e906fe1fd43fb881e85230ba47a3813f011e0af4794826b1e0a19d410d80ab043200346db807110063ff423b852f042e34d469c8ea9069e069432782910b250ba6005808f057a3ca413e8f13042e0b2c0068db702261cb479d86ff043602ac10c8071100e21c419082ab1c3e21244018ffd04d63c1433a80c905ba209c3048ea900c60baa165c08f057a3ca413e91391e250b0e03988030df207dc37b862f0d250af610d821704560864089800b027e02ac0478677001a36dc1a8818700e620144048fc7111243d41198f570c860af446f808f02261cbc2238f12857b0ea433b83bb06e60744349872f0505086e089808f0cee00347748db6842f044c0478677001a36dc774808f1df209dc794800d1b6e086c741818700160984782867504e63c4c10c80ab223623dc401880705ba1be47fe88491c6e227c23b83731d5214bc15c806303d63b5c222854d042d086e020800b027e023c1308f050cea09dc7948657043202ac0068db71a7634dc315846b1e8e12140c9911b11aa23dc4018ea905ba1be47fe806301e238dc23b8fcf06e614bc04c82b903f214a210cc00b011e00346db8025005600a401390fb1df23a0c70f8f290446098431580911fee3c147a388d51d52073e0318f70835f14a4235413f811e125c7a3847b015604fc431808f092e3d1c23d800d1b6e43ec860413f811e002c0068db710061be409f802b0052009c87d8ef91d06387c794826101223c1444f8ea900c603c47e7413f811e200c37c81f7100e21247fe88051f8e124c79d84971e8e11ec055800b001a36dc69a8d39027e3c4c0d78f2904d609dc7828ef90cea38dc64b856d048a11dc1b985f309a23aa4297853100c60ae486781eb1d063b5c0c4860b0436086418981cf045a223c44083aa83ef02ac005811305ba0c0c78281d38cea09120d7c08f092e1eaa09fc8071092200c7fe86f9011e124c79d84971e8e11ec055800b018a044c0068db71a6a34e4133827d1e0a3ca433a889f1c6e325c23b8ea906ee17cc268853100c642b470f8ed70c160ec40e94137815600346db90e500e5043e055911a81db406c85540ab801a013c6db408f801a36dc027881d1df23d340068db7011e009401480271d06387c33180ab01da043c235913d03561324252410f903a3be43318f4d015603b41af80e7227903b629288528157207477c86631e9a002c089800d1a7634dc79487a31eae0d94295823f227a0b14073828b00ca02aa073c23f016e049a055c0910cc6088c01180f3021e08fc16582bd07ea0c1406f408f801a36dc7a684870cd2207477c800b0226446c4028803100e1be47fe90eb10e211dc07681f7025e209c7a3808f1f2a3c14032830304b609740e88f131e520dcc3d18f570cc202ac0d78ed700820d94222823f05420c6a055c00b026e07ac844813f1d06039c0554137926603945428089026d0a462918f5683a3019429040ab8a4e3f02047c81d1df23d3476b808f1e0a097485f408f9e9a19a40068db7090e207477c911b10063ff423b81f70a6e1be407684750be60e9447488071092201440a800b018a044c3708d351a72088471b889f084e0dfc09e81391e521fbc13784ab0522)))) (q (q (q (ReplayFast.packedGroup 6 0x3442547c3df0a46119422c876688c3013c24281890b1e11dc5478d37078a14bc87f445f80722f040228c9d004a118422f8af1100a200c7e38ffd1ff208b489f864f0696347469884971a22163c3b487431a6d2bc623d912a83431cb427d4109811602a2004c3df07e20b5c87d80090072042415781c300862e7c0d08ba6821300e45cd40a58cd21a22004c00915e243ec0128fa317a21ac45f98677014a12042428be717da1cb40eb40a5804a1ac45f9804f00e220144018fc70df20294130810917b902965ed864d21ee3fe45ed4009a1f6009400480a50d621fc67d18c1c8d63013c38b8645090e19a489340a5809e0abc012808b0d6201140218c9b1876087c118884d10a221543f78817074a029407f806c8d631c5c32284870cd21ac48974009855e2bc487d802507be0fc416b85c3038616c41f687f10456087c32690ab109a21541d280092236133c02780ed00da1204682804306de30e41ab8ac115de028407f87eea237446457840098c9a42ac4288871102e23bc1578025223602a400480ed08f6194c33b82af0d261bfc35b87e1064133d6240848519e9446e32680250086446c25a84b30c9a42ac42a83a51fb2148c88c8c3919ea06242428000a23711ec02780ec8fe32bc40e381c91f9e0abc3f891198cee3b723f8c3df07e20b5c2e185b1099e001425a89d08e831d043f850179f8e21ba578c3f107ce2bc4620cfa306192bc687d910b21ee3104382911915e22ea488d90171915446e885911915e22ea487d8c410e0a43dc01291251f76446c1358c8f2252201c4388321088a31b2895c04f00e144a60129129009e01b2894c1872251446e0128ba9051a326c1c88c490096446c036816f2253010c617511b8cce191438283a511d2446a892c6650cf6326c0278645090e449a602c74b00e12bc657890fb2216310487b870504622144438911721ee43ec02181c9038a03941ef83f105ae070c602898f039a3022578d11907be0fc416b90fb2216310487b85b10b72170c2df88d3004a2f6c5cd864d1ff2213437c8af117ba4486026882295e31a5c3828bdb0c9a00947fc8fc711ca213410f801507be0fb48908bf30cf609ac5f1866d0fe21d0432086530d1e2ff41b4835315e14486333911b890e1a2288cc03921f5445e173831c9883327c5fc8025046221541d2803900862f1462085c30b7216c42df81c9038a445c05580e51845445e0c08c7ea02f0b94337804d063a405c12250f7a22e43dc5fb511785560abc64e5111a2220b9c1718cb8a223170c2dc85b10b7e30341728c22a21b039460850fb87be0fc416b81c70392071487d8cd117be442c64682b5004608944a18ca50462213433a805b0df2091416e80e5129e0334608510b838e07247e750fba1f6071c0e4910b055a0abc5ed82230045442e1ef83f105ae071c0e490fd9236008a87dc1c703922fdc0118223193a0aac1ef83f105ae246a87bc2ad17b543ae7d18bd083df04cc0f747af8bc210543d746c58146076235dc6bb0d8a1902874c227044a0c1a873cfa100763f020adc213042a25b20abc15702b6008a289c3650a25439636186b90c811d7e3ad875f0c81057621d860302ba07fa86fc6370c5a1da2866c32b219901d63948074a19b092418545d18d3612c2210c4ff0ab2145215ec5d1057a10827e0c5e91f8142fe1fd8313217d430e2f4841b0f8536de2f48db68a27198411f41178bd2045a187c5a50a250c2e18783e50615430608c8eb0a17f0a3c15b42e985d242b68078a22a11b09241d150898bba1872807c7d914852a8e1248aa3061134ee3b78d3a9fef17747bf4117822e3f0620d8f5c96c3106c7d084cb08b1218e4318b608c3317fc2c1861896c32d7c3e68b6085d30ba47b4cf4d1ed13e9e3a9875516f922c619d88b09f2721fc43b4f738dd63dcc3e54f71886a0c227b4c3cd08ae0cd451f4f63886a3e4a7abc40f027d392e20788be920b17f421887771c9520ee20483c908a50dfe201837f0eae20ec482842080a3196402886d89eab033471c42e985d23d363ea8a429e8f1f745c44f3b8722019c7dc486b8812114a174c9b505d221aa794c7cd1555392e09e87cb1ed207d2174c97b136a3ca451f82e91c8f290469ac7cd14850ba62068ea913ce177451b80cd01c23d743e188bf1a6a290c36487370e661ca43758a351c960ba43d386131c8d3ca651e820b12f53c4e3fe82ee90d725ec10189988ffb211443541db88421ff40ed42eb8bae0baa782c24906113be620684529dd30cd422b4ed786521152754c435065a1152741c5690a29387e26f8d3888431abc2e884209b6f106c45f4d778836079269dc4ff0aae14ea69cc5ff0c3934d630e861f0bfe149c2c94b8b84aa416a5a8c6c70d7a190234ec4330d392c363e68ade950b0f042274a3b865e115a499c3c908ad195e20c8656920319ec34948ed8b6a133a45ec65b08d51ffe3ff88bc91c3176c3e148c58bba20e47ae803b015a043401148b1885217dc09e877303ea0e24451c8831081225e32f8468912317747ae48638fc22902429cb5d0fba2d7a424c7d516c1207e41d88bc903b17ec06681f48887102c1928442901f14042a447f78f9a29023fac77116a11eae2ff85830c351cf625484dc8e5f13ec30f46a18ea21d4c59d46578bb6181e36588be8be72f2c0ba8c6485d3290c2fe84310c3a) (ReplayFast.packedGroup 6 0x43b4349845d00461c944a94bdb8ca22f6a3f9c4810fe52f6e3938ff08fe70a9405080a50fe21fcc5ed4c4189a62fe25edc1c7039231047e78bda9883013c0048651054a0fc41ef822b00560b440388803100e3ff444a8c4117f21c9c8768c3b17ba3b7c87547f38fe632341ef83f104560b444e883df07e208ac16881c7039243f41ef83f104560b4422e89ce991b0a9405080a50fe200241f883df22160b4461ac04f004e194487c8071193e200c39390ed1ffa30d2620c71109a613ba3f9c7f310063ff415282ab0542028400480a50fe2194487c910b193e1c9c8768c359876322c76f8c34987719dc0e381c9044a008c22e86928fe7013c89847f1838e07245f987f105563f3c64d47f197e62ef467c87f3009e12040138071100a205408487f08fe7013c2408027038e07240e28fcf19360aac03880ed100e188c438901509aa13943f98c1c95df1f345834ac19872061c66f4143809a050c41140a1a16e0fc41f38c4101411b660e381c300820d7c0d581228143029436c8bbd216e348487d8225054a2fcc00483f1038e0f7c0e481c50cb63f3c263802305a2010c05080ff1a1a121446180e5183903fe2488c8c814330ec64d82ab043e013c01383df03860fb4692836f0c9e0d5c1cc90ab15de2b0407f884d01421fba87dc6d9038e07247e78286a0272f7465c88c318191b661ef83f120261b640044319863243ec4e68315145d43ee189831713b50c664e3831913e543463f389f286330c644f246d98e66194426386d90c6a41ba7f7cfef015142de00490b712d542f6015802717b51bce39486f28a270104289475f8ebe1f0a85bc3f107be404e88582d0972f013c809858e960b3e8c18340a580120fc40e383df03922c140528fcf05a225aa052c0a5172e11fc5db4b97890e0292582c1c703923f3c05282a5039207142438b9b178a2ea438582ab227e21444389117063a42f45ce40a5838e07247e780a492d7196c4b540a5854a1c845cb80a50f4e002458280270cd2013c578807119320e9447486890c86191c6508d3f8922131c646c52308c92e5e15280a5191a2f9c3918b96991b071c0e48fcf054a02940138669009e40547f3800509aa30d67d18c0a813f027c3f74b97838e07247e78b0597b62bc602791349187022c26d9082814b2e6c152800907e2071c1ef81c91f9e0b445d482ab0c9244fc4618fc7178a239434c8af10dfe0292578c65b038e072436c84c7176e1c8c582895308ba008a3b5c0430ed525ae263807492d325a433f867d197d25a669f86811971258e027847692a30d9409548a18d3240b23c1ccc70c13196c15842a5854a18243d38ccc854b182466682a50f0600e42438bae8f070a9401c8609199a0a944508951004a33245d7804f0f0601c2450c649008a32323c1c8051f8e1e3c66d88a1004a01140218c8d186a08cc1a583570f063352450cfc7004a011464688a10465254632d8008854b332400482a50e83196c24882b1898e11a2152c609199a2e5c5ef81c7037607246638023044608943198c8d194a00bc324866b0e8211fc34488e511c623a47e386f9074a3fe411982b1054a22848048baf21f244bc40848a18a4a148c61a835719a91d063048ccd0392071c01186870446089414381c509321d02304c1c7039222843048022927b013c0c980728c13182466488a1001219445ef8223191a0f7c0e183ed0c56125c61a846b0a4633541b7835715e224f2304cbdf0446323401788a11f660024304847b09362ebc02790b71283200c03846098ca2182439986928c13088c1ef83f105a219445ef8693198e154c0e185b90b62185c304894112a225ac05187cd12c61b244b450b7844a329402d8675038e071437c8ffd104e11dc627852f02d2427e1b98e369f67071c0e4909e9dbb1944399849d0d25228601280090ca22f7c1f883df07da011401c804305a22ebc45084971dba43446638fb3194a1a4c1358cc306ce42dc29187670d923f6285bc79f19a941fe32887270d253ece33a8481202a13547d94edd986a2ebc1f883e70392071433286770cf619e46698ca50612336c0268141189e3b742978283034a41fc1b98e3710be229c23c84db22193b760e383e707da07140b08169034a0e7a450c043186a00e45d78025199206244508edd0cf619e46528cdb0a66044a450c039175e194423d845d0926331c45090b719a53b7601c8baf1dba4346399906e9dbb3324663848b11a707143a0c2e918e5002687d800919a22f7c88d8045007200943a08ccd191a08c442a83a5175e013c8684741808a32346688bdf0462213437c8043186a00e45d78015038a234c3a0867b0cf2013c6528cdb1c6e050403b8373189e330c0d2907e91a7125c5ef8cd1191a0ad461a83df07e20b5c2e185b107da133c6638fd9096a148c66a836f06ae2bba3a0c655191a3344118884d0c9a087c76e8cd10b8616e42d885bf11a6334c32086970cda1d0288dc039175e3324242911aa24b213c036511b80722ebc0218c35199206240228c8d011f023c1184af1839a31ca230c1c508bf0ba463e400980120f7c1f882d721f62fdc01280450072010c87b8c9d178230fc22f846115e143fe243800095e30094027806d030231f2547c04b02de01b2230cbf7100a200c7e38ffd1ff208b489f90b10c46190c327834b1a3a33a46988a8f08c2)) (q (ReplayFast.packedGroup 6 0xfc41ef81c315b20b5c8554ad9a15e33a456c8027038e070c240825b04ce44bc64e8d1d100a19247e3823321ea3fac1a58d31187e010c295812aa15f098c56cccb7090244bc4018ffd1dbd2a86863912e95172a2c56c820315412a2e1078205151542ae26a875e83e717f40f9506f8c8a1a22072c1c9038a01940724fd3937e080c4d14edd80ba3e8a682c61d19bf31d45168c8d8fb229ca63ac7d70fd628ca639ccc71a02208c6554c5787e20f9c050806506121612620c48719992ece066899c973711fc60e4b0b89aa183a584c48d0c921c2247fc7d914b91d7e4ce89d3014629123a5c79b1a091c6e5138a5d0fa6296a307c5c30b7216c42df8c1709a6308a2bfc1c3038a12d4639857f18e6183c66347058ac604cc62b457f8afe268a278c47f09e115fe1098205137d12d60e281c31366265c4f28a2d144e081c0668c088797071c0e190ae874f1d2c2bf431b890243e210fccb718be33a467e8675090240a20ebc0a1043e2e740328bab00c62e8c1e5831b04ee2ecc1bc8b9b175e075c5e082af07be0fc416b83ed07ce0e744e5431b81422ebc10f8b9d00ca0f2c1ef83f103ae0b5c0238bc117360abc18d8677175208c44288871074e41bc5cd8bc1055e170c2d88bb7099e1c7425a8b08874f2e6c5e082af0b860f7c2d886ff0e5a0c845db84cf117e12d43f08b0a86372eac5d78bc505e71c143f741d78796028410f8b9d00ca2eac33a806317462ebc02383f107ce19440eb86ff06362f1418482e50e220e9c5db86790d263b7423d8bb910460bcc413431b8d320f2c33b81d70dfe1944050821f173a018c5d180651756006c1f883df0b620c6c13b82d10dae1a4c23d854f025a2f3218dc6990cee19440328baf21e20a0c3af82a100c62e8c0328bab1766227c42d887106f20fb41f3839d0386071416e831b132a1c6c4d8475f80361a6400783df0b621b5c3af823e83af0f2c050821f173a01945d5867500c62e8c5cd8baf008e16e41f383ed0b7e23fc1558ba904ee2ecc1ce837918821c9c0eb8bb90a9214d45ab4c4197562ebc5e282e5174f111c06448ff8796028410f8b9d00c62e8c0328bab175e011c2dc85bf0fde2f1439381d71772152429a8a6883af0f2c5ed847b093a075a3f7c2e5110e208a0ebcbb70796028410f8b9d00c62e8c0328bab175e153c84b8bcd178a19e439381d68797028410f8b9d17360f2c16e8585838a03821e5cb9d00ca2ebc5de83cb05150e9e5d18bab0b720f9c1f685bf179a0e9c2a88539070a2c521e5cb9d00ca2eac0238675048a216c4388585178221647e3913f175219740318ba3001e070c3f782a1047e0f2c1af8b9f174e07340b6896c8fdf2e740328bab008e19d4122885b10e21c8418e471b840a2e9a2c2c2af0e2e0c7210fc0a1038a1c6c5dc88ff00ce2e8c127821f176e310426a8261137228545de813d026211fc52a897f0b0a28da10fc8ff0e362ee45cd808b0142003c1f883df07da087c12e86630e82124423590b305ae14941b5823e843f02840338ba317362ebc023800f1752087c5cf87ef0c560a323f7c1c7038606ac857421f805e0aac10f80e90fde213489f90b1177a09ac5d94c4197362ebc5d482ab07be0fc41688bb709aa274a47fc71b177203145d780a107e20f9c5d5830700d20b8c5cd81c3038a2e9c4c889ad039a080c5cf819f12e51c6e0508ba711fe019c38d8baa91ff154c2dc85bf038a2e8c2a481ed0a6a26f238dc0c50142090403483e707e20c1c5d782e30cea2e6c04580470c1a23fc42f84d509b6229c5db8bc5188211dc85a852f179a19f438d8bbd0f422f247e987a917651c6e33e872d0926418c592871b1781310624191191779235624288d4987705f429a81128563113c18c42a58cb600e424a82b081430284152822509c130d689f864910492c1689f8ac1a26e21423f8c44b088e31d2374cc1d05c632ca28dc6990dd113860e381c90072008a152cfa301420a941f383f1060e071c0e480391f66008c31e891d0dfa444210bc4d51815029651a89990146273a050c2a507e20f9c0e481c50142085c2708d01014a0c2465580e505ca305c26d89ea814b028410b8bb7009e19c41528be7014a1fc40e381c9044a146c00282ab04d62b0402180229583337c61c8ac10fe74494858451b854a028405282610fe113860048699054a029405087f10e4e19dc37b83f107ce2c1400482a5014a02843f883f107be138413082d089c31c9c3288c3b21d9117633a9014842f11743f98671042e139427082a5014212cc05287f100120fc40e383df03923f3c16890ed1882170c2dc85b10b7e07240e2804f09a6135464f8c230556039403882dd0a3519c60e381c91f9e42f210bc7f3042e120415280a108ba12cc00480a50fe219441ef85b1202a199433686750ce22fe45ee8c010d321c9c1128953825a1b5210bc7f3004e0a94050845d096602943f8800907e2071c1ef81c303923f3c16890ed12a6085c38884eb193e013c80a862301d9254e0e481c71f9e12044a982ab1869254e3488afe8fe7117425982a5014a02843f8800907e2071c1ef81c917363f3c1688ba921da0aac4a9445d838e07243f9845d1f9e2ea222ec7f307be0fc411582d117360a94155845d12a72f1426989d288bb0f7c1f8822b05a22e6c15282ab0012029405087f10ca2071c0e487270cee) (ReplayFast.packedGroup 6 0x307462d80ed1186421c3278d211a5241dc692495f8142003c4a8c487129f253c2408cf8929f121c24287411a1924fe6058935193d249e6208c11199a334c33384db202924963378823048a0bb460848f38c8e1d0c6134829800244bc230475f898e3f22395ccab05c6305a265d01319490bde39582f6821730b408542f78cfe0bdc831446197b205d45eb445f8cfe418a1e5c4cb20850e4e4ce820313710d3e7fa896c821707140e1903e81ff19f437b40e585ba03fa004c0e519fa117c0728cfd001212545e084911a220d3c61f8189021632740e481c71f9e009c02784931a3a19a423d81c500e6200c37c8ffd12c6209c2978c5f00c6019c6108cb70c9638dc668837304de06e40b1434f8216327402280e519fa00242488d11092634740e381c30f4234c40ddc52b12a1042e0728cfd001212545e08027021630fc02180e519fa002424a8bc1004e124c68e84911a2206ec3d08d308377042c61f80e519fa00242498d1d092234440e381c30a5604ac1b187ad19d1042e0728cfd001212545e084931a3a192402786690922344423d8b99037620a440187a10f5a1e547fe8d3119d234dc4b188270a5e0d3c1c98cb68013039467e8009001e11840858c2100ba018c5e08c5f090e121468e8d112122195431590b317ee11ac61f8d310ebe009c28780e902de327410fc64f06ae4312085c10b196e11840048047001e039467e83f107be0f9c1f680c50796317c02f8bc1090e121468e8d112122195431590b317ee30fc69880270ebe327416c836f043e0d5c13e8cd1060e0b8c87b8ae88ebf18ac84883f107be0fb4139827705ae0dac6c643cb825e0314085800918fa07b41e5807900d10f2e0728cfd09c22fdc0e181c5131a073461f8009001e0f2c4b781791a21117e2708bf682171184004804701ca33f403080671782317c24384851a3a3444848862b21662fdc61f8d31004e05bc1308399193903fe37c82448013042c68e81c7039203fc0048d1109062492004c75f1782117c004827b19d2042c68e908f0f4634c23afc1c9038e03fc0858d1d090e249207fc45f17ee07240e38fcf193a00bc01c8043178230fc07f84b31f463084045804918fa06040e6806d014e205c40340ff808630fc01c8bc107e2117c1ef81c9038e3f3c16c8c9d17ee042c68e81c307da02942478d1101fe197c698836f06ae1c264c989c9014627fa07fc1c9038e3f3c64e8043187e117c5fb80e519fa0f7c0e183ed01fe34c41b7835718fa07344c946718cbe03fa22fc10b1a3a0714338845e89c300fc270467181ca33f42438bc100661386264904285eb0fc41ef81c3039202ec05f803d05a5042e0728cfd2122042c5e0804f038a2fdc0048267196e19d47d18c2105ea3df455042f585ea042c5e042f580b600240e381c90ce21214688862b04fa3f3c32a821f993a30fc1ef83ed19d20d9c0c3806d100a200c7e386f921ea01dc6988d370e864372085c3f107be070c0e4827904fe02841698033017103960e381c901ca2fdc17a8c21007e042c26a821f09c21c24011895f04fe253a384c10b043e1c2413f8d1c8e13042c02f8c5f00c232dc10f82f51842135423f8b2904f633a2270c10b0e1201f4270470985ea308426a892682172f0424082f51842135410f810b193a00ac80a86690cea34741338cb6843f042c0728bf707e20f7c10f42f9a0363fe217acfa300ca32dc17a8cd1038a1c2417c80e08e1319d402d8fa300ba2f0424081c51a5a134c77880e085eb042c0728bf707e20f7c188821f85a6070c0e4803f0171042e0e381c91f9e087c0858cb70e12317c031805f05ea30845e08cd11dbe22a4406826f18fa00040c68ce88e13042c65b80e517ee0fc41f38709184213543af8cd1060e407a3afc03d038607243af470981ca2fdc01e81c303921c24668875f858a02e2384c05d1782042c65b821f038a153c69b875f0e12117a3afc00102ea31f2384c10b196e087c84b8d2d0cfa19d40238803074a1be47fe88e9048e11dc49f83730a5e34747e287230d12191c69842f5843e042c65b80631dda308210fcad908fe09e468e410b838e07240858bc100c23f3a085c4812216011c032806100ce30845e08c5f09aa042a09cc17b0001042e12e826119d234740bd86692079039604e875f18423b7408580e5196d042e17a88f317821d7c61084df013a042c68e813904e6002209cc04d0482018c13b821e821723cc5e08027009a01c44018ffd0df220147e5824105ea1d7c61084df0b8616c404e84cf038e0f7c0e481c50d0a19ac1238fcf1f9244f4031850f094a317c10f84770db2148c2c5813d026a04e461f8d310f8e2a343a9810a85eb23cc5e080270ebe2e640dd8c9d12c23474246864905ea32dc026870900e23f9c72742f58ebe308404e80e580ca002417a80e492c31d7c610809d12c232dc1338065014125864b08edd91e62b662408bc092c323cc5e0804d004e1d7c61081c500e2200c37c8ffd08be24fe0e284971a2219d471b856d08ee09141b98c5f0a5e0b7415c48f38ebe3b74610475f89aa2b645e084df0b8616c404e84cf07e20f7c0e185b90b7e24fc02f8c5f0ebe0b647e484990a9223cc688494f88fe347249fcad91782137c2e185b1013a133c04e83f1038e0f7c0e181c909c23f3c49f896105b2028c4a74ad989be170c2d8809d099e))) (q (q (ReplayFast.packedGroup 6 0x4ac1b280fe8217027c00180e5004e00a45e9862b17da42f413b8be30a5603fe3d28bfc8007002404f88f301ca1824014802b00061e0c32880ff000a30bc15d8497099a3264236850f0a563284129810b1dda13548418c8b193e19ec4144253809e071c0e28c6d031e182c000880310123ff446590b50af2328c3d2852f0a6a323c6248063072a05a207fc00911e6070c0e480fe81cb23cc00482530796132c129804f11e6027c2e182610e9601c44018ffd01ca183c58589351a01039602780710012070c0e488cd054203923a5c1c50db3019482045c387e20f9c0e2830901c2234c80a860f16161b6465544cb84a6002404f86510d321c9c26584cd0da9132e004825311e6070c0e480bb0da602e2129c009013e1d2c129804f00e2200c7fe86f901421e0c04f8c570996019c2e186230cda2fe40768261127d170e027807110063ff42e185b90b6216fc80a84771252308c63084d50a6a340424e8d149253134c26d8c17180e127429a8c1891a719b433a8cb884a7013c03888030df202843c1809f001207141748bdb1252234c05081c50996094c3078a369253002404f8bdb038a0ba4027807110061be43c186510e6624a448084cb899644440e94929809e01c440186f90142234e0328c7f104631ba3c1c00911a6027c24b8927198e00244798783013e332449480a117be006c01390f9172e334c66d86990cee424c3ce8cd4925300244798216924f00244798609013d234e479878311a5182624986088f0711ec240878291e7003c01f80a0919b20144018fc71ffa11d4311866d1ff2327a109c1c520810836109820d14f5230e1038a7e90531c9c7de474b8e4e3b9236cc04d048201c440186f91ffa3b7c639458b8b1625d408189928b17041c082896c8b0b088c01e802288c31c8c57842c18f7a3ffc23a409f813e002401f8217899a410a085c1c30392302c07fc2cf01cb1334060409f842e315c004895f0142011c10b806500c6002434c810b013e039400783df03860f9c0e280ff17be1c845ec8455200903fe013807110061be47fe80ff18963e5416e80e281ff19a40048699210e209c1608f9505ba03fc3a08d18858300243a08cae81cb2fcc6598c5b004e19d42a780711a52200c07280fe813f042c00486990142085c03180650582027c2308cb318b6153c07f8d2888c3085c08582c1013e002434c906301fe028410b806300ca011c00785850e96009c03888031ffa11843918cab18aa153c6844461989e421c66d409f8142018c03282dd0142011c04f8bf31966009c33a90d4813f0284023806b0386162c2308f95194a2f746258fe70e46009c6458929134a28fc038828b094a200c40386d910e230c418e80e9013d1186050804710be0e940388001004e11822c5cbe71956009c86c8f94858312042438cf88217002434c80a1042e018c0328047001e1ca441488c305820b744a880a1008e085c03280630dfe18c40858bf317ba16143348f950e861be45fe88e30c8e1a22085c0a1042e0194023806b004e01c440186f9050e00240858fc914861b243fb410b8142085c0318065008e003c03580090b7216c4252828b0db2042c89e86cd047e0f1c682410b80d6161c2c5810b18f23e5463748c38142085c032801b00d60024320865d050d20a600487290dfe19f43a5c0090b0a009c3a5894f1966316c2a78d288e9719942438af100e2200c1d28ffd11d21a24323874b1896315447d8c668e9719948438827194632fc68c8d452052148c678836121bd16165f98bd717ba3004243854e8583161410b42539efa092c4f342178012085c32e80a1008e003c16084870cd2230c0338829004e01c480a8803074a3ff44748253180e209c60c874b0e82183a3a5c04700ce301c8438c29182219a4004865d0dc21a643a5902d11e623f2129c0a100ce002426a84db0e96315463086990cfe094a3a5c669008e0904004865d00360f7c2d89087104e25a43a588cd1a2a346434c8729098e254a3a5c24112d200246808d090d32424c3a548cd801e1d0400448298cd2121c0048bd117ae20a44018ffd08ea209c26a8bed0e822f9a461c669090e0284023800f00120fc41f383071186009c5ef8bd117ba233429f8eed10be2fe45f388a70d321ca43a0847701fe2fb42998c00918701ac05080690cd2121c023801b0012170c2dc85b10b7e071403888030df23ff423b852f1186304460688231c6e308c1b9869902c6249c614867d0c821d0c3cd8c26924f01c440186f9172e01dc60c81a51825230e24386690142011c03888031ffa11dc29786f9202a0f9c1f8830700d601a400481c5126a13544618cd3194a331c34c8e370e520dcc07f816319b62e5c03b8cc9034a330a461c669090e405426a80090c96404c655872901c50b060508047001e00246668bf3183a009c4a7807110061be41608c5b00ce32cc37bc67511690b060048ccd183a2fcc050800f129e230c6908699008e009c03888031ffa085c32e806b025e421c0348d29205a1d0c692825d0f3e3392129c7291fe5085e05083f107ce085c1258306842f0284035828704a6011c85e800912be01c44018ffd12c219a480a8217127e2bc44938fe70e162fe210bc06b00121a6437b86ff0e522bc410b82c092c30284035828704a6019c02390bd0012257c03888031ffa006c6668c9b17e6) (ReplayFast.packedGroup 6 0x29ee2d488ec852f1edc14b83f492a7052c54840d981b2254a4bac39b051125a67b7809111f1258e3b1836a8223044408e802292c3055c0ff44ad895a23e24afc135032924f61f583dd07e224f24a9c0d7004525460ff8aa502c9253e64a842d1e2524fe12580d9061513667ae84d903cd24f67c8907307e924a6348873a924f079c7ae803b209d2496348873e920308d414342d985b20dba47ec6b311de214247cc1ff1ede018c06f48f3807e11b2475c01d02c915e62f18578816f105c05b82d691bb1f845b744d188261342469c13d0bee07c2466c32b11721cea16cc3eb05b1232e2098f5c918b08d4146423d88220c9c11e829305a522e637786f10c81039e01d80e6873300c41cc46178bca185a04fc47f013d1676335906e861f1674187488b890a24f2430c5c71d05215e23f88b8905319a447e4809809a40a236fc0110dbd1fc602188dc88bf0c9c22f410b8c9e042a0f7c5f703dd1f160148a8e8a6f100429b4783891e4292306c03121610e3607b838c859300fc16441c180a61832077c1c101dd183e201860e83b3101c0ec41d380b6074a3a5c19d1e7513462f184d08e5701648434705886e3b9a1add0330f121e5c3ca8f1c83cb10340f242c18cba0b02079c35b01e5085e32f82168dd3103c86d46c58936419235dc0451b19185e3d984c70976408445f460f8ba61b12305c5d310ae1b122e1c6010b12186a2bfc1e721ce02f22bccf5d03ce02447d8456d849e0174143455b8b9a040c20381bc8a7f092482d44cb8bb213dc30b44b5882e23121a0c45f0c821ed41a08f8288bf09343788f9e87db2fc45f685c487cf1f140f843cb8bee04cc0f8421b8872086a1abcf6f05d107662ea81d886931b4c22c42c1807a0b3c11f429f8cb22282079c0f30691094e0268f94842f010c14f421380be03c40cd81648393071c0e4858483af196484c41ad8406082c4d1410b86ae08ca07fc65b1a7d027e02d88b880fb23ac1224047898e1b52001c1ad00fa000c0858bb7008e2e7404f8bb9175e075c00481c70b7216fc0e481c509aa11f47768bab044a00fc15d802300ce2e8c2a4853515c61a44127824b01fe2c4a0d6c07d0006042c04f81d70012129415d410b800601f402383e7035a43a40858212835b06b4112810b000601f4109c1d7038e072401f8022835b000c03e8047173a027c5dc8baf00122eac171805303a6217c45381ad177a120c29f90b5178a2f34394888a835b000c03e909103ad042e03e800303ae002400783ca81ff0b7417382e3178a117c5d54047800601f40eb800901fe003c1e5800300fa03fc04f8bb900c62e8c0328bab0cea16e42df8549008e2ebc5db847d212e15b42a78bc511522f34430867d1c6e0dcc7e2879d179103fe001807d0426075a03ec2c1001201f410b80a080fb01f404f800907e216e41f385bf09960284030805d00be0c1c2a480ff0216094c6668c4f199206b480c4253813e132c05083e700c20fc402e8307021603fc2dc85bf00be152400481c50dd206b412980790ab5094e62582e3180d06b6152847f04a5042e2dc85bf00be15240e289e713de26b403c870512e503fe26580a10b7216fc04f805f0a9200245ed810b07ce01841f8805d060e329446980fe8217028402e83e700c20fc418391111921039604381ad0509027e001800902160fb4085800901ca042c04f857900ba07142bf8c1708fe12d22bfc10b013e15e42bf83e700c20fc402e830700be011c0e285c3001211fc6558c550cb6402415d82210c9614945f38859200230e22e1cf7d13cd15fe02e8cc7182211fc8054579854a002225ac2e91811027e04f8003001233345de82c1096a0f2c63c80a117e6018402e805f1966307462d8675011607b447c44b5813e000c5de8ccd021600241f883e719f20394030805d096a2e6c18386e909aa27aa085c499021512d6030805d19663bb460e42c1801e00cc05042b180b614fa085c09f000600240e181c903ae1244085803f099a0304167828684a71cac663410b977a19a4112847b0012071c0e181c9176e196c01f84cd004611b4060804700ca149415082cf173a2e7c5d484d500620b0204fc4970012194404f8901013e00243288ff1013e0024328800307e20f9c184810b04a612d402e911109960ac41f883df138e09e416842b187be0f9c15082810561132e15d8008896b000c00483ed8576075a129c0e50011042e1f883e706122ebc65288d301fe02840198fb30d2503fe02d8cd3038a017402f8c11124a313c26d82ed10be2b54453807908f204cc549409f8d16002404f80e58576028204fc009001e027c0e181c901721b3405d409f8012000c0eb83e700c20fc402e830700be006c00787330ca20f7c1f685bf211e402477786bb0e9a0a041ce84510efe15ec25a87f10afd000e00483f1038e0f7c1f383ed0392027c47987830006094c08582250cf6132c07285790e6618ac0118065061a03fc130826b05ce0d9c2288c130c1e40aa2bcc0090006027c085867b08f63c6a265c47b20fd042e004809f000611ec5ed800911e6000c04f825309961e0c07282e50215132e24087411955094e3048cf482170024479800301ca0fc41f38309124e03fe0e280e113d6136c30740e58902121468087411a29000e479809f038e070c07280270052000c85e8bd30c5609dc5f68be30216)) (q (ReplayFast.packedGroup 6 0x1712694c7a71c0d347668e84f70e5a1cc427c806b1f920a1a690c44b1a51334e32f8cd29a3b13e427b87310e521cb405f86ff1a3a34846968af104ba37ca696c7a91c09348627c84f70e621ca439680bf1a3a121c37f8af1139e28d4690825d1bf61ac43578029148237442ed91130f7d34860358fc90519347670d8e091a3a348412e8e0f088e34a64e78a351a4b288c35786e9148134867048df9055a273a68ece1b090a38443388fc90c2a38746fc8d198f7e1eec15689dc9223184c0fe82e91bc91aae3558a750d5e2932355c6ad0d56293a003c059000d01f6335807c908b17f42178c950dd621144884c0787d6301a68ac10317822e2a688c40b06661152686c1ff05d13426300843703fd34160988fe5075a2f1242dc17721c5213e156884e82130704084881710b534067fd806c99fb01740434cf98cea40c267acd9902f235e2678c40906d21142674c1911b1114862ea84070a413396204836908a5336e20787c08843171c2f68421113a18424b0c43712c133562ee81e899a7175c2bd8f6c96df2dbc87081f099a314dc87083ca999b103c5464cc98fae26a2663c0cd0b4d2ede0668bb6998710c40fa4baf8bee2eba278c05509e1222e015888a8dbf070c36f4cb3841232ca64dc429193532fe20690568b87175c2e1410b8062042a614c34718510fc61f880030d4e0f7c16b41f780b607da65cc06320e9128e21584a291f7016c47d460b8806182a572c5ef0be217b45724cb78bde17c44e24cb3884a0f2a55cc03f08d120f6266883c8acf159c55c429d853a1a9216cc2d908cd0da61f183d906d1327e00e801301792eee07a81248ae7088c2b94b938bd21f1a55ec409206d06b630281ac9573327c4bd411182223d72064c2e5019115ce11382d28acf15cc2b38980950f2fc45dd8d131726343a064c66f0191047608e84669187195423544138ee63a9216cc04505b106b60d6896f042226320d6c1ad040e25b20f0c9c50416262a08ec413023a00fc0f0451f8a3e26aa1b6cfc906d9147e4c6860f136d0eee28f83ba842b3cc42438da0841b0834461820d150e084455e420d842a0832461c20b118523ce32d8464907b196c479436f87c60f641b742f585ea02822aec5750ab915a641e81f08abb15742b48ab882b7056c4cb821112f10b66208803f00860b62652cca5136532be1f583dd06dd32ae31b862d0ec532964d583131359328e70382b51dc12e4e01386b092c70dac3a18b9312c532861d88976993f15ac51c48eb8766283a202c01711d50af635784050579327600c800f0255326e2fb813d03e932667c9835899230ea42294c418eaa3102647c565071704cc5e283ca860f0fd41c58306950b103454246b788521ada330c6610ec9213e039884f1ff1322e2f181e6987f30fc3204c7f80c60582548c237152131f6058811503c12db60088b6c81bb004400780dc98f30a1414180850d25228e21488a2869b10042e7834c94770f3451d4c738bce04546394c09851e3022435c3c710d52586301896085f710ac17d4c738166078a637cbe315d112b62da84ac98db04142104c6198c21ad235bc84111061ada633c3cd1dd1318642088830ee21ada409c28f07fe204a62fc40d1f11316e36680b68d6f0cec1d686b6893f127c8844c57879a115a62ac87906b1313e008801d025103ce7e090e70251024e6db90c308361ecc0e1843720ae3e847e08455078203cc194832f0125312e21983c108a5312620c83f48dab08e416a465d85a21a6432e86d4988310045fb81bc987f007c00d80da9873007400c80de98630eb41c4495f8aca257a617cfa50a6d30b6191824908723e7a614c50b0e99309e21582fb0eee04d4825434988320d2217dc5f505f52fde0838bf698470cbc21b840b08a92e8e2a98ba298431b243df4c1d8266065247bc4850cea23da60cc7430ef9305e2f087c2982710d476b4c11820e1d541ac4c0d8e86437c3be453f84360fac29f4bc1978220d2605c3350782115a604c4270dca17d42514c07872e0c1a0dec4010b9e041c0de48d38852234a600c0190245228e09e85f70712228c0f84bf9865a40da5fbcfa506b12fce00f801501752fb621a832d1f592f9e20a8a8c954b2f8c55280bc8db3010c1b3430d861a1b641844be3802e003c05e4bdd8bfa10c40f841f3886207ca5edc409077a114a5eccfb91eb92f5e21a883a97a70a640578fe28daf197436b4bd1849a0c2a17dc7770f95056617d905a82ab05640aa802296db003c06f48dd96da1f3446e4bc98e863e6c3b143818702204a5e2c841178320bc0ca4b9386ce19841b54b6d96da1f645c94b2981fa3f022acc5f70ab22ca25dec5f91ee5244648887ca8127024c1fa4bb98cf63eea177c42f0dca0bba5dbc6e7129d2ebe3b984ff0aae04f429d4bab8d021df25d4cfdf00e52e8e0978194973f223428a4b9d813223e21f3c77309fe17dc1f34b9b85260c8c16942a9855206625c5c5cf17150d8e7e0836321852e2e08181bc829f053c5c54b99878e28ea5cbc3e308a52dbe2038f80965313fc1f34b1383fe018c7b74b0b80be057a574c033010d2b8e33c877c95b321fc4184ad5911a20b2552c01302c92a861978f64847b1b1c11e4a9181620b4211dc55904751ade09883888d6b17f47f246258d6e189435a4a8f846a0cc416a4a8d8d92116253fc1a503fd) (ReplayFast.packedGroup 6 0x32d4667805903a20dec69587310cfa0c2469182e515e6333a0e8cccf19ce0f841f487b303a2113c63d8445169a1f345a741d1996a00dc1f983e907de0e7c39887790cfa0c246918ccf05ca339c23d83e107d2113c63d8445163e15842738d0e80b309e412f8cb504e209d467383e907de0e7462e889f06f221744448ccf19ce1ed41f083e90f66113c63d844510b62d341a587530cc2349a02bc05904f224d437c827519ce097c65a8271199e015c62e8ffd00b619d40e98e3719f2208c0e082dd06e6084c29785411a45015e3db80571dd60de4411866504860dc46914059926a3ff437c827504e2097c1f483ef15f60ae41ce805903a2314c16d8c6b06f638da16dc05b03a633e441182dd0a5e150463141d18cd61edc02b8eeb211609144118ced19e60b74488405984be0fbc1f4827505720e74138893515f63ff41f987b50b6e313433480590e5611dc660852f0f0a19f418481d1181e07fc07042b98cd2097c1388275126a2bec37c82db05be192c122824705ba084c7fe86f9048e0dcc85c421386e624d47fe8275042633cc60a8cf9216a14bc67181a31971084e49a86f91ffa09d413883e10b6e0fa42d780771856113c644844519f214bc10982b9188e3d742388085158e25a40e68c0288e33ff467c852f19710b7e16d825f04e209d449a8afb1ffa00dc23b84750a5e11c43bd82de88e332a402f83f307c216dc1f485af0612074465d8c0f0e16134c656844f18e211140708969164a079c0ad8087145a13e451742df84be09d432142db80b6097c13a8afd0b2a09e4138893515f60b7c4738871006e1edc1f983e908e20b74184867d15fe111416d831e88e315f457e83e107d2113c57f8055181e0384222815d145611c4513457d95fa0f841f4844f15fe11142be8979164b0214511459584be09d457e805b0b2915f602f816b0322060c6588c3304263ee404385b707d216bc2be896911ea030a57fc05b18e12bf602d8ca88f2b1e5c3ca8ce295f71be46538cc50c4e31443cb8cdd0f5a332c2a1909f0efd24d613a827104f224d46678cc50f46335c3d6908f199524d6471827504e2097c13c83e907de0b7c6738cb500b624d43b690a10a9e0dec03b839f1a1e317442f81a3114e33e42978213187a339c1f083e9089e31ec2228183153924d613c825f04e209d447182df196a19d402d8d2b126a091442f88a719f214bc57d877b8cfa1dea57dc3f307d20c24579cce707c20fa42278c7b088a27923bdc7b50ef52b0e316877a926b09e4695825f196a1edc16e82e51a46244633e86fc8e631edc3da82230cc619021b8c2dd0df90b7e01b822305be1edc3da82230cc6190433e83708c8732a42cac79719810dc61b887ad0f2a33ca1b8c37119c633cc84784b78f1233ba1b8c7a306e2111e3cb8d1a86e3423c3cb8d4685bf0fcc1f4830905be1ea467642df8cd21c2c34486430c8a191c38587b70f6a0fa41f786410d060b7c02d909705ca208c42f88a719f214bc3bf839d06ae1eb41828499211e068c2348b251a0e13dc2ca435799d60a9467043059a260a9467b42df995232f43d6908f196107467fe86f90c9624d465d41a781d613d489e407d881e1f0a029c6ff09f213dc39887290e5a02fc68e80531ab201f46e281d1017e386c7048df9055a19340d38e0f088e0b7c23484670cbe175c70e87bf0f760d4c57d8cf115e50b7e0128356834f38240d38025122237a20d3c1a704d238020d3ce09048219d40e088591f8e08bc7fc834b0062375c1b881a71801074670486ff04be38046e281d104ea383a0e8c2e30cea01545d3407d8e5a014c27b80bf09f234746ac873100ba07441b840539a3a13dc05f872909f20c1416f80531ab6120c6ab8fc90c2a19c46a78d191ab9014e68e84f7017e0b7c27c807d00a60ba46a6405385be347427b80bf060a1ca46ad86450dfe35240298d5109f21c1451189cf088e0ab46aa825d1a9d01f668e84f7017e1ca416f8d5b0c8a13e437f84b700fa354418189e680fb016c03e44b79a3a13dc05f872905be356c18284f9139e28d41898d2485bf13dc396873109f212dc16f805d06e12096273803705090e0e1568ff886e33f2401c846908ce0dc4043865f0bae0a140d383830a590b7e25b84f909ee02fc68e83050e520b7c2418824910f192c1718886904b00e4234865f1a1a00e423385d708d2197c30983710a2e005c7ee879b17fa2ffc2e242df89ee02fc27c84df0dfe2b0c32488250cd6014c3448dc711ca0ab47e382de904b192470182ad0cd2209416f4ac389ee13e457e8fc91bf5014e0298ac295fb13dc27c8afd1a42370257ec64509ee13e437f8055158634846f14ac385c601f225bc4f909ee02fc5ef42df95fa2b0c57f822f1ff212a42e9840100620b7c25b4bdf8f4e2f7c01c84690cbe34363cd8e1697c30ab46fb4bdf80c20dc2488c44b06af3fe480b8320860b1cb439884f709f2354c1828dff00c20d5c2418e0706e300e4043858908cd0d5e39884f909ee1cb41828dff03a219fc03087a71c0e184c6f282e91bea0d5a0e8c06103a20c0c070814d1fd10c16120866b17be2f843d38e070c2644246f28dd305d207ac6948ddd122234340b680e9060a10ec1b8852f0a7215047064d2986aa381a5f0c05f00ba24446944bdf97be2f842418e071f9200e4309861501ca119c00b85171fba))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb04005859d11c63ff467c852f026a31ac0318e3e83a319ac3da87b310060e947fe88e919f2038c37f86890ee6191c6a380d186c21982023c731004a19ac325804d1046011c47188e9074a44c40e8867d1ffa091c1b9825305ba001c13b805719f2038c3948213056203443b98c028563192c68d8a871836422c04890f318b1084e67c852f0cd6209c3c1858f18d6311c6158063219d07467fe8c2517f603440488d17212a209c0318c62808f013441187310cc60114012800704ee09bc02b87b70f6a1ecc08880470cfa34bc3a084c71a2e1b743d089010283198469e40478222198c3db87b302821e3c0058729008d0506341873082231c5c2ce4025800e09dc13780570446333c5df8cb50222050401280450e62199433e8d2b0a9e3174158885f116a307c0e88212856301341d288a72262163c5fa80d11a1d084e02682131a5619cc12382431152203441042438ee633e2109c7b70f6a19f47cb86fd06e60b74121402582820444003827700ae2efc1378cb5009a333c691882310be0e948988bf5114e19bc0688d0f104e009462e41418222001c13b8057177e32d4026826f199e33ec0a08d2310461c4442f87ef074a0a840388029187a0d7c35d4141800e09bc13b8cfb022232d40a0873104ee015c5df8cfb044619f4695854f18ba011447d81d180c6009c0148bf5209a30f20a0ccb5199e3bb460f411188f6001c13b8057177e09bc66783f307c216bc33180eb022212142408d0f19f606942928b310ebe30f45fa81e91a3e0b5c1578c7b030229f2088c00704ee32d462e847b01d6011413b8057177e09bc66783f30f6a0f8424284811a1e33ec06887410a4a0b5c61e836b0d7605bc0a083bf028634ac7cb8d2280ef03443a082d6804b32d40268ccf07e60fa41848d2310460ac442f8c1f074a018c898905117e9001e398807705be0dc465a804d00ae0a2c0e880070cca18b41be867d1a4600943bf8373048e217c1d2811117ea009c038806d08f612140c380eb0426343a088cd23007a0b1411f8111183e0ac423d8481166233ea088c2c5007a0f842d7822300c602440889060804b14bc2a18d0f0326121408982b1004a009c0148c1f17ea30f403182c50fe241821bec2df06e207443c98d2a86e301dc0e883e907de09cc398868b0cf21a341cf837107c20fa4228837d16aa1f545a9437d8f660ec4429437181d612141b885230f261e7c6a343718f26346a03bc2df03a2015c5df82730e622eb433a805b17620fcc1f483ef0d1619e433b839f179e0c245e3807706f60b9442f8b1705722c6c453852f0dc611e21b5c02700522f52046c6630f6a1ecc04641bb808a06ea16fc7a903a10b1e3d987890f2a33bc2918caa83a31cc402b8bb503a2339c13986790d1a19dc6628cf301d60b7c42f88a70b1e338c291878719dd0746398866500ae2ed4654804d000e1a14243828b03a20b1c670836b11c623a437c8ffd074a091476f82dd182a018c828913117c90dae39886650f661a243238cef1956148c3d38ce2858f121c3db87b306d6167467582c70e6e1b5a1b5c487009a238c47486f91ffa0e94122847705ba14bc7ea8ced0562305465c830582d600020e8c6ff060a1c4c6754059809a3012003c00700b232a462981d119e6015c5da827319ce121c335804d06d6238c47486f91ffa0e9471b8477026a00021b5c7310cfa33b40228057176a09cc67384870f6a1ecc1b88cef06d608d433043718cd6191c3d0809f0d12338c67087010e8233aa1b5c6bb07c21ecc1f78513186e00a461d8ce30a46258a0e8c00704e601646738057176a074423d848f01d6338c29184b683a31db40e840598f2601621abc78d0f32349c0468d0e860b1edc3d982c70dad01663988057026e001c13983ef07d20e743328059196a2eb46268cc1090e0c144018ffd21710c160bd90fe80b3015c003827300b219f46958bcf18d6121c313817b05b7447c42f405980ae04dc003827307de0fa41ce868300b20de462e877f0c5a1ed42db87b30b7a15243d18c65011b148c3b140598cca09cc2db85bd048e217c453877f0a5e152423b847b00b2121c62e808d01d6084e2928c3c80b311ec02b8ba5011a2e8429280ea800f0fbc1f4839d00ae0fcc2db87b30b7a0a2c02c87310cca1a2c33b83090aa2001c6798cc119ba31ac6a0837905ca2c643e68b1a800f04dc1f483ef073a084c1f983e90612001c6268cbb06fa14e415c8b590dca2d5a003c07706f6217c453800718c60ae41728c5085732c543b78b1a800f0dec29c800716b22d5c04687990dc6310c3158d1684270fcc1f4830907de0e746628ca918a633b41c2853905b507466548c530a9e33ca02cc7b515c5015e12f827104ea015c02c8213057207441f783e9073a16dc2de85490efd074623d803707c20fbc33180eb211e14941b5823f0a4a423c33483ef07d20e7423d83f307c211fc3bf852f060a0d5c67086a703a10c163d18cbd188a023463242df995233b457e882285b70b9458a42b984ea01643d4878f19e5084e138825f04ea015c02c847b006e084c2738483088e338a109c2130e620ae42418cca857318b433e83f307d20c2423d83e1090611fc6588ce319ee345c17282a516620c142278c7705ae2fc422282af15d5084e23d803709cd074659882d680b3015c13a827104be09e41f983e919ce) (ReplayFast.packedGroup 6 0x1ec419d841f0c7218fc3be877119b23aec74c825902da032a06dc3cd0c7218cc11282230451007e49780150866248431f8015086618e43be81bf0bfa116421a801b003e10dc06d87b1083e10fc112891f12361dc41d7833b1026242c44087d50f960e241c386e1027603243b14459802a10d448e42299dd231e2060c6eb019a241205cc7d712b102862b580150e9e01f41ec80a10f8617843eb89570eaa259a050c74f12aa1d5460b8964802b19cc00a8227003608a400f80b9081e23dc1fa800301421a9c22c80c0817318cc31f8917123629f4204840d0eca0054111801f01721eec49640b98172246253ec227045229f41fa491992320ad41578ee2923337f41568e0a922f000c7c8840d0812115c3198015004218fc111801f0172246448f891b079a40ec48b87650ad604046ec8e6f055639c253ec0150036007c0e180b9014115ae4968753123d0d5e2b58356830b1cdc30f416782ce06140c781911ad9059e0b38d99030635ba0b3c167030239ca4d1c9a314fa05d40c08e5894fb268c6b7816d1af5268e0c2818f02f235a24b1c18d02ea3a6a4a7c7770e7924d63a7835891db176c26584f70d9223b2488c5db03a10b9617287ca91f713d430f48f783861ecc20d8f9091cf05fc6c248c5916a3acc1558eb8916b0ad41578eae8e7b0cec61846ab89ca1cf203fc07f046e0a0a354ca730ee2286a1c6c6ab13a2276c35489dc8177005c00780ba812f10dc3008b131a121c140e287b3081e1ba47d68453012e0e32369c13d075e1dcc2148f7887cf155c1f340b78da602da451c43d114522a6329887c913b10d41948f648ed710342ee81df1eba342444487048aab155427f8611113a1452296c76b0a59228e3008ee7039e07fa44fc5db0c3507c65e281f0912f10543e14559998e32522a0c5cf020e15021b0c1330ab10afe35d83610515020615f82cd07e901ee040807b0045224e15780a89113024401d81ce90bb3dbc1ec81e68eb3176c300841b1eba077c8738ee703fe02440e746dd8cfa22fc34c812c853f0a7c34c87590db9216e325902701550d5e10883568be317fc54f45698be215a430848538d360254258484f89020002123c66b009a00ac427824710a60ecc03948538c92432c402484f809a1924015885910be3f1c1d28233076e01ca410c04d1c9e1e5a406c525033e4202404c5251c811fc601c84668fdf064c47b4797809a448a3cac9c1134a080c4c3478d8cd2090a0cdc03500be066c04346a19f4e1a8459e41d5820607520edc4070146076a3c1c2ab160907260e480a08ef7004c83e477594fe415a3b6c435064a3e7a176ceb71db20bb471a47639c763bf41768f148e6310dc688472b88663442380c3350a991b5e2018b8a879710c41e5438d871a0fd226dcec909b638aa340c40f189519ce1f08454861f13fc081830f112519be2048f888ccb430c2938fc08cc3160c09f877e8c870cbc46246078266388a154cb8b02060aa22efc6c91b6d17061ca84568b7304040ca45958b9e163e3aa8f848a9f17a420d8db7151a153a2bfc4190d961f022bec4190c0d153e365857e8a8306f440f8514896f0a3c066894e891f178423cc6cb1c9511de3658db683d3106c0f4447586760ebc3b988a288e314e4751445189f2187a227c5b90c35111e2ff8546888b17fc2a443ed886e42ea1dfc6ff0d250e7630083838bba186a1bec5a91eb90dc61558e1286d71dbc00543578206398a17cc43d03fd0b7e326884e85af070431486b2858f1be47fe906b048d0ac6027802b05f1090e32486888427103475441d18c02186a0d6c5350a663a320adc8970a59050632683828223192441440d18cea1204404407d8bb601f2046c5b70b5e187202cc66b0e46016203bc04d21a9015602a84d51fad015e0278029030e01ca023c1ad1fa62612012c15b130a28b410789a2800f198c012800704c2097467387b50f661cc434083571a55009600387310d0200943d187ad0f2e346c0468d46804b001c398868104ba0b1c6794007800e009402380d10f3632f2020c0412229011e02b8047004a01dc3cd8bca80ef03440034047804a001c13780d10282001c012804710be0e9437c88e3090e03444538cf90a5e0134898811100ee1e845ff82b1042501de012800704de17042db85af0b7a074403b8d1305820fb20e8c731004a001c13b83bf046a0ac43bf86470f121a0c414800b12d6342a03bc07703a220a43238bff04270b0469941d199fe0b045f44047804a121c02340778d7601141f983e100ed05063cd8cd681a31ed43d980d0808f0094003826f008e1ed43d9879b01a2335a023c04d004a19ac0038823008e0744681872302820d841af8d3d1886191c014805980b21a220a0c04d1046192c612866b048e0dcc0a08d41048644c40008bfb058234bc2ce88e31ffa33e409a8c6300c6084a121c8031ffa1dd467c4141809a208c3da87b30f120502109c04d058202446978fcf0b3a03c44748c43074a177a0e8c047004a192c398825305ba19ac0268247000e1ed43d9867d03a244c4109824302221e2415882d7058219845ff42d78f6a1ecc3308d328563198c3db87b306c208d46998bff099a1b72121c025000e19ac02682470c96011c398867d04a60b740e8821311c63ff41214213809a44c41b98c2b1a16300c3918071000200a40b58c4706be)) (q (ReplayFast.packedGroup 6 0x42446f884930cea00bc75a875f1f92002c25982af0211015e0368ebb00ae09b475b802f04f23ad202bce6b00ee38d426a8d8b0052120422e8eb704d63b0c02b8143100a188c7e3826b04c23b0c8548eb480db03a4735807701a23b2c71a8029009209f41398ec31d6a07dc1a8806d100a3f1c11986230287120417e40d1a12209f46f88ec3005a09fc6c581f704e6099c75a835101a103a613f8d8a81a33adc71a8049212237c4036880510063f1c37c822d046608c41508623001609144b582ec80df012403788031ffa3b7c1338eb680ef39ac0a1806300ba01947468d8b1d6e03a475a82a700ee09dc76140778052034403b8eca8287087c75a822f1da2125c07585231db609dc3cf8ec280ef07dc0a18076854f09cc75d422f843e3ad413c8d8b04c23adc73581890052154c61d8113090a3a34297804d00e6200c13b81b91971087e735821f1d6e099c75d822f1d9642441208df084b309ac7614241855600c41368d8b009e09ac76181f70fe508be735821f1d6e099c75d80310caa08bc768849704da362c1358ec303ee0d44120852308ca11ac259803f1be20aac116885110aa205c1d28d00848339ac6c58edb009e0e62117ce6b043e3adc117824104da362a120c55300d6122c0c4897b04d606e2117c5531cd6099c75d803108f6126c6c58189009e213c84d82df100a3b640058fc706061c9c1358f5b1d8625cc4c383150c19087e0178ebb04fe362c0188655190a32240e08ecb0e7242442498df1043e08bc2428ed10482002c118884d0df2074c16e84fd01be184c00889188483124c7e6422f809a01cc0478803001642540088608843f061c13e8ec281d300bc75d827f1b1600ac32a800f00c63a3461d8ed1092e18ac859846b1cd63b6c287816f01d2087a0e0c02f1d76027c76a827f1b16120404f8ed5005e3aec13f8d8b04fa3b0c0fb802b009a01cc40186f91ffa42540e98c97012207020fbc193030e3b443158e6a83830b742698df11db2023c28d800a813f00bc75d81c11be20244164800b0e2a027c6c581f709123b4413d908f045703b476141f78cd6192434490c911c5027e0e08df1005e3aec04882c900161c5432480c51906321c015848d0b3a23944718fc70df21ef411982b3054e027c40841c1818a00bc6418c870382362c026848d161220820e0c02f1d7609ec76187ad02e33b4484780ed8f463b6a072cdf10576002a03bd1191db100be02d80e5005e01dc6c58481090a3b2c76890911be20aac88c8ed910460bcc42c800b1f8e03fc8878eda80ef039432a802f08f600e4235850f00ee3b2c23e8ed109ce0a04847862b1d1a3b0c76d8e6b006203a40b8821e80ef039432a802f08f6016c1529091001637c4118884d0df2208c86b8ed8805f0394188822b00ee362c0178ecb09420a94848800b05aa09644e7407781ca19d402d802b03ee3b2c0e08df101da01dc326894505ba002c28d8ed883ef00ac072867500b6425c76c87970cee20144018fc70df20504122800b05ba42720e0d09101cb016c76a864901ca07046c580ed03ed070676a80e50cea00bc765822f186a1c5c152800a81cb3b5433a83110456090423d848708fe120c6c58ecb1da208bc01c80e5227e01744268e350df20702117ced5062208ac1208df103ee11ec24384831b163b4401984c901ca02ec5f180cf0bc6105c2928f5c83ef37c4324867500b6320c643822f1b1600ac1df86f90dee094c71a82dd0122037c0318e8d058e07dc03943bf80562502117c6490cea234437c90c90c9638d2017c6751dda38d40178ed50c9220a44a388e3219237c2017ceed1c6a00bc6f890c9109a126c15d800b050219340a082ad1d8600c41178e6b06a6444c76d402fa12e3b6433a805b05561b1424d84b3077e00bc42688510df223bc4388895048a0c8427982dd0a36002c3f28624805f00bc33b8141221e002c76d872711bd0efe33a89471daa19dc32a83be928f1c8c61a49458f2e409c89049438f463b0a49ec7ad1da124ee3d38ed0926309ec496c7ad1d8524ae1938f8e9243106c5c9491f8ca619443df491b87861dfa48cc46908d6245e26284bb0a2e171247bc52510792316009800f02c90206003808083d310a40f441d58b9e07520edc5d303b516560838594916b0f8c6034877809a44c22f8c57b0be11d6647b875880830674020405588fe0152429c5fd19850fce1f283f28987130c42943419626254211ec23d06811d8e0268e4e860f10e418346e187fe3022339c4051549128e2fa84a285b323cc16c45a3885231822b9c3b312bd11662178bbc81db00bc076411d89a20472227c43315090fce1f9893c889b10cc7d643e78526316a1c2c38708320e121d6c7b318910e260178fef1ff10e1e49587d5125d0e16365857286f7145c81243598b62113a189c4ff0a810b964628deb04b322d46f082ad1bc908a6189844c83d304f41f3413b8bca308206dc5711a29032e2f481e8802b005405cc3c708ad02863e680b900fa256a00ac92f0f9a005200fc6390c6618fc3be87651e2e089477d801b00420e141bd8e971e120f340af40158142005421a8433086e107c00d8021003e250c4a58947129a25244a2828f06760ffc06d815f12620eb40658771027621dc1ac80fd02023f0449d413b8f62241c43f8259070e168c17240cb886e10cc4a483ad129a) (ReplayFast.packedGroup 6 0x404409c404b805a3adc02c84611d750106018847b0052124426484c71da237c400580411d6a023c0b5817d00da3a32020c4c5099200c4248845b005a3adc03580290086011412e801900ce06dc46b8124805b00c423d80290cd6015c025880510063f1c7fe807108b600b424884c9098e3b446f8800b104e08c474680411d6900b6018807108b6012c40186f904a60b7402b8029008600b475a835f04de1aec75d8f5f0c9604ac64e88c91c6900b60168eca80e300c401482171db61e847688525092244f4765802d1d69012e018847b00961e5c75a406d81e2010c22d84c9098a235c061404b80ae00c423d80290cc60d7c43b8df10096116c18280e6809700a410b913d00963b6a02bc03108f600a47618057048e3aec75a807100da37c4162851301d901c601488030df2189c3d18e8d1db603c410b85131ebe06ea036c04d08f644c202bcec30d0a01ac18880571be20a2c013803108f6013c7f38eb5008a01940338e351d1a05ec036405780ae0c44342806b0515015e7618057008a019c038405786221a14035828c808b016475d822500523214331825d1d86015c76c80451be2009c358800b11421e8c76d82170a261d1c04086cd0602038a022c04500e33a340bd893d0cd200c423d8029092223dc765800b074e213a022c029008603c401180711da214940cf8045227901c603580310d0a00a42a984a50992085c076405780ae24f202cc03100b23b64131825b1d863ad43d68ed109223b2c578871505ee002a02cc0571da21eb41318ec280af013c01880290a4a12447658857063619146f8883d001500c601491131db61e8c01491131db600c475a80eb0097149402440319d8600a48898edb0c8e010c02b80311d6e098c1348ebb1b1600ac02585251fc222f4259800b02821c5c15688511f8e23bc47286b30c521a22025c2691b1600ac1318ebb00ae00a476880591d1a012c0be8fe705be039202cc225008603c43a5819d00ce0e440b280230c06016428e854680b3010c7f080458dbe030a018cec30052444c76d8049005e3aec13d8d8b009a19ac02b8029008606ac2928fe1117a002c0228031099203c46f88e8d0462023c163884c80af016475b802f1d7609ec02b405984d2015e2438d8a80931e8476840459b160134335802b0052444c76d86471d961c548934031808614944048fe1024a0d7426484c503cd00b6335802b01a100a60148ec300ae1ea476a402980523aec02b8ed5009200a475d8045005a00fc6f880711d6a022c0558d8b009a44c402b8ed50c9220141d28fc711d201dc344871f1d9500b60388eb500ae3b5404580ab1b1601347358031005a00a46418c8701aa37c402c8edb0cbe148c23584911d960c6c0a18763226103560388eb500ae3b540558d8b01aa1e6c76d40d580ae3b547358031005a197c291846d09923b2c068c09f028638d2055c02904f63aea045c0291d76022c13d8d8a8117015c2438ed480ef00b4735810b04623b6c07f800a80e300a41378eba80b3015c3cd8ed4809319ac022c2631d6d00b676880570f4e3b52014c0571daa00a4022908f1db600b475a82751285011602b8029005a3ad413a80771da900a66c580491d6e013402b8ed51cd600a40168eb50622121c0228ecb0e46425c02c8ed90c8e19140388edb0016200c40382bf0df221c4150825306420b743ec87e101c61b2c53c404580ae3b547358029005a3ad402286b10015011602280571daa1d0449d4049805a3ad402b8ed504ba1ea4761402d805a38d402b8ed51cd600c402480ab0016022c4728fc7227e1ef46f882a1007e1334827408b9b1600bc75b8ed5090e013c0458fe70e1637c476c8091035d02ae6c58ed500621c5c0a08fc711ca022e243878c809300bc75b8ed500923f1c472808b00161c5c068408b8c920a944148eca809344fc3de81411be20a8400584cd210900b602b8ed5005a3ad4324808b0092362c24a8ecb00aa428c4144049811611ec0168eb5005e3adc02b8ed51cd600c4024912d1fce02ac40283a51be2002c7e388e90cb6133441e87bd02160a8476d829f1db2199c3858242811700b475a802f1d6e015c76a8e6b0062022c005871702823f1c47280d50156362a06ac0571daa03461348ec30cd2090c24181708157015c76a802d1d6a1c5c578408b805a3ad40178eb700ae3b54735803101560b9c76c867f05ba1924188865b057637c4045913f05560e2442a84b3074a11a400780391f76362c14687c507223a32055c0ab1b160124068800b057637c42438fe681a31c5c0a082ad158102ae01c80d1015637c2068c64901161e0c15583890e2e12cc777800a815700bc75b82bb001605044268ffd00aa3b2c59882690cbe08aa016c0571daa39ac33180ab005a00a46f88d8b04be3adc325885f114e01547658495166102ae0558d8b04be02ac6c5866300ae3b5475b864b10b2217c40a88a700aa3b2c24a82a51f922cc400584b31be2022c44940ab80ae3b54735806d030e3b0c12e90d31d6d01de4968ed080db01b423d80ab10063ff442d8eb70d62035402a800b1db23b2c34c867f0de501b605588031ffa3f2435880550016131c765405780da3aec03b8e351cd6015c7659091092637c401680d11d6e03a47e482411d6903a60688eb7212237c404584b3098e002c449881910aa09841188eb481a3))) (q (q (ReplayFast.packedGroup 6 0x10f43ac42798fae2daa137c0b1004509963a4880a84c71b44360803084bf10e4782425b97221dc45ab425986760ebc6204029828a0434014425381764102123c3d912d1091600f858d09f5090e20b8c7c84832cb43b882b8847b0ecc74e42398f6a3f42055c5dd015507de0fb846a84671fd45c1422f865e113a116c0cf1fc22422115c5d50a6d087e19383e6839f109c39e408f811e2f4a0e0c3c70c8506ee53681bb045a087c04b81c0837708ac11081bb066629a43ea8a6c8377275c116840f037626f41108311027e286453687d50ee229a45f689ef14aa0a3c0668458837729b40e789bd0376260c1048a2b066a0886110822b94561f64536422188ae0f34110822b14d608bc22b8363140a3eb42198a19067610d44f78a6d015226f421881bf0f62260c09887710e7a1f544408a69102608944eb422f844206ec4d0822d012e115c4de8203079a260a116ca6b04571f3453642279f8200547d0411181020442112c5e908f1088e2fd82228377088453687cd14d606ec32b81cf8faa29a20ddca6d13ae06ec0e0c7d9145506ee53687cd14d6088420786e9012e1a9c4de84310bfa1f545348ccd149206ec4d084030146183c41888371ed6241c43381f3039e0a3c15b831105ce15340e087ca837729b43ea8a690f9a29ac1108097137a103c10981bb14aa27bc21986eb08aa0c4425b42238dce033464a8fbf0d550886536821f8fae299a10dc5ef09c607ee2548c95019a1bac2d341f98d6e3f920fbc0130a1906ee50c81bb14d9025e3008437081e025c3ba889e81ef176427b910280cf0e5c07b806702c9073e5f689ee83831dc450c40b785260c8c05b41bb8efe01320d9c65f08c906be3618cda835b178402487be816704041db8f86815f02bc0598022834b00fc824417f8c060fb421b8fa11f8200540ff4171887a023c0fd406d80da3ac20abc43317b5012e2ff804a82ab176430d4143807e1bea055c417107202b47ae80b10155050623288f30cbe1efa09cc7550a8104b62ed861c824b103c2ed84371a121804229861b034a160404b41238bb23eda089c8dd0fd623743ef87d716e5044614983db06860b4c2c2892a821714dc56c873c82131afc018410787620ecc1d78a9681df176c3e340ed8646086a050c601014207fa074c4c711e5039e21c832907822a8a072c023024604a40568c8a81b3105c0f340d59d3a14cc74d40d381a603545408107154d035608081051599034e5628a9902062cea00ac015111101ee00a807a81a3005436e40ab802a228a054c0150ed5029e00a8960814300540aa409f802a254a047c01501b1022e00a85788113005411e4081802a2d4203bc015117101ce00a88cc80e300540ab406f802a4392036c0151f61015e00a84b4809300543ae4045802a04b2018c0150c81008e00a802280431bac25b401f8c02422200ac031002a011200dc5dd0c31005602486330c7e00541c2806d079a0f041e3876518be110c02b801b0042057c31f8633009218f431c8c3f0eca089448e856b003e01c403789370f9a24e2037c92f026201ba038ce2505c63a4a037c7cd1295015e050895c806300c402482270446248c00a805708160b4c2668bf280db012422b40598bae164a02bc049044e088c882801480ab10543b4404f851e0bba026c7710001012e27b861c80930e1c19a8045924600c63ec892e805f08e45cd402d82fe05ec6c2402b8bca1f1a014c37d03fd009e5f19050800300046c580271daa00a41368eb68053009c76a80011b1609fc13c8ebb005e3ad2013c0271d6a00046c58031092a3b2c24c8ed108f619a4014802b11c63ff441380551d1a38d404f8eb7044a09944448ebb128e37c2015c0271d6a00046c58031092a3b2c24c8ed1022224c475d4027806200046c58029004e3b6c29582170a260d947af8085024d009e01880011b1612640244001805200b476a802b1d6a09dc7618c850086011474682611d6e013411080f10c563b440c9822301fa320c6448c87090a012c71a80631112073c6f880890132009c0008ba90fde044c40288030a5e14c440a86f91c6e0dcc1bb837502d203bc0fc8529227a12cc05380a908060a3c1eb404b80563ad40168ed50052098475b862b1da2121413b8ec303260a9c16d86f6808b00a40168ed50c563b440158eb504ee3b0c46a82611d6d00ae014802d1daa18ac7688485009e0114015804b1d6e015c74681ad02fa01cc40288031f8e3ff441384730cda3b6402c8e3509aa3b2c07482671d75016613383031d76146c0a0800a80af012c75b8225005200b476a862b1da212140278045096600ac02180f104d6019c76180230326222c0208089100a200c4038edb102a3f1c40d88952226124c76580571c6a13540a1806f01a613bc3118ebb062a3fe202bc22504ce222475d91011be1012e014802d1daa18ac76884850086012c76590910c1237c4005864d056a0ac2025c02b005200b476a862b00963b42022c02b005200b476a862b1da21954021846909263b2c0228eb7009730ec33a8e8d028638d403181c0808b00a40168ed50c563b4410b8edb04b20106327802b11160d4c0d9402d805200c401682171db601042488048808300b4018868500d600a476584a50096149489e8eb4805b00b475b803108f60104765804b1d6a011412e806500ce3b0c71a8e8d00aa) (ReplayFast.packedGroup 6 0x10ae30e84118b0213ea068c97d13161f340688097131103460d284210822175c4c48bed081e195c4c580e1017e09e40dd897f021e25cc3b786eb1b9603446e441a593161f344c4840d0432069403e441192fa10443e6898a882310844c5898917da025c2088981037625bc4bf8973037e10c420cc4a90dd61062210c98b0faa261a20cc5cb0f621dbc27f84ab0f9510462fa85f915610aee15d85230f7d0fee1ab898a87af1f3455a40a7814e227a1d8c40f0e010d5e3e68988830b36dc332818485c31a9c170431787ba0a6426c42f385e625e2189c4f912490c3e06e8cfc85bf1f6416f42f78eb601ba179c7d913150bb603788be85bf1f8455d42db852610e416d42c992e60c5c4bc427992da028c4b84229930e1f744c442218dca0ec20f7c1ef0a6d083610685368423166c4004207993e2f8c0b040498092081a106c101076e2f02024c7eb0091082e44d83fb084608a2024c049060107be0808bc083932d242378b46831704d43bb823a8187221411d40938dd6309a024c2fd018601240498c748093012410582f68093072457280c30fae083421581c904f215d417e80c300922cdc3d782ed16d2430c3a78b29031501262e483b700922da4082847715aa1182024d0c31b6e1ae42e4804905da04cc308856911b210b47b58b2303de0314227420d83920bf410887af0376106c17b8a6503d20832108c1c905fa106c0dd82f7141a11d4106c7011441030e06182111991030e0e480c30fae06ec2af81c905fa181418a80bf041a1ebc2c88bef17d626a42af85ed0b921084418883511760c3c532420d9352157c2f685c905be20cc46d82f30c21030e06182fd0d9636dc10682110e620b22106c1c9041a0bf42be85e10afe1d3c3658db704421f5c5658b6902060bb41eb422183920bf42be85e10aba15fc3a786cb1b6e1f5c5cc8a0d14ca0c4c4d4420d84f20ccc11040c385fa15f42f086cb1b6e0724302855d0b221064208820d085604cc744877b01861f5c565835716d110462be85e1039218142c8855d0fae0bdc3658db708220724099872b02c63a220e7c135039d122e09a8133136112261db89fa88ef1d546364473939a183c4cb44218c1e10840ea87af161d11b609a87730a7511862af820b183911763b98ad682230c6c08884b0889f0cac3788bd0839331d418081c9065a10d47d682fc870f0924144429b931a028c4d540e5870e0392088c29b0611001e003811088571f5c3f58adc882308441058abe85bf14dc3078af4858f0ef420842bd894e07863a982bc8393072463a82fd03c205fc16341e183921f5c0f041c983921724103c7d714a107263eb8a510fae0bcc63a87d705fa072421589a918ea05fc65b82070c2223647b582de8857028c3078837106a20cc45588bb11b6262c10386110b42167c25c86a71c96336c2f0874f14ca040c43041c98392277a210c1d90c1e2c420f8c131076607c21f3c3b70b710e164ce860f13a50c564d480a313bd0a5614a838485df1404177418b8bda0f9a0b3c167031502ce20080b2809f0c5402740a188760282016c17700590efe21583be883307240dd40ed852603b2208c32515790fb61e3876687cf171c2aa43d78abe1082044c32b01110efe09a894e86fb080c668436594b227ac3728a5c853b1bac4f440cb895e0a72019c0330195086e142828b006e021a0e4cc7508860722088c2930221072663a821b0392123c17e422593ee27140668a5c840f15d44c541c998ea086c19981c9126631d40e4840b04360ccc34e820705fa08943eb8a65141a26a412c8a20839331d45cc821b18ea102c10382fd044a1b2c2bf81c906ca1a5437e837c85bf0b7c4fb438986b63d02180c7d706010b7e52e8c951389086e63a840b065e0efc103838904360d2416f43018fce29da10dc30121a20f5c3ed8a59043629321ebca7714ba27141118a50877f3e2407043b58d1e00c212ac2750c420b420e4c8bf0f82178486f411184aa04440e483f482230d1412b811087631b8c54943ad813217421d3c6311f350e9601c808700be203a1ccc2170371029e5b680a6872f019402e828a814f10dc30181c503fe029c04c853c831739846b58d81031636121c4c3ed18e90e1e0e38fc2817702ec5744385804609bc04d437d866224a205ac41101690b66232865f05b10dde1f288f885df10642d585070f860bbc45f43658c0a165c1b2437580723bba1b2c1270ace398c1afc58b133e26040808a0286bb279464a8a2686a732844bc4351877223aa1a1c4171eb90c6e34f8305813212c2083c31b020e0c1218dc10706350c8611a83311ec10c6e1dc83b515290c1654e83b7165d0a5e5b38b350ea22cca058c41703860fd414b82930df902b63f089c280e302b4058807086070a4c1918302819700d406542c3803a14241614303882e2a42137c0ad04dd0bbe368876885b70d0c1d6420785b60bbc17b820719910bde3eb89c485df0b6c1778303060a1f9c17b4305844a07843e889890416270a181ca3b05dd0c063f389c085fb1f5c3ef8a7885ef2704105898685e729442718a5c85df1fac3ef87e7146211dc51742ed89c6289a16fc2df14f21f8c53b42df8fa21f6c53a42db984631d2164c7d715950b1e6648211058b1f5c4c542bf849a0a1a15bc019001e04a2159d0c300a236da158c19f20050a9e5b0861e853f)) (q (ReplayFast.packedGroup 6 0x5c60138cdf013f10347b1404f8bd2070c8618db721be130c0274027813e3fdc01389e1013e3fdc01381710f9a28320b8c171013e02a47fb8027141626bc5068f5713f2030450042418f9a2cda0d5c7d9168905c604f8ff7004e27ec0a5c7d91419027e0138555009201bc08b8a7080df01245034027804e052c15881710152072408c8b2b0fb22c72013c09f004e1d5c287814b056217740b880a9029a18043dc834b0a5e1d9c12081c9048e0e7400f819f0356400c0ff83d9124e13dc18c806f08923c2204fc50f056217740b880a9029a180401387b90696105c04f8056829710bc2978171004e0ac40a680a902961ee41a5877f0a76090c0e481190ece0a5c5b48b4b15f22d8c6a1834c848705c4158814d015214bc013853b0efe052c2ee86010f720d2c28787570ece07241238f1704860c621bcd00303fe0f6449342478bba02a4300833704870e740cf900303fe0f6400f84f7124d07262ee86011212091c7ae414b82e2009c15885dd0152053430087b90696105c02b8fb5013f090c7ae80170296027c03287e10a5e1dfc3b382970a763c1c75685351e9616340d581c906f23cba217c7e1004d0ac601387b902e2044c1e68cbe80df2c8c3ea8b20809f3fb40374027809205c401389f1015227dc3ec89e4804f05c402786010bba009c217854d08363f042ef8657113e249c158442f804e013c0b8842f003e2d842a3442f809e05c4122c2450739009e0b8804f015218045188fc11f4228cc3ea839d003e36dc517819f16c21b2c01381fc809f01240b88a7114e6013c3ec8a2c809f0124539842f0bea35dc52f8fc101fa295c375876f0eaa1f2c485890d121e22343fc88691f0a10942e5812f14963d647af8ccd018a27640278a6e88bb1f644e2417182e21f842ac81e50abe26ec0b8855903ca157c297840d027e1dfc1a587b90ece03843ab855d08ba39522afc559081a04fc0f281710a5e1dfc1a587b90ece0ae42af8a6513da294c0608a168abf03843ab855d1ca90ae63b782b88abb1f34112455982e21f34519455580921f3453945418f9a27da29fc7cd0fba29da169c7dd145d05c6169854102e10b4e169854d02e10b4e2aa853f02e2177c32b8d771f423f046db809d01fa1a9c3ec8a5113be299485f85cb05a515560248c8d02e115363ec8a788a8f1fa453a45418fb227da29fc41902e113363f48ae688331f643f48a76843b1fa45374171843a319c0b84357809229c212bc04913e104f609e87771c4d05c610e835704ae13344fa8171043a0d5c12b84cd081a04fc4e1841909c6241450f44cd9f52133437444198dca1bac5c7435782e208741ab840d138629d44fa81bf027e287c3708a3b13b90d5e51d81a484af08740b8840d009227c44df813f1436030452b421d82e2087412b85df1461095e7af8319066e03844d980e313ca289c0478f54843b05c45188d77136610c40df85f5145227945128419144d05c610e8a3314f2179c82a810d18e63d7c2068ccd060201f47ab82a702e2233c20f8457062229744ef89c513ee29dc1ab8a20843b29e40248a33081a04fc0f281cb218614fc37f87ed122a212c1a58c0d009205ac10e82568a7f36dc86181e5069628ec0284397809228b2180c04914e50b4e43288bb0b1d095e15c8000800f0a4c21c823900ee0c9c14984390472150412b800701020b4a17eca650fb228a2131c26317350b164ce80cd132101261808c7518ce0bf41628ccd0091086e29f83970435138e27189f48a830c9c7cf4211876e084229dc76f0ee62d3a04fc09f03f911b62b2846c894f268c25342bb8bc20aea216c5fb0ab110962fa8d3a85b7109421641c7838e0b6a024c16b00910b0e0e382c28923124448c407b80f63dd401144af87ba11021b8c371055f328c1578be086e33bcc1b88f0c870f0f141c3442d886210b45914315862a29420f0c9a90fb2265a0b8c3cd08a5051625481e0811f0d9437586e313e500a66398029028a023c04f4029887a05c40ff810d005216cc25742f386760ebc179445d8ede11721f9c3f30d4914c639b8db68a57092c144447388e6289228ec7230f05146e8068c7e8a2710d47b2408985260c8435e808889fb2e340818ace89df0d8c7744413827a104a271c0cd14b5134e412828a898b2db467e42b98ee62882120c77f00020ae43b982408973080c11544278676109c40990a6896f10b440e44b587b6419a257c3db01f512ae6cd8ebf030239d2253ce631cae05f46b544a39b46120c10a4499808611a2165c0f1205d062e0c582cb05f5123e33e8030891b13fc3c08bae831717d40c5445988621dbc1b043bf8772182a1a6c3ff051e0d3209ac28f0ede1162061c5f5077e1ddc09a80c283f717f40fd42118202065410881ee88c310c409e877720960bea108c211105507e67f281f91a0a20fc3c5846088ef04c41d980da88c321e405942f38b2a1ffc1794357819a1b9c64d87fd20d10d3637584a28417082c64a4237846e04aa179c40118210ace200834d0eaa2fda13cc34d103e16520d2c5e91efe35dc15940d1930a0bcc0d2827901a2262c1ab80a78e0a17fc3d98bed0bb6029a13cc0d108c208a20d2c97d034a262c06884210bfe0d5c4bf8bed0cae1ba409680e1021e25cc05f82790e521bac6e444758076195c374807d193e1cdc467845688c317fc0968411113d) (ReplayFast.packedGroup 6 0x3440a781cf14ea176c02c81d1138103460a780591382073c53a857b012e03420c3c2eb037501660a780c3130e077c0d28059037603442078187182627ca0c3c0d114ee030c4c38f57030e287202cc0c3130e053c2ff85830c3601640a785d701a2030c4c3825114ea29842ec8a4d06fe28ec4ed41df934a008c53b81bb04a20912061c0c3034b073c53a40db8a02142409440c3818603460c68a2e818703440dd8059018615941db8a77086205ac0f580db191e1a041018a1d0efe058c4d286650825036e07e81011f822692061ca77081e29840618c4b143903460a785ff01a2080c06d40d1829e17fc06880db934a0e0c0968b610821034602c814f14ee168c50e81a508660edc200814f00fa176c207834b0a1e310406d869521be0ce4097804507820e8202cc14f141229dc2fe843101a2063451781df143a073c53a807d0ec2016453089a503d206ec1288987020606aa128c5ff0b06227a02cc14f01a2077c50e818d145e01f4504876114c207a40dd85ff0bb629dc21885fd1efe0eac1c1898701fa01620efc18d145e055c504418d8fb229da068ca0903d6053c068843f04120632068ca77029e28bc068807d04890346517814f03be17fc53b87cd14ea176c44f812d0b06261c10189a516c20342122c7cd14e9077e53b81bb0ede1d3c50481eb02ae287481a877f039e29d43b08a61084a230444681df130e058c10183b3134a0d8c74e41df8aae13fc504814f1fee26942e78510839f1f3453b41a585d629820c6d0051fee261a0c5c5db112d061e0608a5882ff1fa4424411387fa083c68a40d78652035c3ea89f681af0ca419a89f2815f0e343748113015e1ab40a740ad881a17a43e183ab03be00ec64f80f3119e008c30d85ff037501be206806f1826095a037c06f01ae02bc05480b102fe0cd4056417f834a0ebc0df830103c21ec4213813108ae0f3405040d78aaa0d5c2f48479015b053c3ea8300815302a4056817f030d02b605481bb004602840c68245037602a412881a504ae02b43bb86eb05f6062c48680d7110613440e7806e84a302a4180418d886e103462f8453065a09140dd802301520ea405081a5015a0c040a786e30316309c06b833b09a201ba0c3c3010f9a0d5a0c1c4ab030e36240c18d70830f061c0c68e66848b103462542438936401a120c4bd0a79087619f8433077a1de4128839e81a317fc2154049809203420f0c0490d51075602484f0834b012450d414f809229ba089c0491495037602484f281af012452f40b1809226fa057c04913b102b60248a56814301244c2409180922e12041c049147901662a981f0804b08bc2524007800e30b41918025029e0752012c323000e0fc41498f8b185a03b4124843905ba117c0488077034a0d1411c80b10816087439482cd0e4e0a1c14283c5015a035c057802502ba187c050860101060162057c285078a0a1c2b686ff022602bc1218240815f012406880dd015d044e14380830142044a06ec101010e00d46e78e5f1cba1e0c73240ad88720c8c00383f1052630b404880770472087416687270e52102c22f81a5068a02c40768249050a0f14143856d015a037404340ad80920a141e280d107520a1c03583f70226187c2a98587015a078415482fc845f161c89e421d8646001c16a843907e20a4c616809100ee08e4205811306263f22048c6c70da9001e19180ed012209140e18417045e08740178006845f08bc12240ad848e0824056424794661f34518422f845e01a202cc0590c39053e205806980d2053a122c0ed007e4112120c2411591090e3ec87e115a509063e68aca843b1a9c3638003000d0756149865d1f1d048e2c085ff024506ae2b881f08353080c0ea41a58f6a1edc018419d870a29120b4c5dd1195050e364813b028629ea0a5c14b02d105c62ee80230f5606ea0b4c38906b63c8c3cc8f5082971d3c44c835b1e861e9479240bd812a02f2067c4c9019d043651d810c822f01244f88a73137e211452b410d804606ec08685830bfe0e0a086c113009217a42be821d072d008e011802717ae04340118ff70225043608b8023804e05c408682450426008c0a587cd0fba2d0a0a5cb410faa2d12086c10d004627ea086c023029502be05787e1035502be1208b34813f1b8c2304023804e027c01140798f363d0a014c58d08a1008e0b885dd0a5e008c01481190b123ed486085c30c3e186c2d990710992197c01f8be3193e11a40b48495036100a6014805780ae1f3414c405794661f8453c402982e200a401180270f720a7c7e090c30cae03f43a780570fb226cc507824707fe273202bca3307f2090c1238a208053008c0b88027005201a402b814e80d31f8416940579f42430c6db90df05823f0408690c31f42015c0d282a7015e163474788df035214aa02bd0c31b6e19647e08057064601e41258c790752067403480c505621f543ec8a1d11622b6a158c2b11162133456e42b1943a1fa45a7402380461f343f08a328047009c0b88023052f0a5c14cc7d914610a5e2a68b72829f053c3ea87d916e1053e5b987e91729008e21c85dd0386106c6bb8fc121ce430c6db810d0cb21da41a2823905260a6418b8023054e3a3c0a7424786760ebc64c86d2848b0eac0868115086a079410986e900fa3be42218051119e0a9a121ca79053e2712014c0290489)))) (q (q (q (ReplayFast.packedGroup 6 0xcbc052419581060114010899903322dd43078b010cae06520cccccd032b1f545bd412f809a26d47b4897b00422664022812f030f156c51c412f808a3da4010899915562df45c581030dae0f4c1e88b07025e28440d585fb16f104be1638b2705460c441998b87176e2de2026c157009a0782022c083025e011404b89b4808b020c097807d0e9e20d445d88311ed63da40108999008a1ebc0ca8aad16fe0b3408185cf0a2a167c7f28186832b04bc02288311ed63da43ea815714221ad40248ccd15510116097840f008a20c47b58f6915322cfc35a8a110faa1c04504418782ae2842097ca43025e061402288311ed61f3459e8adf02ae061a097c185106a20bc0418601032a187430f85d7025d06560418045030a20d44178199025e0bac52181e102ae1f3459e412f8aa6020c684812f1ed200844cc859302ba150c508800107661dc40ca810316fd06660418831008a34240978601115e186c2eb8199148607840dd842502ae2cea0ccc0830c02095c041815d0c02186c2eb81551792066439884fa8333008405280bf1bce1e746f741859ed225ea022c045067105fe3ea814e809b0bac04140459a6a020c1a58835105e3da4010804d01a6049c022876702e71a84734404586963da401081270106034c374807d081e195c66685db0d861ae486f8769009201143a283b702e6164c05280bf1bb61e446ea41738106103c37485db0d7201147b48ccd0092195c223855302e5013602683b102fd05ce0ca8199025e01ac7b48ccd0092008405280bf02e505fe04185d70042266441a882f10623dac7b48aab02020edc0bf86011a122e8c30d417f97122b7c7b48aab01060f2c196404d809a284419d8021133210041a5883510f6020c7b483af04b205fc069830116f905fe0268a1101060d2c41a887b105e20c443f8f69004226642eb817f0092040405985730e9e01f45c085ff0af61404296854882ff333427b80f71cda2b7c3698b80809b2844041883510f620c443f8f690042266412c87530166012455384f701ee39b454486d30375009e521822309810086013840d02fe04fc0268aad1e52009c0268aad004233343ea8aa8809b061469a8a43004e05fc2198083075603f405482e9081a10c402681bb1922323a026ca43010600842f385ff009601343ea8b86830b009c05489b482ff0084013808301520ba40f085ff009a05fc5868ae082ff0084013808301520ba40f085ff009a05542bd85830aa628441d580fd085205fc5c48aad16fe1d442e683b3026207c40ca859f173e20b20bfca1108520084013808301520ba40f085ff009a05542c18553075603f42fe81f11e5101365b0812c804f403c010817f16ba177c431402180420ba405490ac8043403c511840d06723aa44f3808306721034754804d004e008452140278bba14c40c2861f1a7206ec0138592804302a419c804d066626d41888a3700422bba026c0a9136a0cf4206808308aa10cc50885dd1486079402682eb03c107960f287cd16ed07960f284a901821bac2168e1f03750cf619c840d1d52279a19ccf4d147d0136861841b08aa115c21983631422303402642238faa3d1a0c3c6b5142101e60c3879d0f0e01e20c3c1871ea21e447a041878f1e1e9c7a5409195da195c50440598fee061c041809103d60ba44e784430cae279c02c8223146d07963e68b78830f020c04887d90faa218c57b865716b9024604187cd14821f6425981eb05d2024441f81870092288c7ab825103c1061e0f582e90796061a048c083096607ac17488330c1e26643e6809103ca0eac03e852705d61cbc0f08185089907963ec8a228123024421881eb05d2134459e87d916be0eac0f280fd00920edc647832d85d62e020decb39037a2dd2069c0fd0756034a180c93500f90a6e14d89b682e7373c6a581751b9904960b98048814f16d430d40978c0207142ed87b31a12025c48886e9014e187414284bd0249083e104820f131908ce2348cd308cd07863bf800104661dbc3b98b54808f337c18080470f9a0d5c20787d50e02053a023c7d50f9a011a050c5dd12123d74574805d0401011e023814f19be319c050411787923ba2023ccdf008e0d5a058cc2f0165011e0a78047081e02c421b806f866a1152023c16b029e07ac66f8357022e011c277806e822f2fb40f581e1022d0c6604c80c684833254080852082b30fac0ac40d781ae115a10ac21509020902189c1751ae10bf609380c706790bee3188ac285a71ecc03442cd8ae22dfa082ca0902020412165c7130e0e36ca160c0a313a90ac61e383668553269c3e689a8854f053c3f487d514650a7e574907a85331a2c1da42858c2a14f212bc8a50c3509163b3812706be407473b41098d9e0422120c24108fe36a2120c47d042b128c2428214845f1f0c03441f78a4a0b2a0f4c5330a6a3a9a0b7ce8b1b1205bc7334193845e3f220b9c9a302e506260c98e8882e7129c0b9816f03123a220b9cd8502e635d2077c65f01dd00ae07586d90055077e31b81f683a303342d384b6805722f423386fb0055073e2d688f0834b0edc647418d8202080c5b741258c0204b409284fa820b28240828ad0829f063453b814f00b227040e78a750a5e025c3ec8a2e831b06ec0a781cf14ea176c3d98059138218040e2818d145e34240928e4b025a227c12084fa81a3) (ReplayFast.packedGroup 6 0xa76522829d14a10f2e25481d10a8227d21e0c0d300010ef66ce8d9f025e1f242258b6486f317743008378873b0e7402343b78976010c29488c2803f007c02343b5810e23142bd83a4876309fc1368308874319dc396906c872f0cbc2764385870a011a1c4c027021d0e16347814f0fba194432990790d1e053c108c7d514f104262eb804682031c3c06440f7840604cc2fb8565021204041db80f704220f54416878718a90dfe1158daa86fb0bec03c40419e8a3c9c77b8db300823d4a1b2c365048609646d543659b5e095c79f43619e8a095c6d943499fc2063212dc34904b50d6e12c8d82862718bc23184b082df05bc189818102da35f2189c3131cb50d5e1218d84864b05ac1af430d8bba011a168c049084233341fd425d864a10d4149840b0eda0c3412e82d085930b240a7435384ae0dc21a8c3d921dd0d3627c804685bf0b7c489433fa122095c12c8e4485ef3e3476087991d9d008e01181ba812b025419f418b85ee062a1a5c2591c5d0d263b9876f16b50d1612c8de8867f12fc25841bd837a26e219ec4f7008d0ce62c680468667038406f80631a110cb6272814e863b1ea479641098406042206ac0d50a6a14e478f417d9b023af40be8e8682f305e475281751b5905e6000818f02f235fa13cc7cd14b508ee4e187cd138900a60148047146608ec13c831d0f9a0cb4518427980ae011c014823b04f225e42c4832d91da0a9a13cc23b0666265c02385ff037628cc3b78601136617ac0998565040608443d789fa847700a4023809d054e13dc11d8a2900ae04ec291861e84770a9c01480470bfe06ec519823b12f2008c4cb87cd04f228c45f389fa805300a419682a680530a9c51280470bfe06ec5138339145208ec01489788673011c19989970ba60ce44bc85ff0376289c014c029025d0ce60238601136628cc21885ff03760df44fd83378f5e015a199ca330f9a3e84518432d808e17fc0dd8a27066628a41968587025d0cce02385ff037608ec4bc80570046195c05f432d808e17fc0dd8a27059a13e4097431d9452011c2ff81bb144e08ec4bc858d025d08ee02385ff037628cc3b784ff0c0226cc21887b1037e289c2f5813306c2080c3ea823b132e053c46088c70ff2211c48688530f96015c26b85df111e172c51243178e86123a188c40b027d0ac615884711e950c06014804685d31eac2d5844485c71f344e1415b8072119c2eb815a85af3c441218f0e859b187c02340a78b5a029a163c187029d0ac629a85331d59037623d80dc804313a401042a18ac60082132c56100410966243802084af1214010424389060082115c4810041088e23f8020843b11f401041f18bee07c2057c6a7015d00ae20a802a83a317ec0e84217840611da10ac293062d069e24b81a683ef1024158419f833e07da107c54504c9081632a82428317062c02341f9999a11d20f8c1bf0919044604c811083df195424c41e989c6270a0f2c5fb020507867af8336821715bc01040b1840604042148131016216640fc40b1876e02c40f7878b0215015645f80550f7d07664d48205146506f65138205133906c60f48ea10a723d0a0d5c2ad0c9a0b8c18e886f10da22b437c82d6835313d402341a7809216247ec41a5839a25b20ccc5d905aa069c267408f811e053a09ec04509ea085a061c5ff04ad02b60b580ad0096103475487d5018502b60dd8777009602a41b98163026a04cc2ee877f0faa1f342b283b3029e138c7528e9d0afa177c1b18665015904d6054837302c606ec0258133026a04f40dd80a9029e084c070877f0572389a09ecc9b10821fe442187fb06e617dc0cc813d0dfe1034609808e833317dc09984df0c3e297427480210b0e0ae411d8a64827b297426e85a508d904d63ea81bb01520dcc0b1877f027a053c10980e081831f3c55a404b93161f544c58135009202a42ee896f029e084c025897312fe03040dd413593161f5409a8199156d04d60a789770092177402581bb0152084c0878f5f081a10cc22a831112e2262c09a8972833301245598ccd07ad065e1dc8488832b083c4d98203132d023e04783650dce27da0c6c1b902ce0122092c1b10249061e3438020830b15941dc819682e713ac01040ef9dde03bc23441558bb6011a097c46f0041040e2148131031903de2b283e681a70ae40dd40d18996011a052c601008d024607b804681071c140234059887a01467738046809b0d441a94045894a085401040278aee00868078a230106008417480971c8d0086041804d012e008407b80268043020c0268097148201440268045004226640ec80a50e621f74068405180a201140108999030e020c0268d090c023da402481550b2605742a18a110dda0002028c0510106013404b8437008a3da4010899915562df436b8aa1160d0146041804d012e3da4010876701a6049c0b9404d820601346668338809b26d402c8083030a040c097807d0dd201340228021133201440de86ff0ba6183c29b8090825f040c04183490542061402680450042266409781bd0ba614dc59f87d5012104be0818349136a016652180591469042608081a48207061402280211332040c1158a40820727f4026c04d136a3da4097897b148610c42fe808300fa1d6c3748045004226640ca81030dae06a422c81ab142206641a48109043a2c0a0ccc2a30042)) (q (ReplayFast.packedGroup 6 0x19dc1314025808e0094077417382e6027a0bdc17d005b05ec016417d82f605f40c8818883eb011c2ff857b101d05f60be817b19e907ce2f98c8083d70a3414383cf0492093c82841e586560924269821a805b00b46bd41899aea239c0be40079ebe001a0bdc17b031e258a0bdc06b02fa05ec0c441db9fb614f20b9c173029d072e1c28f9c837f011c2c1815305d1045e29f80b38f9a072c04f833518ce02cc08b84370e623d94062835f203a076a08bc7cd18ce02cc0248407138a288410b8a6481670124023809f0ba602cc4e2809d040639b40dd81630266159410681bb0266288450680d30efe0ecc1e38e9c8167011c2eb83350c0210dc398910308aa3d9417580c509be0f841a080a3057a283204fca51013e27fc0f28a250172266c0f989b7008e1f343ea8a4f029e1ebc32b8335148e274415184031426085c08b8048813f027c0f28a24813f027c02481bf03e626dc52885a3016506fe0f989b7008e027c02482031336177452881bf0faa34e404e814e837f07cc4db8047013e0124101899b14a202b4059ca130f9a10cc0df8a4e813f07cc4db80470166291c2c48a5103d606ec3e68a4f1eae187c509809d06760ebc522809f029d07ae0238a5104a207aa059c1f514263d5c1e180b3149d07d60fa8a4f0f9a29420fac04704a205c40dd82f3133507ce52881e5144a011c04b81eb8f9a293a0f2c7d914a1070619a85c11a1104d63b78a5c82070b5406240f784a2011a062c0f7018a273207bc0f70376040c4ee89df026a06fe20783d308a905161758046826b277c21b89ab008e17fc3e687d513ba053c04e812c81ef03144e680f71392277c1e383d481ef03dc4b889df0faa319c0a740f781ee2774081c7cd13bd03de023807d012e277c4d580f70faa263c0a785df04320eac04e90e71dd2327c467861e81ef100402380f70f9a26ac04b89dc818b1f644ef40b39dd214fa04ec04709ee319c02481eb026a040c04e8219042602e411280b3015a17fc175804f037d02ce50a80cd13c5027609a8103018a011c27b8c67009202cc101809d066a2ecc4c884431d52014c2574135808e13dc63380490166080c04e833509be10cc0ab8d1108aa3eb420689a7133626744c98145131d040e02384f718ce0124059820309be040c4d4899b133a26542fe8431095204c40fa88430ff61374375899117da0aa2081c1030166011c27b8c67009207ac1a682190756084c05c803b03f2038409a82eb203a1d9c15b90531c4a2ba40ba8d66826b06ec09a812f1429040e02384f718ce0124059820303d60d3407e810304260e0c07085ff0376058c3034103869a011c27b8c67009202cc10180fd014e0d6404e833509be26a44cd899d132a17f421884a9026207d442187fb09ba04bc37581bb132217fc17584431d52144c1af80bf07c20bf46ea40fd8542042c0dd85ff05d60e0c4cf40b3866a115c1e3809d0206011c07e805309ee02fc19a845718ce07ac1a680b308aa3eb41ee81c108820c241878d4d04d60d120e0c1eb01c207046e040b3813a040c02380fd00a613dc05f8ded066a3794633804903d6137c21a843301c20a746e0822505ce02cc2d189e081fb040c02384f718ce012419a834d0bba10341d580b909b2115c22a80fd189e0ea420f82eb071606ea081c04709ee195c39581e508160cd422b8ea9078e040a0f2c1eb042602e407080b105d640743b38e33038306fc11240b18efe0f0204ec335013a070412a80b08383011c04e821909ee319c024833509be02c420581e50382080c22a89a9133626744c8843309521bac1e5899483830794023821902062a3c39981c083cb102c0f58bf912561ca412e4103808e195c27b8c670092137c39581f30206297450689a914f2079451041f38482266a081c5fd016607cc0fd899d1402040c52d41f3932227d408189e0837f1f3427140b3942a07ec4f140b1808e13dc04e8219062a319c024833501620fac4cd89d10406100c0f9883f106621e40df870909720fc403e840f0e9e1c040598a12837f07cc4218869107e291421887b1037e0a8c44e8a1313d20a74147884507020bc21f5c0b1008e13dc04e8219062a17f4633804909be0fac10185d3014607cc4e9883f108612a441987fb0a6e13744e486eb113a271a1f5c04709ee027410c8315086217f46338049066a115c60583c7132a1c2409887710d6e07d2058c04709ee027410c831518ce012404e821901620fac5f683f681630cd422b809d0432302c1e3870907f2272c058898e87f3028c5d987cd13222fb41f843f78f9a0fc652789a7014627721dac05f07690bb62ed82ec86bb0d748708472848329144ff89e90482293a1f5ca45019a27a21f3c19500910f5e09781ba87170a841c543cb8262074212ac40b04aa115a016c02d1b310db67e08c4f0a9d08d605786db001507c62c385250a460db20bcc1790001075e20483c7154208d41b481d7072d02e602383cb1fee01245288a5d01720eac0908a650b9612a405489c50bba055c510813103e217fc69c861b09be16040e884fb042627da0f8c1bb02c61dfc0698c6903e10f2e1e5821302fd0f2e0ab80b907ae02a41f380471fee01242ee87cd149e270c50f80ad026234e426f83ca87cf29743e68a5b07af0d8c1eac45707a70cd40bf40b9913a02e404743d184f2297205cc3350171) (ReplayFast.packedGroup 6 0x1ce0cf8027051e01cc05a852304b207b2082c2930e8102d6074800b01d6033c0008259179e2f346af8d910e260ad416180431ae605ec0b681cd1afe263c05a82d9064902d602180f3015612ec19e85c50a7a04141518caf01690b0e12c86fb03db1e6c6dd419f804e05ac7a181ed1b6208ac79c80ab000205d40c08ea71d02067c292804301e2033c46b41ed83da009c7a18039117a139c2928ea7059e3a020f6c16b05863ce401c82c51d4e021c67e80611c9a3c0c26a8675000205dc0f68f251ef609ec78842cf82da0002162c02706aa3d0a161c0271e8600040b580ab001600e484784e719fa1efc7a88ea702fa39343dd81ed1385090e12b82431b610af608480f30a2e0a7215bc0f90212140414e42a38b7e16f428c8872853b171405b802587c2009209dc52302750a562828592852700442e8429182f60c64036428f9b5a09647a1423184ca3d0a102c25906ad076607c83a4832b06541a740fb851e08c407d806883a7230c1028043037103ee11881d302aa0a440f380fb004606ec13e827f0372076488982f683b31dbc0ec4291851e13ec13f827d0372070626381c0846309f413f81b90cf2010c461820d04fa074c33d80d3189610cc7b341bd837a0764371814e83a70a4414784fb0522074c33b867905260a54848823104fe357a14ac27f1b710a4e139827f1b21074e12b81d2846312cc263800b0d2e193411882b50e0623f20e9c67903a609cc77a41d38cf219dc33d8f010522424470c828f09f63d24263800b0462213437c81d305ba023a148c67905220a4c115827f1b590a4e10e82918cf23cd412b827f1b4d0a3e39c82cc850b036c25082cc80ef036c03b82cc84c703e406d808d016d01de10f808d09f500c6018807707e50986162898c804300840a741d983b227120e0d113049d011e0e0804681fb03f4023425d85da011a12ac379008d09467d58046849f41e4023424d876a011a0f8c1f1008d056e0ad804684830ccc023413d827a011a0d3c1a7008d048e0918046815b02b4023404b8096011a0ccc199008d08e64708046814f029c02340c38186011a119c285008d08be11980468037006c023422d85fa011a050c0a1008d025e04b80468327064c02342279a72011a0e7c1cf008d087e3d5804682d305a402341c98392011a10dc22d008d04b6096804684330e0c0234217913e011a106c5f1008d080647d804680a7014c02341f99a12011a03ec07d008d07d62e1804683e7440c02341e78c32011a0eac6e9008d071e32b80468323086402341898e5e011a0a6c14d008d05f6801804682f7242402341719cda011a093c201008d03ee823804681f317fc02340f38c26011a077c57b008d03b62c4804681cb161c02340db8b06011a06ac61d008d02de30d804681571854023408d8bb2011a045c447008d020674f8e9903aa389a039c22304b2369a02ec0a3132d00ce02385af0b6e186c012c04700e616bc3d980250f5616243b3803305a6198409f901d01a6351a012c047004a15ec02e83e908aa01bc1948c4b01c6023c3bf80d31a81009601280730f66049c3b3835f203a3112039c3e90f6601cc037805680e70fa443582d280671ecc019833500ad00ce1f487b308aa015a012c047004a3fdc01987b300ae0094040807307d2114c22a827b066a09f41638c7b18ba05d45df4081808e1ecc1a684f5017201a2039c047004a3fdc2d78f5d03ce0fa43d980151dce01cc2c0834d02c6055c0344073804a13442d780cf03cd00962d78f5d0a4a009202ec7b300ad00ce02387b30065009602385af03ce3d7401d817120a60adc24f80470f660094019c04b05bd00963d98767004900be0468046804b40740f94007808e001c08685dd060609241258025043e00cc2ff802f175618ec3da805d00e615ec161812880e7011c003824b049202ac0868025006600bc5d5805d1f72141c222405d808e1ed431d85ff043e105c2ee8cd5058609ba017c0470066001c12582490606043420b80ab0bba00bc7ae80470bfe3ee4045402f808e00cc0128657000e092c181810d082e15ec0178767185209bc0948cd48067011c41c8047000e009402e80ab049204340b1821f0092092c221841704de01cc01983cf02f500ce1248269006501ce0238657016e00be1268081173609840178072816f142c1a3874d052203ea02ec2490efd00960238007049a092c12483030886043420b82930156070c08383cf004a02dc06a85bb0b7a0fd417f82950a1203e4285878500b9035602380ab088602dc0038249049a092c20b85dd01aa306411740d5808e04341e78107082e17745ec804700ba17fc2a840b7821a1082012c10d000e092c181841705260f8c1f780e50049017602e81ba8117036c2a540078886001c02b4033820e022a012c047082e2242003c047000e043405580d5016e00940768b0b01e23f02012c047006604342bd8581004a021a076c047016e0bbc22240b7808e043422183cf020e02dc02480ab0376058c3bf805c81ab011c086800708860f3c20b85dd06460a0c0f382cf1b6d022e0dd81630efe035202ec2b909163a72012c01901e5001e00381c7021a03b411380f3008e0c0c0768c2d016e0c8c20b865703860a4c21c823903ea22cc1d180ef0116011c32b84170bba01742b6802503ce3d7427d82cf0b0e04f449040ef84ee))) (q (q (ReplayFast.packedGroup 6 0xa6c170851e80a70cf404a80d1069a0f9c04e89ad13720e24112823b0dd605540e3807d01ce0a6c02986711c290256068809502d60654067416b867a027414d81c70475033e07080d1067a0d3406781bb025e23fc51340cf817635841a582571fb203bc71640bb8fe203bc0ec409581c2034419e8049069a02ec0b580cf09c22ae43178095057a0adc19f81bb0542358a0b5c0d1009237046a483e702ea06040c7833508ae36fc6de8dc3078e203205dc33d069a034405d80391b8211a41f3865f035e05aa0cbc5df00ad050e0cb824481a30c040a180d10376067c0d287390e660cf47e4909104ca0b540cc41a5833e0cf406881a5007211a432f837c834b03440d2814d037606ae3bf82b9034d06960cf833d1f9206940d380d103761dbc15c8387078a03841128e3c834f090c14741a581a2067c19e8fc905f61dfc24c8387078a25d40da405d813e01744e6419f82860b32068c0f901b60344180814508ca06cc7ec81bf01b60e9c03c419d813e0314357829683330dc4062418d842e015a0bbc1c7123e05b43df823f0e6a0a0a0a1c177067a050a0bbcc6700ae0ce40768155028105ae04e823a816b02d40b54143867203b4046814302ed062e1ec8189917e015a029c33d0536014a0c1c1e90fc226ca0bbcc6700ad050e0a180d4815b02b43ec89b9144e025c13c416d83160942056c0ad02da267406483350262080c22b83cd009104c613c815508f2103c0ce88311ed62f743808a150262234c02480f7037502b626f830d044e02b20b7c30d044d02b626f801b009205b406480a900df10340378433137202b450a416d829e05b43ea8a5c82db0cb404f401b8036008a05ac22b016905ae1ad8ec482c30cf40ca8b6100d1046613f826d061e0c2a081c5391b3d00fe01f804302f503d60478eaa81cf333423c80be81931f6451340c19352080c4e240bd8212070c75883430b8a00fc05e40b58446361a036c6db071a002200ec2e50189005e0f880b501ca13ec07281090a2e03cc1ef829d07b23f2401280ed01de041403684910c5e0c4c1828017003a01440b0406d87b20044007803f0ef601b447c841d064e0b5205ac0f30a2e148c0848617049e1f0c3a083df0022174414e405b896a08e2004c05b001202d47ec808d118600fc06040b5801202d411582571e6603bc0dd812f00b618ac73c80ed1d8e06044bf40b58012369410e837f00b602d401f88c301de0aec0dd812f07a102d605a808d0012030653d80d4816b002402d8da5043a0dfc31581a720be3f6401f80ef0376356c007801102d635c46c4816f030601b40e688c513520e541b5405b8012016c6d282231b5d016e11582591e6d0026004805b016a0d9408180c101920122060c00901ea030408180e70992408c08c8259034a386a08cc0db037609640978e1b039a267207ac025015603cc88e80430a4a132425d8491053a18c40b680f501b61432081c0e7015603cc004816b0302030488e8525099212ec0b6829c81cf096476940c9815603cc06d80ed08ca119c318862f0022004c258850d0539030612c8e7e816b02d419e80c0816b072c88c80b506c2023c00580c3054e039c06940c1816a016c8488fc903121ce41a98102816b195400480f3015602d40b580db01da069c19e84bb20da077c14e40b5804a18ac079865500121244009800f016a069c7ec816f03060af4077816504fa09ac3bd838f00a204445b640b58c5602ac079865500120cf425d891720da164c31b823300aa05bc114405b80b6046425d833d016a0d948488d5b1b56072c13e82770182365c0cc80c91b1d046605a805b06ca42446ad8fc91b1e09f46cb82d501930aac06240c18016083429981ba816b366c06480b51316366c064805b06ca05dc19e80b5029e06346d990910dc604640e080c0823336246ad8d7102f6417205ac05b06ca05dc19e818d1b1236cc5e180090372074c05a8119014a06f422b8329011d063602d911906c905de0f7818c8193016c6748daa816b0edc0f74073815603cc2e282bd06f618c4232405b80b636bc039805b058e36ba02dc05b016a09f40cf40b59b2e053c38789031b65016e02d833d034d016e05a8daf035605dc6d9827d1b2e1c3c6c4844b04d6364c02d80c8835702d46d78d891b3611240cf8ee9032e0944123419f9b36072c3c9800a82ef02d41d08dae816b002434280b502ee1cec19e8335223a19c40b7824f033e03bc0dd812f0e35067e05580f308ce119400886310c5e0dec258829c82ef02d4165816b015603cc5e1800909f6132425d89170b8a05b40b78d7102f608cc1eb84fc816b05ac05580f31786002403984fb099212ec48b85c5016a05bc0b6c04301ea235c5dd40b59f324092039c33d0ce21e6c6da4061813a015a00cc721029d0016039819f004e05ac01c8005010e33f4111805f00c2392479a8ea51e020a94005801904f609d416b8ef50e2e0ab44434019804e3c7c0bb8000800b01cc01c80b5117a002c0b587f1096603ac00c819f0446001400081ab1e3205b467e8e42835700e40bb81ec82db09a477f827b1e161c5c0d540b58002067c00c8525016a01cc0b68223007207b62738e9e816b088c73d401980e6423c01c819f0156139c05a816b007233f40be808700320a940058001019e1fc446b833d0e261e5205ac0010a4a1e6c742816d1d59) (ReplayFast.packedGroup 6 0x7c064816f00dd001616680038006001439b8009000e02ac008834d0065001600480070156000c00783d90876005400280ef00ae004c45f4015801e001c00483d90059004e1a680e8801f000c19e8051001e0eb40038003069a02940ff8011067a0714039400f801e0d340038003014a07fc0288011067a071439d831b00e5003e1a68007000602940ff8b1300a20024055801101a20cf40e281a10e6600fc18280990c7618bc35180df061209ac00980ef001e019c1fa401380aa015a007c007067a002400180a5002e07fa004c0070022000c19e833508ae020c21b800908aa0c6c182809907ba1a6c0098240800f000c0038031066a19ba003c003014a085c008800f01a20cf40248007038a02dc053822d02121d9c1af901d1cd2063c73e400f8006003c1ce40078006001c1ce802701a20d340018007004a02a418680a5067a00540e4834303c605a417c832b042a413c01e81eb0342097c46280ef1fb1005601380d1069a000c003801101520c3405281c5067a005408f8b6d0b260be4195801d0a79005601380d1069a000c0038025002202a418680a5038a0cf400a82f903fe095461c83e5087603641378065006a0f3c094810701de35e40dd877f020500d6001833101a20d3401283210e66240200ac30d00c6005414888f4804f03441a68003000e009400880a9061a02940e2833d00b205f442e8051039210ec01d8027006a06ec2c984050ce61dfc09080c71fba0cc41e781071b2a0ef46c0403580220c340e2807103b5009e1ce8002804b028401a819b19fa05f2003c34d01a2001c39b8335004a09ec138832b098a009c068834d067a000c0528049042e02dc0fe8051024e04240cd83e306ce050a013c003014a034419e8049069a02ac0fe8051024e066c1f1843b117e0d9c1268142804b001c19a80030e6e0d340138025015600ce01b803300ad00de19a80d10b260cac02b80a5038a22fc12783d9024e2e741dd403381de02ac19e834d0281009e1a680d1067a01240138007066a0cf4019803700ba1f6418a40378662001a019c007067a355c19880be80230f8401940078022001c018c003014a0632003c003014a071419e834d004a02ac01b829d000e07f4028853d087600c4002c77f01a20cf4024834d01a60012003c037002200fc0268729000e2db43a04007800603441a680ab014a071414e8039000e009449f82f90a7a0594124825f03ca0e541ee868304ba015a026c34d002200dc06880ab000602940e2829d0072013428c824f00ad01360529025031607fa01fc34d0156000c05281c5053a009419e803183421ccc0688039014a1a2c1c2803105321a9406583768073141c01c4031814a071406882f9006214f401cc5030b2500de055801100060cf400e8127006e1ca40c44037867a000c00880ab003a00dc082873a806f00440018127005b02ac3998188803b029406880990636174439d801d031623e200ec3050d4618d4317863b0132174418d843d0222097c1d8826b009a1df46cf805701a603bc02a40118006029419e834d08ae020c21b845507ba0f84008800901320c6c47c85d100273dc4135873a8023027c21b845507c23d9439880bf014a07140688049016e029c2d58109045a0d7c0ad8d6f1a96042c16080fc8013000c21b81f9014a071406880ab0a7a302c1a04003809e000c04e8bed0475001e28482948007000c007800701f20862003c037000606ec008834d01a20cf402482a1001e00fc7778009009e04740038fc906560abc0624011869a034419e80490542013c08e8007001e004401f905f061a08540e1904f03ba2f8c0199059005a0cac18381aa802300fc117817b040e0492007c33d069a086c01280f3223a145c05e4003806e0cf41a6801d0d4e1cdc77780e90006004400785d10579003e021800f0026034419e8049024a059c3bd815f072a030a00ec0d1032a0d3419e8fc9009e0cac01c909105aa007201cc04f06560d3401b800901a2065419e8fc9057e0a34143824904960bd40298671223a0f3c1b7803880a7081476682571b0d00e602780d1067a0f3c044816d033900de02980390156017c394804f01a20d34195830f006e092c1a88188806f017c3948053007202ac02780d1069a0cac043910715d200dc14f81e3032a007202fc053009e0cac152873a80a703441a6804f067a068408c403981a20d3419e8049007202ec23480870376197c17d805f056200143c481b0809f014c07080d1067a01241a684df013e0184027809d05b608244f28a27146617ec25480cd0dd613740e887fb02ea243c02b87cb038e36dc7d0878f18de1ccc6b2404f80a626b44e2833d009e11744d9404f93720344024833501720644206845708aa26bc1d4843313620cec04981bb01f2051402782e280c30cf402980d100920d3403089ad137202544d983350172103422b8455135e27141d4843313620cec04981bb028a086a04ac45d00c30cf404f80d10092027404a8061019e277c52e89f70772082a067c33d013e02743ec809582d628ca030c1c700c1014e19e8095013e014c067809d044a039c27187d302d7137c4f281fb144d039e0e387d906b9033e029833d013e034402489ad131a033c4d9842301ce071c0628ca5077d039e06781830129033e029823b067a027c4c685d3137212a426f81c703aa)) (q (ReplayFast.packedGroup 6 0x16002814f000203e460580b0801303e40dd40058026000407c86810161000600480290fb200a400b82a70016262c00880f9037604cc00080a50b5232cc420882f0fc20ee40c28019001a01ac3bd851b065600140078249089e0a2c53c86ef05f60c5c0bb40178016262c00880f9037604cc00080a502c61dfc00b801987723a1a00bcb4f0a7608f2008c2090051003e124832b087203e4052908d073e146c45a400d814a03841128e2880170034014400581f2029419590cd04be146c0ac40018016154c0028001075203e40dd8029001a1f644c589a902660092006c0a508b9001600082a700ae0d8c1b64001802e0b3400080f301ca09ec14082a70e7e00341ba400181f206ec052800b01e6039400080570cca065405a8005039500060078001001603cc052805701ca19940ca80b504d6148c02d400f866e0f3a005c0170599000600880010016000c24984fa801703e4052877b0022000416680e520bd000605280f902c60e54008845b00020e140058693001b04ec02b400b8d1619dc03480f308b603e4052851b037619940ca800c8003004405280f902c60e541c8851b08b603e40dd80a5059a000c481827d0616002c0b082a10002003c71640118032004405280f301ca02d415381970329006607c80a50ef6004407284691dde18b431781ad00ad004600b80448017053c4c58049014a03840718221021e0b2471880231c71001e003801b0041001e00381630efe004400540158faa0302008c3350652038c07a400b8efe001c0b180191d3e3a6400884b30016005474c8e9f00161bfc21f80dd0d2222dc43a802705ba0c7a005c14f0e461c4438e8ea71d563b940054019800e058c3bf8e990042000c00e8019094212740bc401d80063a6421f8457003a0a04481826b026e3aac0808e94803b000c00cc0191d4d004600381630efe004474c8e9f1d4e1c8c0a781bb0042009c16e8213003a377c28e8e910aca064c75240279d4e0384040401d84a60202008c77f000e058c74f801d02e61a340a7800702c600843bf80110e4a1c6474c800b0652418a012c1130fb22992011c1e10329008600382d0803f02344ca8117143d007634880148037122c0dd401780060a9a00ac1bb000b04bc0024011829e06ec069848b0e1a3aaa007c76f0449003600081350042136a004c0d1054d001e00380ed0672005400681f9086e020c05281c5079a114c1f08009011a12b42e28b6d204a18c4235400981a2003421b8faf0012001c19c81f9034601b2006c00d00360f34003833901a2003c836867b0021003e003800d079a006c076800902ae40743b3801501a2038c04780170f523caa006c01b0012005400380ed001a034437a82fb10fa03840478157203a003c728401b801a034c00d800d079a0054068801c80370054070800d000e1dfc0698009002a0ce4068801b1206023c0078e528037003400f4009879a00540038339001a03447ab80090036008a004c3cd000e002403e833901da0344836802b21bd008e0068f57003f0f3400a80d10efe038c04780168037006c00ec77f01c6023c18e401b830e096a00bcf210f263d3a00ac2dd079a035a004c3db172d001e0068007002a034c3bf81bb01a2053c62b827f010a002200acf5701a2053c009c7dd042100260c38230800f315c00680070026246c1e1800901a6069a003c009002606dc0dc8043000e444c19482890736052a003c66301d6001c197823e8027002402281a90026001c1e4883b227a0e641b4401380120034009814d012e07d43b3877f00f1004e0538009008a06a4006802300260f0c188813f037206dc05f83dd0086051c03d809b06520382009c00d0efe002402281a9079a0e640a5401188660e7c1ed813e801300241e18457002200241e18433027e0f6c133839e8013315c00982010012315a009c0d101f641b2004c0d1001a00440118385065e0ca405f80d3013e031405781bb046a0b34005809700ea023c71080a30011004662b80131eae0f0c00682cd01a2072c0d48329065e09cc36d90391faa02bc00840138efe00360688077001a004c249817080270f3406d800d01a20a140db814902a605440dc812301ee004c36d810d03ae324c197812b177201fa009c0db001a034414281b7029206e409180f70026043420581d7046e0e5a009c0130b56087a009c0f7001a036c04588a90d1a034414281b702a6048c3be8f99015e115c13983290023023c020400f844a07a43e7814e801b003404280d100ed00361e6826301b600340038349037204f489e8ce4801b051406d81b7037203c400780f701f21d9c00881910036043408a8fdb001a083c0a5401181e2010c095400f8b5e00440f34009935226544c682611209001e06887af000e0f24034400781da1ebc08d80d11eee01a441d845707c609c40fb400594ba001400380a5000603540aa871a800b000c0078171000e001419a8091012e07e421b815d015a150c7b280090ee22852007c0070006032419a8091012e07cc21b80ad037604247b2876f0012011c3bf40098ece407479e4007800603440038049011a089c06880070092001416880090e3604ec55740079372001c1c987d9144e04c46668278801303440038a83009200142a98ab105a21f3427f8a8b156a04e45f38a9a800f001c06880490bbe012c16f40078006) (ReplayFast.packedGroup 3 0x38001000a000c53c807d03aa085c07f812c800b00145194003800614fa003c00302fd001620c80038012002c00380030fc2283a001c0010012001c002800301aa0c3400f40079816001a005c0050012287c605829680130004002800301a20dcc0038ee9078e0ea406a802f039e16c41868109011a08b41f68049203a0d7c7348009040602cc4e18a6314161cc419d83f10565002600080050006035418682a8800f015c002c001000604b2000c00b029e00140008021014a0054000840d0012312c003400b801200046058007800203e405282b9000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31026 : (runProg 6 (evenMask 217) (s31026,get4 s31026 0) p31026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h35 h60 h64 h72 h80 h84 h98 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),(R (R (R Z4830 u8 8) u72 72) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),Z6094,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z6965,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z182,Z3574,Z182,Z182⟩,⟨(R u84 Z1035 84),Z4911,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u35 Z1825 35),(R Z6340 u80 80),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2616 113),Z7281,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z471,Z3877,Z471,Z471⟩,⟨Z1192,Z5466,Z1192,Z1192⟩,⟨(R u109 Z2110 109),Z6614,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z7616,Z2841,Z2841⟩⟩,⟨⟨Z576,(R (R Z4744 u8 8) u72 72),Z576,Z576⟩,⟨Z1375,Z5777,Z1375,Z1375⟩,⟨Z2273,(R Z6782 u80 80),Z2273,Z2273⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3408,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4848 u8 8) u72 72) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z6150,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2487 u80 80) u128 128),Z7032,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z256,Z3642,Z256,Z256⟩,⟨Z1095,(R Z5004 u103 103),Z1095,Z1095⟩,⟨Z1863,Z6390,Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z7377,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z504,(R (R Z4002 u8 8) u72 72),Z504,Z504⟩,⟨(R (R Z1227 u8 8) u20 20),Z5538,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2175,Z6658,Z2175,Z2175⟩,⟨(R u64 Z2858 64),Z7719,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z599,(R (R Z4762 u8 8) u72 72),Z599,Z599⟩,⟨Z1409,Z5964,Z1409,Z1409⟩,⟨(R u45 Z2303 45),Z6856,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R (R Z4866 u8 8) u72 72),Z936,Z936⟩,⟨Z1620,Z6218,Z1620,Z1620⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7126,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z298,Z3718,Z298,Z298⟩,⟨Z1131,Z5089,Z1131,Z1131⟩,⟨(R u98 Z1957 98),Z6444,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2769,(R Z7441 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z534,Z4170,Z534,Z534⟩,⟨(R u93 Z1287 93),Z5648,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2222,Z6696,Z2222,Z2222⟩,⟨Z2893,Z7820,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4780 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1444 84),Z6010,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2325 109),(R Z6886 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1019 84),(R (R Z4885 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u98 Z1754 98),Z6278,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2557 113),(R Z7191 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3767,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1153,(R Z5276 u127 127),Z1153,Z1153⟩,⟨Z2031,Z6504,Z2031,Z2031⟩,⟨Z2787,Z7505,Z2787,Z2787⟩⟩,⟨⟨Z560,(R Z4590 u103 103),Z560,Z560⟩,⟨Z1348,(R Z5716 u127 127),Z1348,Z1348⟩,⟨(R u60 Z2250 60),(R Z6733 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z2991⟩,⟨⟨(R Z718 u80 80),(R (R Z4813 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1488 93),Z6056,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),(R Z6932 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3355,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z783,(R (R Z4834 u8 8) u72 72),Z783,Z783⟩,⟨(R u93 Z1527 93),(R Z6110 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u64 Z2452 64),Z6976,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z194,Z3585,Z194,Z194⟩,⟨(R u84 Z1039 84),Z4927,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1835,(R Z6344 u80 80),Z1835,Z1835⟩,⟨(R Z2651 u20 20),(R Z7300 u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z481,Z3881,Z481,Z481⟩,⟨Z1196,Z5477,Z1196,Z1196⟩,⟨(R u109 Z2122 109),Z6622,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z7640,Z2846,Z2846⟩⟩,⟨⟨Z580,(R (R Z4749 u8 8) u72 72),Z580,Z580⟩,⟨Z1383,(R Z5788 u127 127),Z1383,Z1383⟩,⟨Z2281,(R Z6788 u80 80),Z2281,Z2281⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4852 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),Z6162,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),(R Z7071 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3651,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1106,Z5017,Z1106,Z1106⟩,⟨(R u45 Z1873 45),Z6408,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2748,Z7390,Z2748,Z2748⟩⟩,⟨⟨Z509,(R (R Z4033 u8 8) u72 72),Z509,Z509⟩,⟨(R u84 Z1232 84),(R Z5560 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u98 Z2180 98),Z6666,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2869,Z7725,Z2869,Z2869⟩⟩,⟨⟨Z606,(R (R (R Z4767 u8 8) u72 72) u127 127),Z606,Z606⟩,⟨Z1413,Z5974,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6863,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3471,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z967 84),(R (R Z4870 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u64 Z1625 64),Z6238,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2526 49),Z7156,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z315,Z3725,Z315,Z315⟩,⟨Z1137,Z5146,Z1137,Z1137⟩,⟨(R u98 Z1963 98),Z6466,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2774,(R Z7464 u80 80),Z2774,Z2774⟩⟩,⟨⟨Z542,Z4206,Z542,Z542⟩,⟨Z1304,(R Z5655 u103 103),Z1304,Z1304⟩,⟨(R Z2237 u99 99),Z6713,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u113 Z2933 113),Z7828,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4800 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,Z6018,Z1451,Z1451⟩,⟨(R u45 Z2331 45),Z6897,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3540,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z1023 84),(R (R Z4890 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6287,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z7199 u80 80),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1160,Z5418,Z1160,Z1160⟩,⟨Z2036,Z6514,Z2036,Z2036⟩,⟨Z2803,Z7540,Z2803,Z2803⟩⟩,⟨⟨Z564,Z4702,Z564,Z564⟩,⟨Z1355,(R Z5737 u127 127),Z1355,Z1355⟩,⟨(R u60 Z2254 60),Z6748,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z2996 u124 124)⟩,⟨⟨Z722,(R (R Z4817 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1492 93),Z6072,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),(R Z6940 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3368,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z790,(R (R Z4839 u8 8) u72 72),Z790,Z790⟩,⟨(R u93 Z1531 93),Z6122,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2457,Z7016,Z2457,Z2457⟩⟩,⟨⟨(R u65 Z221 65),Z3593,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1056 29),Z4969,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u98 Z1855 98),Z6369,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u84 Z2673 84),Z7318,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z491,Z3885,Z491,Z491⟩,⟨Z1201,(R Z5508 u127 127),Z1201,Z1201⟩,⟨(R Z2157 u34 34),Z6634,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2850,Z7676,Z2850,Z2850⟩⟩,⟨⟨Z584,(R (R Z4754 u8 8) u72 72),Z584,Z584⟩,⟨Z1394,(R Z5859 u127 127),Z1394,Z1394⟩,⟨(R Z2291 u124 124),Z6804,(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z906 u20 20),(R (R Z4857 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1569 29),Z6182,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),(R Z7078 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3688,Z290,Z290⟩,⟨Z1112,(R Z5030 u103 103),Z1112,Z1112⟩,⟨(R (R Z1920 u97 97) u103 103),Z6424,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2755,(R Z7403 u80 80),Z2755,Z2755⟩⟩,⟨⟨Z518,Z4054,Z518,Z518⟩,⟨(R u84 Z1240 84),Z5588,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u35 Z2191 35),Z6678,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z2876,Z7797,Z2876,Z2876⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4772 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1420 60),Z5984,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2317 109),Z6872,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z971 84),(R (R (R Z4875 u8 8) u72 72) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1654 u128 128),Z6248,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2549 113),Z7167,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3737,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1142,Z5174,Z1142,Z1142⟩,⟨(R u35 Z1978 35),Z6474,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2778,(R Z7472 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z547,Z4350,Z547,Z547⟩,⟨Z1321,Z5666,Z1321,Z1321⟩,⟨(R Z2241 u99 99),Z6718,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z2958 60),Z7840,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z685,(R (R Z4804 u8 8) u72 72),Z685,Z685⟩,⟨(R u29 Z1468 29),Z6030,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z6903,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3547,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1027 84),(R (R Z4896 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u35 Z1783 35),(R Z6300 u80 80),(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z7235,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1174,Z5439,Z1174,Z1174⟩,⟨(R Z2055 u8 8),Z6526,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2820,Z7544,Z2820,Z2820⟩⟩,⟨⟨Z568,(R (R Z4736 u8 8) u72 72),Z568,Z568⟩,⟨Z1359,Z5748,Z1359,Z1359⟩,⟨(R u60 Z2258 60),Z6759,(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u60 Z3006 60)⟩,⟨⟨Z747,(R (R Z4821 u8 8) u72 72),Z747,Z747⟩,⟨(R u93 Z1496 93),Z6076,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z6944 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z799 u8 8),(R (R Z4843 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u93 Z1535 93),Z6142,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2483 u80 80),Z7020,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),Z4981,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1859 98),Z6374,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2708 113),Z7341,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z498,(R (R Z3978 u8 8) u72 72),Z498,Z498⟩,⟨Z1216,Z5530,Z1216,Z1216⟩,⟨Z2165,Z6646,Z2165,Z2165⟩,⟨(R u64 Z2854 64),Z7710,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z591,(R (R Z4758 u8 8) u72 72),Z591,Z591⟩,⟨Z1403,Z5935,Z1403,Z1403⟩,⟨(R u45 Z2297 45),Z6832,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3456,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z922 84),(R (R Z4861 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1590 93),Z6202,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z7114,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3708,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1122,Z5036,Z1122,Z1122⟩,⟨Z1948,Z6434,Z1948,Z1948⟩,⟨Z2762,(R Z7429 u80 80),Z2762,Z2762⟩⟩,⟨⟨Z528,(R Z4118 u127 127),Z528,Z528⟩,⟨Z1254,Z5608,Z1254,Z1254⟩,⟨(R u35 Z2209 35),Z6683,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2885,Z7806,Z2885,Z2885⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4776 u8 8) u72 72) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1432 60),Z6002,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2321 109),Z6879,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3500,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z988,(R (R (R Z4879 u8 8) u72 72) u103 103),Z988,Z988⟩,⟨(R (R Z1658 u80 80) u128 128),Z6268,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2553 113),Z7181,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,Z3758,Z343,Z343⟩,⟨Z1146,(R Z5260 u103 103),Z1146,Z1146⟩,⟨(R u35 Z1995 35),Z6485,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2783,(R Z7484 u80 80),Z2783,Z2783⟩⟩,⟨⟨Z555,Z4494,Z555,Z555⟩,⟨Z1330,(R Z5697 u127 127),Z1330,Z1330⟩,⟨Z2246,Z6725,Z2246,Z2246⟩,Z2978⟩,⟨⟨Z695,(R (R Z4808 u8 8) u72 72),Z695,Z695⟩,⟨(R u93 Z1484 93),(R Z6042 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6914,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3564,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1031 84),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z6326 u80 80),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2603 113),Z7267,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1184,Z5457,Z1184,Z1184⟩,⟨Z2073,Z6606,Z2073,Z2073⟩,⟨(R (R Z2837 u103 103) u127 127),Z7559,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z572,(R (R Z4740 u8 8) u72 72),Z572,Z572⟩,⟨Z1368,(R Z5766 u103 103),Z1368,Z1368⟩,⟨Z2264,Z6768,Z2264,Z2264⟩,Z3045⟩,⟨⟨Z768,(R (R Z4826 u8 8) u72 72),Z768,Z768⟩,⟨(R u29 Z1501 29),Z6086,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2396 45),Z6953,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z778,(R (R Z4831 u8 8) u72 72),Z778,Z778⟩,⟨(R u29 Z1508 29),Z6096,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z6966,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3575,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1036 84),(R Z4913 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u35 Z1826 35),(R Z6341 u80 80),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R Z2626 u99 99),Z7285,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,⟨Z1193,Z5467,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z6616,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2842 64),Z7621,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z577,(R (R Z4745 u8 8) u72 72),Z577,Z577⟩,⟨Z1377,(R Z5778 u127 127),Z1377,Z1377⟩,⟨Z2275,(R Z6785 u80 80),Z2275,Z2275⟩,(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3413,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4849 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z6154,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z7061,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,Z3645,Z267,Z267⟩,⟨Z1096,Z5010,Z1096,Z1096⟩,⟨Z1864,Z6394,Z1864,Z1864⟩,⟨(R u113 Z2726 113),Z7380,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z506,(R (R Z4006 u8 8) u72 72),Z506,Z506⟩,⟨(R u84 Z1228 84),(R Z5541 u127 127),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u98 Z2176 98),Z6660,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2859,Z7720,Z2859,Z2859⟩⟩,⟨⟨Z600,(R (R Z4763 u8 8) u72 72),Z600,Z600⟩,⟨Z1410,Z5966,Z1410,Z1410⟩,⟨(R u45 Z2305 45),Z6857,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3464,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z957 u20 20),(R (R (R Z4867 u8 8) u72 72) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u64 Z1621 64),Z6220,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2522,Z7150,Z2522,Z2522⟩⟩,⟨⟨(R Z299 u72 72),Z3719,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1132,Z5092,Z1132,Z1132⟩,⟨Z1960,Z6450,Z1960,Z1960⟩,⟨Z2771,(R Z7442 u80 80),Z2771,Z2771⟩⟩,⟨⟨Z536,Z4194,Z536,Z536⟩,⟨(R u93 Z1292 93),(R Z5649 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,Z6701,Z2225,Z2225⟩,⟨(R u113 Z2921 113),Z7821,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4782 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,Z6012,Z1445,Z1445⟩,⟨(R u109 Z2326 109),Z6894,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1020 84),(R (R Z4887 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u98 Z1755 98),Z6280,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7195 u80 80),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3793,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1154,(R Z5286 u103 103),Z1154,Z1154⟩,⟨Z2032,Z6508,Z2032,Z2032⟩,⟨Z2795,Z7509,Z2795,Z2795⟩⟩,⟨⟨Z561,Z4602,Z561,Z561⟩,⟨Z1349,(R Z5725 u103 103),Z1349,Z1349⟩,⟨Z2251,Z6741,Z2251,Z2251⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z719 u80 80),(R (R Z4814 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),Z6058,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),(R Z6933 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z784,(R (R Z4836 u8 8) u72 72),Z784,Z784⟩,⟨(R u93 Z1528 93),Z6114,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2453,Z6979,Z2453,Z2453⟩⟩,⟨⟨(R u1 Z195 1),Z3586,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1040 84),(R Z4929 u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1836,Z6350,Z1836,Z1836⟩,⟨(R u84 Z2661 84),(R Z7302 u80 80),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z483,Z3882,Z483,Z483⟩,⟨Z1197,Z5479,Z1197,Z1197⟩,⟨(R u109 Z2128 109),Z6624,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,Z7665,Z2847,Z2847⟩⟩,⟨⟨Z581,(R (R (R Z4750 u8 8) u72 72) u127 127),Z581,Z581⟩,⟨Z1388,(R Z5792 u103 103),Z1388,Z1388⟩,⟨Z2283,(R Z6791 u80 80),Z2283,Z2283⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R (R Z4853 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1566 29),Z6164,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z7074 u80 80),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3675,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1107,Z5019,Z1107,Z1107⟩,⟨(R u45 Z1886 45),Z6418,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2749,Z7393,Z2749,Z2749⟩⟩,⟨⟨Z510,(R (R Z4034 u8 8) u72 72),Z510,Z510⟩,⟨(R u84 Z1234 84),(R Z5571 u127 127),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u98 Z2182 98),Z6668,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2870,Z7727,Z2870,Z2870⟩⟩,⟨⟨Z607,(R (R Z4769 u8 8) u72 72),Z607,Z607⟩,⟨Z1414,Z5978,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6864,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3475,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z968 84),(R (R Z4871 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u64 Z1626 64),Z6242,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2527 49),Z7159,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z316,Z3729,Z316,Z316⟩,⟨Z1138,(R Z5147 u127 127),Z1138,Z1138⟩,⟨Z1966,Z6468,Z1966,Z1966⟩,⟨Z2775,(R Z7466 u80 80),Z2775,Z2775⟩⟩,⟨⟨Z543,Z4246,Z543,Z543⟩,⟨Z1307,Z5656,Z1307,Z1307⟩,⟨Z2238,Z6714,Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z7830,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z671,(R (R Z4801 u8 8) u72 72),Z671,Z671⟩,⟨(R u84 Z1453 84),Z6020,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2334 45),Z6899,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3237⟩⟩,⟨⟨⟨Z141,Z3542,Z141,Z141⟩,⟨(R u84 Z1024 84),(R (R Z4892 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6288,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2579 49),(R Z7200 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3800,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1165,Z5420,Z1165,Z1165⟩,⟨Z2042,Z6516,Z2042,Z2042⟩,⟨Z2807,Z7541,Z2807,Z2807⟩⟩,⟨⟨Z565,(R Z4706 u127 127),Z565,Z565⟩,⟨Z1356,(R Z5742 u127 127),Z1356,Z1356⟩,⟨Z2255,(R Z6749 u80 80),Z2255,Z2255⟩,(R Z2998 u124 124)⟩,⟨⟨Z724,(R (R (R Z4818 u8 8) u72 72) u103 103),Z724,Z724⟩,⟨(R u93 Z1493 93),Z6073,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R Z6941 u80 80),Z2382,Z2382⟩,(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3370,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z793,(R (R Z4840 u8 8) u72 72),Z793,Z793⟩,⟨(R u93 Z1532 93),Z6126,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2466,Z7017,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z226 65),Z3594,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),(R Z4971 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1856 98),Z6370,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2675 u124 124),Z7329,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z492,Z3886,Z492,Z492⟩,⟨Z1203,(R Z5524 u103 103),Z1203,Z1203⟩,⟨(R Z2158 u34 34),Z6636,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u64 Z2851 64),Z7680,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z585,(R (R Z4755 u8 8) u72 72),Z585,Z585⟩,⟨Z1395,(R Z5868 u127 127),Z1395,Z1395⟩,⟨(R Z2292 u124 124),Z6813,(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z907 u20 20),(R (R (R Z4858 u8 8) u72 72) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1580 93),Z6184,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),(R Z7079 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3689,Z291,Z291⟩,⟨Z1113,(R Z5032 u103 103),Z1113,Z1113⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,⟨Z2757,(R Z7406 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,⟨Z1242,Z5601,Z1242,Z1242⟩,⟨(R u35 Z2197 35),Z6680,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z2878,Z7798,Z2878,Z2878⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4773 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1423 60),Z5986,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2318 109),Z6874,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z972 84),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6252,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2550 113),Z7168,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3739,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1143,(R Z5192 u127 127),Z1143,Z1143⟩,⟨(R u35 Z1983 35),Z6478,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2780,(R Z7474 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z548,Z4354,Z548,Z548⟩,⟨Z1322,Z5668,Z1322,Z1322⟩,⟨Z2242,Z6719,Z2242,Z2242⟩,⟨(R u60 Z2959 60),Z7843,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z686,(R (R (R Z4805 u8 8) u72 72) u103 103),Z686,Z686⟩,⟨(R u29 Z1470 29),Z6034,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),Z6905,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3550,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1028 84),(R (R (R Z4897 u8 8) u72 72) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u35 (R Z1787 u33 33) 35),(R Z6302 u80 80),(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u49 Z2590 49),Z7241,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3825,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1177,Z5441,Z1177,Z1177⟩,⟨(R Z2056 u8 8),Z6528,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7547,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z569,(R (R Z4737 u8 8) u72 72),Z569,Z569⟩,⟨Z1360,(R Z5752 u127 127),Z1360,Z1360⟩,⟨Z2260,Z6762,Z2260,Z2260⟩,(R u60 Z3009 60)⟩,⟨⟨Z748,(R (R Z4822 u8 8) u72 72),Z748,Z748⟩,⟨(R u93 Z1497 93),Z6078,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),Z6947,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z802 u8 8),(R (R Z4844 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u93 Z1536 93),Z6144,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7022,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z244,Z3614,Z244,Z244⟩,⟨(R u93 Z1083 93),(R Z4983 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1860 98),Z6378,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2713 113),Z7346,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,(R (R Z3990 u8 8) u72 72),Z501,Z501⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5531 u127 127),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2166,Z6648,Z2166,Z2166⟩,⟨(R u64 Z2855 64),Z7712,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z593,(R (R Z4759 u8 8) u72 72),Z593,Z593⟩,⟨Z1406,Z5954,Z1406,Z1406⟩,⟨(R u45 Z2298 45),Z6834,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R (R Z4862 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1591 93),Z6210,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z7116,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3710,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1125,(R Z5056 u127 127),Z1125,Z1125⟩,⟨(R u98 Z1951 98),Z6436,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2763,(R Z7432 u80 80),Z2763,Z2763⟩⟩,⟨⟨Z529,Z4122,Z529,Z529⟩,⟨(R u29 Z1255 29),Z5610,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,Z6684,Z2212,Z2212⟩,⟨(R Z2888 u128 128),Z7810,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z618,(R (R Z4777 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1434 u20 20),Z6004,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2322 109),Z6881,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3501,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u84 Z1016 84),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u98 Z1749 98),Z6270,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7183,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3759,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1147,Z5264,Z1147,Z1147⟩,⟨(R u35 Z1996 35),Z6486,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2784,(R Z7486 u80 80),Z2784,Z2784⟩⟩,⟨⟨Z556,Z4506,Z556,Z556⟩,⟨Z1343,(R Z5704 u127 127),Z1343,Z1343⟩,⟨Z2247,Z6726,Z2247,Z2247⟩,Z2979⟩,⟨⟨Z696,(R (R Z4809 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1485 93),Z6046,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z6915,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨Z176,Z3566,Z176,Z176⟩,⟨(R u84 Z1032 84),Z4904,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1818,(R Z6328 u80 80),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z7270,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨Z1186,Z5462,Z1186,Z1186⟩,⟨(R (R Z2079 u72 72) u103 103),Z6608,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7575,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z573,(R (R Z4741 u8 8) u72 72),Z573,Z573⟩,⟨Z1369,Z5770,Z1369,Z1369⟩,⟨Z2269,Z6772,Z2269,Z2269⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z771 u80 80),(R (R Z4827 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),Z6088,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),Z6954,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,(R (R Z4832 u8 8) u72 72),Z780,Z780⟩,⟨(R u29 Z1509 29),Z6102,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6971,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z187 84),Z3578,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1037 84),Z4923,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u35 Z1827 35),(R Z6342 u80 80),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2628,Z7290,Z2628,Z2628⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨Z1194,Z5469,Z1194,Z1194⟩,⟨(R u109 Z2116 109),Z6618,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,Z7625,Z2844,Z2844⟩⟩,⟨⟨Z578,(R (R Z4746 u8 8) u72 72),Z578,Z578⟩,⟨Z1380,Z5781,Z1380,Z1380⟩,⟨Z2277,(R Z6786 u80 80),Z2277,Z2277⟩,(R Z3051 u127 127)⟩⟩,⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4850 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),Z6156,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),Z7065,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3647,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1101,(R Z5011 u127 127),Z1101,Z1101⟩,⟨(R Z1869 u99 99),Z6402,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2731,Z7381,Z2731,Z2731⟩⟩,⟨⟨Z507,(R (R Z4010 u8 8) u72 72),Z507,Z507⟩,⟨Z1229,Z5547,Z1229,Z1229⟩,⟨(R u98 Z2177 98),Z6662,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u64 Z2860 64),Z7721,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z601,(R (R Z4764 u8 8) u72 72),Z601,Z601⟩,⟨Z1411,Z5968,Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z6858,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3465,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z959 u20 20),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1623,Z6224,Z1623,Z1623⟩,⟨(R u49 Z2523 49),Z7152,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨Z1133,Z5117,Z1133,Z1133⟩,⟨(R u98 Z1961 98),Z6452,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2772,(R Z7462 u80 80),Z2772,Z2772⟩⟩,⟨⟨Z539,Z4198,Z539,Z539⟩,⟨(R u93 Z1293 93),(R Z5652 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2231,Z6702,Z2231,Z2231⟩,⟨(R u113 Z2927 113),Z7823,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4783 u8 8) u72 72) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1447 84),Z6014,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2328 109),Z6895,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3530,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1021 84),(R (R (R Z4888 u8 8) u72 72) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6284,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2575,(R Z7196 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z352 u103 103),Z3794,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1155,(R Z5302 u127 127),Z1155,Z1155⟩,⟨Z2033,Z6510,Z2033,Z2033⟩,⟨Z2796,Z7514,Z2796,Z2796⟩⟩,⟨⟨Z562,Z4654,Z562,Z562⟩,⟨Z1353,(R (R Z5731 u103 103) u127 127),Z1353,Z1353⟩,⟨(R u60 Z2252 60),Z6742,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z720 u80 80),(R (R Z4815 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),Z6060,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),(R Z6934 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3359,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z787,(R (R (R Z4837 u8 8) u72 72) u127 127),Z787,Z787⟩,⟨(R u93 Z1529 93),Z6118,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 Z2454 64),Z6980,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3589,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1041 84),Z4935,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1837,Z6354,Z1837,Z1837⟩,⟨(R u84 Z2664 84),(R Z7305 u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z486,Z3883,Z486,Z486⟩,⟨Z1198,(R Z5484 u103 103),Z1198,Z1198⟩,⟨(R Z2133 u97 97),Z6630,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u64 Z2848 64),Z7668,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z582,(R (R Z4751 u8 8) u72 72),Z582,Z582⟩,⟨Z1389,(R Z5819 u103 103),Z1389,Z1389⟩,⟨Z2286,Z6798,Z2286,Z2286⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z904 u20 20),(R (R Z4854 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1567 29),Z6170,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R Z7075 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3682,Z281,Z281⟩,⟨Z1108,(R Z5020 u127 127),Z1108,Z1108⟩,⟨(R u109 Z1906 109),Z6420,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,Z7395,Z2750,Z2750⟩⟩,⟨⟨Z511,(R (R Z4042 u8 8) u72 72),Z511,Z511⟩,⟨Z1236,(R Z5576 u127 127),Z1236,Z1236⟩,⟨Z2185,Z6674,Z2185,Z2185⟩,⟨Z2872,Z7728,Z2872,Z2872⟩⟩,⟨⟨Z611,(R (R Z4770 u8 8) u72 72),Z611,Z611⟩,⟨Z1416,Z5980,Z1416,Z1416⟩,⟨(R u109 Z2315 109),Z6867,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z969 84),(R (R Z4872 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1627,Z6244,Z1627,Z1627⟩,⟨(R u49 Z2529 49),Z7161,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z320,Z3733,Z320,Z320⟩,⟨Z1139,Z5150,Z1139,Z1139⟩,⟨(R u98 Z1969 98),Z6470,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2776,(R Z7468 u80 80),Z2776,Z2776⟩⟩,⟨⟨Z544,(R Z4250 u127 127),Z544,Z544⟩,⟨Z1309,Z5661,Z1309,Z1309⟩,⟨(R Z2239 u99 99),(R Z6716 u80 80),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2942,Z7835,Z2942,Z2942⟩⟩,⟨⟨Z682,(R (R Z4802 u8 8) u72 72),Z682,Z682⟩,⟨(R u84 Z1456 84),Z6022,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2335 45),Z6901,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3545,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1025 84),(R (R (R Z4893 u8 8) u72 72) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z6294 u80 80),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z7207,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3811,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1167,Z5433,Z1167,Z1167⟩,⟨(R Z2052 u8 8),Z6520,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2810,Z7542,Z2810,Z2810⟩⟩,⟨⟨Z566,(R (R Z4733 u8 8) u72 72),Z566,Z566⟩,⟨Z1357,Z5745,Z1357,Z1357⟩,⟨(R u60 Z2256 60),Z6753,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z2999⟩,⟨⟨Z729,(R (R Z4819 u8 8) u72 72),Z729,Z729⟩,⟨(R u93 Z1494 93),Z6074,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z6942 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3288 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,(R (R (R Z4841 u8 8) u72 72) u103 103),Z796,Z796⟩,⟨(R u93 Z1533 93),Z6128,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2472,Z7018,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z227 65),Z3595,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z4979,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1857 98),Z6371,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2681,Z7330,Z2681,Z2681⟩⟩,⟨⟨Z496,Z3892,Z496,Z496⟩,⟨Z1205,Z5526,Z1205,Z1205⟩,⟨Z2159,Z6638,Z2159,Z2159⟩,⟨Z2852,Z7683,Z2852,Z2852⟩⟩,⟨⟨Z588,(R (R Z4756 u8 8) u72 72),Z588,Z588⟩,⟨Z1396,(R Z5871 u127 127),Z1396,Z1396⟩,⟨(R Z2293 u124 124),Z6818,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z920 84),(R (R Z4859 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1581 93),Z6186,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R Z7080 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3691,Z292,Z292⟩,⟨Z1114,(R Z5034 u103 103),Z1114,Z1114⟩,⟨Z1940,Z6428,Z1940,Z1940⟩,⟨Z2758,(R Z7409 u80 80),Z2758,Z2758⟩⟩,⟨⟨Z522,Z4081,Z522,Z522⟩,⟨(R u84 Z1245 84),Z5606,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u35 Z2198 35),Z6681,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z2879,Z7801,Z2879,Z2879⟩⟩,⟨⟨Z615,(R (R Z4774 u8 8) u72 72),Z615,Z615⟩,⟨(R u60 Z1426 60),Z5988,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2319 109),Z6875,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3495,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z979,(R (R (R Z4877 u8 8) u72 72) u103 103),Z979,Z979⟩,⟨(R (R Z1656 u80 80) u128 128),Z6262,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7170,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3741,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1144,(R Z5227 u103 103),Z1144,Z1144⟩,⟨(R u35 Z1984 35),Z6482,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2781,(R Z7477 u80 80),Z2781,Z2781⟩⟩,⟨⟨Z550,Z4450,Z550,Z550⟩,⟨Z1323,(R Z5671 u127 127),Z1323,Z1323⟩,⟨Z2243,Z6720,Z2243,Z2243⟩,⟨(R u60 Z2962 60),Z7844,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z693,(R (R Z4806 u8 8) u72 72),Z693,Z693⟩,⟨(R u29 Z1473 29),Z6036,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),Z6910,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3551,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1029 84),(R (R Z4899 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u35 (R Z1788 u33 33) 35),(R Z6306 u80 80),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z7243,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1180,(R Z5442 u127 127),Z1180,Z1180⟩,⟨Z2067,Z6602,Z2067,Z2067⟩,⟨(R Z2835 u127 127),Z7550,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z570,(R (R Z4738 u8 8) u72 72),Z570,Z570⟩,⟨Z1362,Z5754,Z1362,Z1362⟩,⟨(R u60 Z2261 60),(R Z6764 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3015⟩,⟨⟨Z750,(R (R Z4824 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1499 93),Z6080,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6951,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3385,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z803 u8 8),(R (R Z4845 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1552,Z6146,Z1552,Z1552⟩,⟨(R (R Z2485 u80 80) u128 128),Z7024,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z247,Z3615,Z247,Z247⟩,⟨(R u93 Z1088 93),Z4991,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1861,Z6382,Z1861,Z1861⟩,⟨(R u113 Z2714 113),Z7351,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,(R (R Z3994 u8 8) u72 72),Z502,Z502⟩,⟨(R (R Z1224 u8 8) u20 20),Z5535,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u98 Z2171 98),Z6654,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2856,Z7715,Z2856,Z2856⟩⟩,⟨⟨Z594,(R (R (R Z4760 u8 8) u72 72) u103 103),Z594,Z594⟩,⟨Z1407,Z5958,Z1407,Z1407⟩,⟨(R u45 Z2299 45),Z6835,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R (R Z4863 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1593 93),Z6212,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z7121,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3715,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1127,Z5062,Z1127,Z1127⟩,⟨Z1953,Z6440,Z1953,Z1953⟩,⟨Z2764,(R Z7437 u80 80),Z2764,Z2764⟩⟩,⟨⟨Z531,Z4138,Z531,Z531⟩,⟨(R u29 Z1266 29),Z5615,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2219,Z6692,Z2219,Z2219⟩,⟨Z2889,Z7815,Z2889,Z2889⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4778 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,Z6006,Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z6884,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1017 84),(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 Z1751 98),Z6272,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2555 113),(R Z7188 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3763,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1148,(R Z5267 u127 127),Z1148,Z1148⟩,⟨Z2001,Z6488,Z2001,Z2001⟩,⟨Z2785,Z7493,Z2785,Z2785⟩⟩,⟨⟨Z557,(R Z4510 u127 127),Z557,Z557⟩,⟨Z1345,Z5713,Z1345,Z1345⟩,⟨(R u60 Z2248 60),Z6728,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z2989⟩,⟨⟨Z714,(R (R Z4811 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1486 93),Z6050,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z6920,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3570,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1033 84),Z4906,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u35 Z1823 35),(R Z6330 u80 80),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u113 Z2612 113),Z7275,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1187,Z5464,Z1187,Z1187⟩,⟨(R (R Z2081 u72 72) u103 103),Z6610,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7576,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z574,(R (R Z4742 u8 8) u72 72),Z574,Z574⟩,⟨Z1370,Z5772,Z1370,Z1370⟩,⟨Z2270,Z6774,Z2270,Z2270⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z772 u80 80),(R (R Z4828 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),Z6090,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2398 45),Z6956,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z781,(R (R Z4833 u8 8) u72 72),Z781,Z781⟩,⟨(R u29 Z1510 29),Z6106,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2450,Z6975,Z2450,Z2450⟩⟩,⟨⟨(R Z189 u72 72),Z3581,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1038 84),Z4926,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u35 Z1828 35),(R Z6343 u80 80),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u60 Z2645 60),(R Z7296 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨Z1195,Z5471,Z1195,Z1195⟩,⟨(R u109 Z2121 109),Z6620,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2845 64),Z7630,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z579,(R (R Z4747 u8 8) u72 72),Z579,Z579⟩,⟨Z1382,Z5784,Z1382,Z1382⟩,⟨Z2279,(R Z6787 u80 80),Z2279,Z2279⟩,(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3422,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z6158,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),Z7066,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3649,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1102,Z5014,Z1102,Z1102⟩,⟨Z1871,Z6404,Z1871,Z1871⟩,⟨Z2734,Z7386,Z2734,Z2734⟩⟩,⟨⟨Z508,(R (R (R Z4018 u8 8) u72 72) u103 103),Z508,Z508⟩,⟨Z1231,Z5549,Z1231,Z1231⟩,⟨Z2178,Z6664,Z2178,Z2178⟩,⟨Z2867,Z7723,Z2867,Z2867⟩⟩,⟨⟨Z605,(R (R Z4766 u8 8) u72 72),Z605,Z605⟩,⟨Z1412,(R Z5970 u80 80),Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z6861,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨⟨Z88,Z3467,Z88,Z88⟩,⟨(R Z960 u20 20),(R (R Z4869 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u64 Z1624 64),Z6228,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2524 49),Z7154,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z314,Z3724,Z314,Z314⟩,⟨Z1134,Z5138,Z1134,Z1134⟩,⟨(R u98 Z1962 98),Z6462,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2773,(R Z7463 u80 80),Z2773,Z2773⟩⟩,⟨⟨Z541,Z4202,Z541,Z541⟩,⟨(R u93 Z1299 93),Z5653,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2236 u99 99),Z6704,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u113 Z2928 113),Z7825,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4799 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1450 84),Z6016,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2330 45),Z6896,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1022 84),(R (R Z4889 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6286,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2576 49),(R Z7197 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z3795,Z406,Z406⟩,⟨Z1158,(R Z5309 u127 127),Z1158,Z1158⟩,⟨Z2035,Z6512,Z2035,Z2035⟩,⟨Z2797,Z7539,Z2797,Z2797⟩⟩,⟨⟨Z563,(R Z4670 u127 127),Z563,Z563⟩,⟨Z1354,Z5736,Z1354,Z1354⟩,⟨Z2253,Z6745,Z2253,Z2253⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z721 u80 80),(R (R Z4816 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),Z6070,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R Z6939 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3366,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z789,(R (R Z4838 u8 8) u72 72),Z789,Z789⟩,⟨(R u93 Z1530 93),Z6120,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 Z2455 64),Z6986,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z218,Z3591,Z218,Z218⟩,⟨(R u29 Z1044 29),Z4956,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z6358,Z1838,Z1838⟩,⟨(R u84 Z2667 84),Z7312,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z488,Z3884,Z488,Z488⟩,⟨Z1199,(R Z5493 u127 127),Z1199,Z1199⟩,⟨Z2136,Z6632,Z2136,Z2136⟩,⟨(R u64 Z2849 64),Z7671,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z583,(R (R Z4753 u8 8) u72 72),Z583,Z583⟩,⟨Z1392,(R Z5833 u103 103),Z1392,Z1392⟩,⟨(R Z2289 u124 124),Z6801,(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z905 u20 20),(R (R Z4855 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1568 29),Z6178,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R Z7076 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z3684,Z282,Z282⟩,⟨Z1111,(R Z5029 u103 103),Z1111,Z1111⟩,⟨(R u109 Z1917 109),Z6422,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R Z7399 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z512,(R (R (R Z4046 u8 8) u72 72) u127 127),Z512,Z512⟩,⟨(R u84 Z1238 84),Z5587,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2189,Z6676,Z2189,Z2189⟩,⟨Z2873,Z7730,Z2873,Z2873⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4771 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1417 60),Z5982,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2316 109),Z6869,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3489,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u84 Z970 84),(R (R Z4874 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1653 u80 80),Z6246,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2531 49),Z7165,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3735,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1140,(R Z5168 u103 103),Z1140,Z1140⟩,⟨Z1974,Z6472,Z1974,Z1974⟩,⟨Z2777,(R Z7471 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z546,(R Z4338 u103 103),Z546,Z546⟩,⟨Z1315,(R Z5662 u127 127),Z1315,Z1315⟩,⟨(R Z2240 u99 99),Z6717,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2946,Z7838,Z2946,Z2946⟩⟩,⟨⟨Z684,(R (R Z4803 u8 8) u72 72),Z684,Z684⟩,⟨(R Z1462 u124 124),Z6024,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2336 45),(R Z6902 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3546,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1026 84),(R (R Z4894 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u35 Z1770 35),(R Z6298 u80 80),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 Z2588 49),Z7212,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z429,Z3813,Z429,Z429⟩,⟨Z1172,Z5434,Z1172,Z1172⟩,⟨(R Z2053 u8 8),Z6524,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2817,Z7543,Z2817,Z2817⟩⟩,⟨⟨Z567,(R (R Z4734 u8 8) u72 72),Z567,Z567⟩,⟨Z1358,(R Z5746 u127 127),Z1358,Z1358⟩,⟨Z2257,Z6757,Z2257,Z2257⟩,(R u60 Z3005 60)⟩,⟨⟨Z746,(R (R Z4820 u8 8) u72 72),Z746,Z746⟩,⟨(R u93 Z1495 93),Z6075,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R Z6943 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z798 u8 8),(R (R Z4842 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u93 Z1534 93),Z6138,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u128 128),Z7019,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z4980,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1858 98),Z6372,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2682 49),Z7340,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z497,(R (R Z3974 u8 8) u72 72),Z497,Z497⟩,⟨Z1210,Z5528,Z1210,Z1210⟩,⟨(R u98 Z2164 98),Z6640,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2853,Z7685,Z2853,Z2853⟩⟩,⟨⟨Z590,(R (R Z4757 u8 8) u72 72),Z590,Z590⟩,⟨Z1400,Z5907,Z1400,Z1400⟩,⟨(R Z2294 u124 124),Z6824,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z921 84),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1582 93),Z6192,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z7087,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3696,Z293,Z293⟩,⟨Z1119,(R (R Z5035 u103 103) u127 127),Z1119,Z1119⟩,⟨(R Z1946 u34 34),Z6430,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2760,(R Z7421 u80 80),Z2760,Z2760⟩⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,⟨(R Z1251 u72 72),(R Z5607 u127 127),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u35 Z2204 35),Z6682,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z2882,Z7803,Z2882,Z2882⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4775 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1429 60),Z5998,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2320 109),Z6876,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z980,(R (R (R Z4878 u8 8) u72 72) u103 103),Z980,Z980⟩,⟨(R (R Z1657 u80 80) u128 128),Z6266,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2552 113),(R Z7173 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3756,Z340,Z340⟩,⟨Z1145,(R Z5257 u127 127),Z1145,Z1145⟩,⟨Z1993,Z6484,Z1993,Z1993⟩,⟨Z2782,(R Z7481 u80 80),Z2782,Z2782⟩⟩,⟨⟨Z551,(R Z4466 u127 127),Z551,Z551⟩,⟨Z1327,Z5694,Z1327,Z1327⟩,⟨(R u60 Z2245 60),Z6724,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2965,Z7846,Z2965,Z2965⟩⟩,⟨⟨Z694,(R (R Z4807 u8 8) u72 72),Z694,Z694⟩,⟨(R u29 Z1483 29),Z6038,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),Z6911,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3563,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1030 84),(R (R (R Z4900 u8 8) u72 72) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z6324 u80 80),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2602 113),Z7245,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1181,Z5454,Z1181,Z1181⟩,⟨Z2070,Z6604,Z2070,Z2070⟩,⟨(R Z2836 u103 103),Z7557,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z571,(R (R Z4739 u8 8) u72 72),Z571,Z571⟩,⟨Z1365,Z5759,Z1365,Z1365⟩,⟨(R u60 Z2262 60),Z6766,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3018⟩,⟨⟨Z767,(R (R (R Z4825 u8 8) u72 72) u127 127),Z767,Z767⟩,⟨Z1500,Z6082,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6952,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3405,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4847 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z6148,Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u128 128),Z7029,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z255,Z3620,Z255,Z255⟩,⟨Z1091,Z4992,Z1091,Z1091⟩,⟨Z1862,Z6386,Z1862,Z1862⟩,⟨(R u113 Z2719 113),Z7375,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z503,(R (R Z3998 u8 8) u72 72),Z503,Z503⟩,⟨(R (R Z1226 u8 8) u20 20),Z5536,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2174,Z6656,Z2174,Z2174⟩,⟨(R u64 Z2857 64),Z7716,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z595,(R (R Z4761 u8 8) u72 72),Z595,Z595⟩,⟨Z1408,Z5962,Z1408,Z1408⟩,⟨(R u45 Z2302 45),Z6837,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3462,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z934,(R (R Z4864 u8 8) u72 72),Z934,Z934⟩,⟨Z1606,Z6214,Z1606,Z1606⟩,⟨(R u113 Z2519 113),Z7122,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3716,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1128,(R Z5072 u127 127),Z1128,Z1128⟩,⟨Z1954,Z6442,Z1954,Z1954⟩,⟨Z2768,(R Z7439 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z533,(R Z4158 u103 103),Z533,Z533⟩,⟨(R u93 Z1281 93),(R Z5616 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2221,Z6694,Z2221,Z2221⟩,⟨(R Z2892 u128 128),Z7818,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4779 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1441 84),Z6008,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2324 109),Z6885,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1018 84),(R (R Z4884 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u98 Z1753 98),Z6274,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z7190 u80 80),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3765,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1149,Z5275,Z1149,Z1149⟩,⟨Z2030,Z6502,Z2030,Z2030⟩,⟨Z2786,Z7504,Z2786,Z2786⟩⟩,⟨⟨Z559,(R Z4558 u103 103),Z559,Z559⟩,⟨Z1347,Z5715,Z1347,Z1347⟩,⟨Z2249,Z6729,Z2249,Z2249⟩,Z2990⟩,⟨⟨Z715,(R (R (R Z4812 u8 8) u72 72) u127 127),Z715,Z715⟩,⟨(R u93 Z1487 93),Z6054,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z6930,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3572,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1034 84),Z4910,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u35 Z1824 35),(R Z6334 u80 80),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2614 113),Z7278,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z460,Z3875,Z460,Z460⟩,⟨Z1191,(R Z5465 u103 103),Z1191,Z1191⟩,⟨(R u45 Z2084 45),Z6612,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,Z7610,Z2840,Z2840⟩⟩,⟨⟨Z575,(R (R (R Z4743 u8 8) u72 72) u103 103),Z575,Z575⟩,⟨Z1374,(R Z5773 u127 127),Z1374,Z1374⟩,⟨Z2272,Z6777,Z2272,Z2272⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z773 u80 80),(R (R Z4829 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),Z6092,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6959,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31026 ok31026)
