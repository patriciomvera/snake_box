import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s36958 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 1062946276331159600) (lf 57349)) (node (lf 1297089471254331416) (lf 7896107270340352737310) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 9298023808193998979228) (lf 1130494776941264932) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114603743) (lf 7305703363693911605260) (lf 17114603743) (lf 17114603743))) (node (node (lf 109960357789828) (lf 3506557) (lf 9076861042636729712710) (lf 109960357789828)) (node (lf 130304007577771) (lf 116560312827956) (lf 130304007577771) (lf 130304007577771)) (node (lf 126457260597382) (lf 1130534360165761072) (lf 126457260597382) (lf 126457260597382)) (node (lf 860233) (lf 8560036929110215540756) (lf 860233) (lf 860233))) (node (node (lf 46732801187861) (lf 109962840309806) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 738675560167014408) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 129752774836312) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662549) (lf 1044917583902081046) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825410071) (lf 98966247473176) (lf 3825410071) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 1130517865209397262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 7305658325498614562824) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980385985) (lf 9076843009546522525732) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 8560181064089500958776) (lf 2483101701)) (node (lf 100617059360903) (lf 9297978762848117375020) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 137999715860516) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1062926485121859596) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 112160387203096) (lf 9076861061328427384936) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 8265096208204882935862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 1130533261190987832) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 8560172037099036901396) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516339626117) (lf 109963377180726) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 1044920334828765192) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034097864) (lf 1071986464089030764) (lf 15034097864) (lf 15034097864)) (node (lf 13798732086115580952630) (lf 6789194542823244169252) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 101715094462613) (lf 116558433779736) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 1130500273425743892) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210304249880) (lf 7305739390291907379208) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3342681) (lf 8560181070686570725444) (lf 13221666949)) (node (lf 7046750217) (lf 100067235512366) (lf 7046750217) (lf 7046750217)) (node (lf 46734412161093) (lf 1130511269750145062) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 9076536752677232869390) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453707914) (lf 116558702215196) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318524477583) (lf 9371900858127027437632) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 1130533261996294212) (lf 128106595131529) (lf 128106595131529)) (node (lf 139654017663206) (lf 7231862349700968775702) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 47832447049751) (lf 112163608428616) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 747682759690207244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 8707493781512778776584) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007225) (lf 8781478931584518651940) (lf 2007225) (lf 2007225))) (node (node (lf 1286173) (lf 7895981168451274506268) (lf 1286173) (lf 1286173)) (node (lf 2056381) (lf 1098963531162615828) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 8707754990291166740488) (lf 1728667) (lf 1728667)) (node (lf 3391763) (lf 1071947978161979430) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208302727) (lf 3195253) (lf 9076843027138708570180) (lf 11208302727)) (node (lf 15772016811) (lf 7084369478396991160372) (lf 15772016811) (lf 15772016811)) (node (lf 954875284611965060) (lf 1130538757541249062) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7449927751) (lf 9076861011850404134926) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 139648580960286) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622125) (lf 8265105227498765598796) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162629) (lf 1130534361642156102) (lf 59928820162629) (lf 59928820162629)) (node (lf 1657384043480219696) (lf 8560081966206000955414) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 118208171532435) (lf 123159530176596) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 1071941932861472780) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 8707538817509052563464) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549869) (lf 9002902910864219226148) (lf 16980549869) (lf 16980549869))) (node (node (lf 855771350710796430) (lf 8265060165114212745244) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389140541) (lf 936833944711200790) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 9076861008551869251592) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 8560172052492199690288) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 8781695110963702595632) (lf 155659)) (node (lf 3557138469) (lf 117658348077086) (lf 3557138469) (lf 3557138469)) (node (lf 4362592287) (lf 1130504672546062372) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 7231952416195958210572) (lf 17114587295) (lf 17114587295))) (node (node (lf 1138699) (lf 3408255) (lf 1107999865461997648) (lf 1138699)) (node (lf 103915728511141) (lf 9298113875234985246772) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 1130538758212337712) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 8560081965106489327636) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371656237060) (lf 123156980039726) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16308936883) (lf 792718755695558664) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 134150821412952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980549845) (lf 9076843001849941131286) (lf 16980549845) (lf 16980549845))) (node (node (lf 48932092846103) (lf 7896026202248525037592) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813337) (lf 1130531059349127182) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 8707610875103090622472) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 6789194543922755797030) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 936849883469054008) (lf 4630618117)) (node (lf 126455515504774) (lf 9371810775139363586092) (lf 126455515504774) (lf 126455515504774)) (node (lf 17114325167) (lf 1130533259848810532) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 6493920524759159963662) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136196747268) (lf 123155503644696) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 112163071557696) (lf 1433647) (lf 1433647)) (node (lf 57730333810761) (lf 1130537659237564472) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127590573) (lf 8781541973183208931348) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6641530511650192507012) (lf 117659958689846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 1071941932593037320) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 1108015258624950299) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 792723700276658212) (lf 17114783959) (lf 17114783959))) (node (node (lf 84122707067016) (lf 139648178307096) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416622745) (lf 1130511268542185492) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 9002839845076273135624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326217) (lf 8560172046994641551398) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 9076689904751377694788) (lf 1006706695)) (node (lf 3825508361) (lf 105564793733166) (lf 3825508361) (lf 3825508361)) (node (lf 11953868503918762827780) (lf 1130517866820010022) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443613413) (lf 8707655914397899292686) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879698046982) (lf 139648446742556) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403519221903) (lf 7822338331533634011208) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560226109437932765320) (lf 1130537660042870852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139654017630382) (lf 8560027923010472411158) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 84023517546404981246148614) (lf 139651399532616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 828747552983023628) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 5534689829625983565832) (lf 121510330671253) (lf 121510330671253)) (node (lf 1024123) (lf 7674728330355460833316) (lf 1024123) (lf 1024123))) (node (node (lf 85837127663780156267462668) (lf 98966515908636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 738675561106538518) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 8560226073697495678984) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 9076843010646034153510) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 8707800060372300988486) (lf 13355835527)) (node (lf 26941055131661) (lf 8264961099116549947444) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 1130511270421233712) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 6493992585651732906004) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 105564659515436) (lf 10134659219) (lf 10134659219)) (node (lf 4362477615) (lf 139652204838996) (lf 4362477615) (lf 4362477615)) (node (lf 100344827885064449117683724) (lf 1130538759688732742) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443662547) (lf 828744800714293270) (lf 16443662547) (lf 16443662547))) (node (node (lf 6715326495144419672198) (lf 138553498501216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 698139315632504846) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 6789140484234552836104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529118) (lf 8707800041680603316260) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140077751713934) (lf 139648446742556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 1130531059885998102) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 6125057699778824273932) (lf 16980353237) (lf 16980353237)) (node (lf 3260711) (lf 8560181059691454447664) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 9076897059339120836656) (lf 1204357)) (node (lf 98967590576260) (lf 6715425585324827770924) (lf 98967590576260) (lf 98967590576260)) (node (lf 8523341879) (lf 891802896575283236) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 882782498684698636) (lf 15101321425) (lf 15101321425))) (node (node (lf 9597722763) (lf 3539327) (lf 9003074071839315427408) (lf 9597722763)) (node (lf 130304812916909) (lf 105565330604086) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933703852103) (lf 1130512370469748792) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726059) (lf 7231952420594004721684) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (node (lf 1089971177462849682) (lf 882790748243132424) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1712209) (lf 1062977065811017832) (lf 1712209) (lf 1712209)) (node (lf 16443416757) (lf 7231871364596804927524) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759285257) (lf 7896071238244798824472) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 1098963530759962638) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 7231916385199915925512) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260675) (lf 792724799788285990) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 1098979471933505592) (lf 9463472261)) (node (lf 3825524773) (lf 7822338316140471222316) (lf 3825524773) (lf 3825524773)) (node (lf 11806208975238779568176) (lf 1130537657895387172) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 6789140487533087719438) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 94568469331996) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026049777679) (lf 116561118134336) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 1130512371275055172) (lf 114912455614661) (lf 114912455614661)) (node (lf 1067481769849749676) (lf 1062930883168370708) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957683957892) (lf 109964048269376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025301) (lf 1107970729612066824) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771796639890) (lf 1099009161364930670) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9372058511608756486326) (lf 9002803831672416895012) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101165338624136) (lf 86871887822876) (lf 101165338624136) (lf 101165338624136)) (node (lf 499755) (lf 85222083985428) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 882780299661443080) (lf 2056413) (lf 2056413)) (node (lf 3260685) (lf 8560181054193896308774) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 9002947964452679057476) (lf 1543626759)) (node (lf 7046897713) (lf 109962840309806) (lf 7046897713) (lf 7046897713)) (node (lf 117111747322053) (lf 1130531060959739942) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 8560172033800502018062) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879698046982) (lf 100066161770526) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458745999) (lf 7896161336625625464904) (lf 131404458745999) (lf 131404458745999)) (node (lf 7181279307) (lf 1130517868967493702) (lf 7181279307) (lf 7181279307)) (node (lf 7449944145) (lf 9076536757075279380502) (lf 7449944145) (lf 7449944145))) (node (node (lf 118207768879251) (lf 123158993305676) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 1130512367516958732) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364884) (lf 8559955857719852957704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056435) (lf 8781532974780047196196) (lf 2056435) (lf 2056435))) (node (node (lf 990878240020267148) (lf 100066027552796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1400987) (lf 792718756635082774) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 1044909887320686600) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 7674674293757002055728) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 1062958370959065158) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 7896071253637961613364) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736550504451858438) (lf 1130517867491098672) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577847527) (lf 7674584206371291693076) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 116559775957036) (lf 14161207443) (lf 14161207443)) (node (lf 532529) (lf 139653010145376) (lf 532529) (lf 532529)) (node (lf 114912724082829) (lf 1130531063778312272) (lf 114912724082829) (lf 114912724082829)) (node (lf 16309182643) (lf 8560172038198548529174) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900678) (lf 85772107743256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 1130494775464869902) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 738665111585325064) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457101795695841518534718) (lf 1044925280483475492) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4362330137) (lf 7527055295275178770462) (lf 4362330137) (lf 4362330137)) (node (lf 12953559213) (lf 1130534358420930582) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 7305649320498383061004) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 9076689893756261417008) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 80273610948740) (lf 3227975) (lf 8560172056890246201400) (lf 80273610948740)) (node (lf 1026919682631049348) (lf 7822230229749414133804) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575607) (lf 936838892849070116) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 8707800028486463782924) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 95667712540696) (lf 1108013059601662040) (lf 13624270987)) (node (lf 130303739076749) (lf 7896107283534492270646) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964745) (lf 138001058037816) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 8560117993903508357140) (lf 1941613) (lf 1941613))) (node (node (lf 117108525703317) (lf 123157382692916) (lf 117108525703317) (lf 117108525703317)) (node (lf 64325255864341) (lf 936833943771676680) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791060552) (lf 1099005862830047336) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826975031351) (lf 8560036937906308562980) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972893705) (lf 7822320290746845429784) (lf 5972893705) (lf 5972893705)) (node (lf 106115288719541) (lf 1130493676355878932) (lf 106115288719541) (lf 106115288719541)) (node (lf 103971162662587912732344344) (lf 8560081958509419560968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326211) (lf 7231952430489609371686) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 9003074058645175894072) (lf 10000375941)) (node (lf 3288653833) (lf 7896161321232462676012) (lf 3288653833) (lf 3288653833)) (node (lf 12953559217) (lf 1130500274633703462) (lf 12953559217) (lf 12953559217)) (node (lf 7315693637) (lf 738668410120208398) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 105563585773596) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957943850287122137102) (lf 139650862661696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455614601) (lf 138001863344196) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 9076861015148939018260) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 738667307118845964) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 1108019659154571380) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023657) (lf 7674674287159932289060) (lf 2023657) (lf 2023657))) (node (node (lf 1286299) (lf 6641602571436743295004) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 1062934734143586324) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 9076680864566774104072) (lf 2056415) (lf 2056415)) (node (lf 3211535) (lf 936839987864404006) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 1071964470836396100) (lf 4764917767)) (node (lf 11745468587) (lf 123156980039726) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 1130534359494672422) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 936826793724870670) (lf 7986815079) (lf 7986815079))) (node (node (lf 86871016292486) (lf 116558836432926) (lf 86871016292486) (lf 86871016292486)) (node (lf 8781505959783715651726) (lf 138552156323916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772246155) (lf 1130531063107223622) (lf 15772246155) (lf 15772246155)) (node (lf 7315726385) (lf 8560036930209727168534) (lf 7315726385) (lf 7315726385))) (node (node (lf 100615582834823) (lf 1753174) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 1044920335097200652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 6789077433839769534472) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347516) (lf 891802892078989348) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302559) (lf 7527172387765978988572) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 882790749182656534) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 8707908112678497615880) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 9076626843361478115376) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205143286557491204) (lf 3391869) (lf 8707908146763358076998) (lf 9740205143286557491204)) (node (lf 90673421238059478307651596) (lf 7822320306140008218676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127007083520135) (lf 1130531061630828592) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781927) (lf 9002749779680795328532) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509587) (lf 139649520484396) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879694508) (lf 698139315229851656) (lf 11879694508) (lf 11879694508)) (node (lf 130306155323589) (lf 1130537660848177232) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329169461) (lf 8707754997987748134934) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 7527046284777389129752) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 1130504671069667342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 9076536749378697986056) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089185) (lf 1107975676206186532) (lf 2089185) (lf 2089185))) (node (node (lf 6509797401) (lf 7896026205547059920926) (lf 6509797401) (lf 6509797401)) (node (lf 16980091061) (lf 1130538756467507222) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 8781388846397831544844) (lf 8523604055) (lf 8523604055)) (node (lf 3424567) (lf 8781587024572645507120) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 1071953475720118320) (lf 90117)) (node (lf 1297089473536049176) (lf 112160789856286) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1564735) (lf 792723704772952100) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 8560081960708442816524) (lf 15101321375) (lf 15101321375))) (node (node (lf 900803497552822404) (lf 3539325) (lf 1044949469739286608) (lf 900803497552822404)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575462789254) (lf 1098975076504469552) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257865) (lf 6789194534027151147028) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980732527781374738436) (lf 112161863598126) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 1130493675550572552) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 138004547862616) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662517) (lf 1071939182068957206) (lf 16443662517) (lf 16443662517))) (node (node (lf 5972893719) (lf 7084369463003828371480) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 85221681332238) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 7674593206973476683784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1843393) (lf 9003074047650059616292) (lf 1843393) (lf 1843393)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 8707755016679445807160) (lf 4630585349)) (node (lf 127005875364007) (lf 105564659515436) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 1044925283906158628) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 8707908114877520871436) (lf 1990885) (lf 1990885))) (node (node (lf 9887652997285959254020) (lf 1245208) (lf 9076870070726705397868) (lf 9887652997285959254020)) (node (lf 8707709976289488486540) (lf 9371954895824997842998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745221) (lf 1071957876786708536) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792233005) (lf 891794095985967124) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670533) (lf 112162400469046) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 1130531058946473992) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734856) (lf 1130534364192292972) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783987) (lf 7231916400593078714404) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462601) (lf 117657945423896) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 828747553519894548) (lf 12416639129) (lf 12416639129)) (node (lf 761939) (lf 828737104132898824) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 8707691956389057855526) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 8707755023276515573828) (lf 13221798021)) (node (lf 3825606693) (lf 7822239238048180518958) (lf 3825606693) (lf 3825606693)) (node (lf 55531042086981) (lf 891803996086911014) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 7305658328797149446158) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980775231620) (lf 117658213859356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 8265105220901695832128) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 1071964473856475204) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983726) (lf 7305649325995941199894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84022336846697872777953286) (lf 1638472) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 1130494775330652172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 6051171642093026263048) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443580601) (lf 9002839860469435924516) (lf 16443580601) (lf 16443580601))) (node (node (lf 1946329101) (lf 9297933718055750565916) (lf 1946329101) (lf 1946329101)) (node (lf 1564851) (lf 1130537656821645332) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 8781541966586139164680) (lf 2056395) (lf 2056395)) (node (lf 3195157) (lf 1107976775717814310) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 9076861041537218084932) (lf 13355786375)) (node (lf 15771984011) (lf 7379517383576880857140) (lf 15771984011) (lf 15771984011)) (node (lf 1026932878649892996) (lf 828759098861748272) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986798663) (lf 6051207677487115059220) (lf 7986798663) (lf 7986798663))) (node (node (lf 1204243) (lf 95669054717996) (lf 1204243) (lf 1204243)) (node (lf 3288719405) (lf 9372081008709192351820) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 1098987171132375110) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990771) (lf 8707655918795945803798) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488007) (lf 138552693194836) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091735) (lf 1130534357749841932) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254295) (lf 8781325793804024987656) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664527069) (lf 9076689887159191650340) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999886538786652302) (lf 9298077833243826683932) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 1130517865746268182) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 6051171644292049518604) (lf 16980386013) (lf 16980386013)) (node (lf 3309861) (lf 9076680886557006659632) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1161938600137375748) (lf 3195205) (lf 8781713125362212110384) (lf 1161938600137375748)) (node (lf 10773348927599370608644) (lf 139648580960286) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8523358271) (lf 882795697320525860) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 7305739392490930634764) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3441023) (lf 8707908152260916215888) (lf 1006739467)) (node (lf 97318390243469) (lf 9371900851529957670964) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964805) (lf 882806692436803640) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 8707655917696434176020) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 138550143057966) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 1130500272620437512) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 138005084799064) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980549813) (lf 9076861016248450646038) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677893641) (lf 7527136356769936703512) (lf 1677893641) (lf 1677893641)) (node (lf 4362543159) (lf 1062934733740933134) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348809) (lf 9002758780282980319240) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 7231916401692590342182) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 8560226100085774745656) (lf 2483200005)) (node (lf 126456052375686) (lf 7527172396562072010796) (lf 126456052375686) (lf 126456052375686)) (node (lf 17114325151) (lf 1071946881670430756) (lf 17114325151) (lf 17114325151)) (node (lf 133056612319460) (lf 6051207674188580175886) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 9887797121271134789636) (lf 138548666662936) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 26941189316623) (lf 7822338327135587500096) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933703852041) (lf 1107986673805738040) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307497500845) (lf 8781587009179482718228) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822122132367603810436) (lf 123157516910646) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 1130534357481406472) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 1108015261108060268) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 8560081973902582349860) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165338640532) (lf 7896161310237346398232) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526425) (lf 891797948303196180) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 9076626821371245559816) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 8707745999584586399782) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 936856480538820676) (lf 1543577607)) (node (lf 7046897701) (lf 7822284274044454305838) (lf 7046897701) (lf 7046897701)) (node (lf 11953940561512800755716) (lf 91269867700262) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676933) (lf 7305739393590442262542) (lf 15906676933) (lf 15906676933))) (node (node (lf 1215988393071165446) (lf 94568603549726) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 96218744414351) (lf 117661166649416) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044945627757707400) (lf 1107993270875504708) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976937) (lf 8707601875600417259542) (lf 7449976937) (lf 7449976937))) (node (node (lf 84023517546408279848181766) (lf 1671244) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424767508519) (lf 1130504670935449612) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 6789068426640514777096) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040507) (lf 882795692824231972) (lf 1040507) (lf 1040507))) (node (node (lf 103914386137229) (lf 7822230220953321111580) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466539) (lf 1130493676490096662) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 8707800026287440527368) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 9076861025044543668262) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208417415) (lf 3277175) (lf 9002947965552190685254) (lf 11208417415)) (node (lf 26941055082509) (lf 7379562419573154644020) (lf 26941055082509) (lf 26941055082509)) (node (lf 1468229559387750471) (lf 891809493645049904) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16577798375) (lf 6789140490831622602772) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 109962706092076) (lf 12013707411) (lf 12013707411)) (node (lf 4362477613) (lf 123159664394326) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 114359611883600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662515) (lf 8560117995003019984918) (lf 16443662515) (lf 16443662515))) (node (node (lf 7895918115861830975622) (lf 139653010145376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 698140415144149006) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 7231862342004387381256) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529086) (lf 8781587017975575740452) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2080612377) (lf 7896161312436369653788) (lf 2080612377) (lf 2080612377)) (node (lf 8389107757) (lf 1062934734277804054) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 6493992581253686394892) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 8707755012281399296048) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 7305793459875714990136) (lf 1138823)) (node (lf 125356406571173) (lf 7084360466799689891884) (lf 125356406571173) (lf 125356406571173)) (node (lf 4228243487) (lf 891802894427799588) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 8560172032700990390284) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476770955) (lf 85772107743256) (lf 9076861048134287851600) (lf 11476770955)) (node (lf 130304007577741) (lf 7822284278442500816950) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874311) (lf 936849887965347896) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 7305739396888977145876) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670547) (lf 112162266251316) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 1130511267736879112) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 1130533264412213352) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461493) (lf 7305658340891777351716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945329673) (lf 8265006119719660945432) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542169) (lf 1107970730014720014) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 7305703361494888349704) (lf 53332287332377) (lf 53332287332377)) (node (lf 3285391) (lf 8560081975002093977638) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 1107986671322464312) (lf 10000343173)) (node (lf 2617548809) (lf 7896125292435443646508) (lf 2617548809) (lf 2617548809)) (node (lf 106115691389105) (lf 1107975678689460260) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 7231862345302922264590) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 95667980976156) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 117660629778496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147973) (lf 936856485035114564) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930401964) (lf 8707908119275567382548) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7822230220957885309060) (lf 112163071557696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 1130538755527983112) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 1130537662861443182) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 9076590807967389319204) (lf 2023669) (lf 2023669))) (node (node (lf 237595) (lf 9297870667660967264284) (lf 237595) (lf 237595)) (node (lf 516139) (lf 137998642118676) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 8560172030501967134728) (lf 1810587) (lf 1810587)) (node (lf 3293453) (lf 8707755006783841157158) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 9076734940747651481668) (lf 2617368583)) (node (lf 7046832137) (lf 7822320302841473335342) (lf 7046832137) (lf 7046832137)) (node (lf 125907840344261) (lf 1062940781927301158) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 7674737325460087685134) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 105563719991326) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 9298113886230101524552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5167996939) (lf 108862053744710) (lf 5167996939) (lf 5167996939)) (node (lf 7449944113) (lf 6494001593950499291158) (lf 7449944113) (lf 7449944113))) (node (node (lf 87421443301511) (lf 138552156323916) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633159703) (lf 936833944040112140) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 8707529810309797806088) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056427) (lf 9002893903664964468772) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873428) (lf 7822239228152575868956) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056363) (lf 1130500273559961622) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1062924286098604040) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 828759094365454384) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1071965570348023878) (lf 1122313)) (node (lf 59926403915789) (lf 9298023803242437673012) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468229559387742214) (lf 96767425839152) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040911047) (lf 738671708655091732) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161436819) (lf 117659287601196) (lf 14161436819) (lf 14161436819)) (node (lf 106114751783085) (lf 698134917183275016) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871749) (lf 1062963871671484496) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056519836713138) (lf 7674737329858134196246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551422750854) (lf 7084261376612771282968) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 792718756098211854) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 8560027915313891016712) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783983) (lf 1062939679261392932) (lf 17114783983) (lf 17114783983))) (node (node (lf 6509813785) (lf 95668115193886) (lf 6509813785) (lf 6509813785)) (node (lf 12953559197) (lf 1098963531296833558) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 7674584201973245181964) (lf 6510338135) (lf 6510338135)) (node (lf 3457327) (lf 936845485422542896) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1089541) (lf 3260743) (lf 9002893914660080746552) (lf 1089541)) (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 936838890701586468) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 8781587004781436207116) (lf 942183) (lf 942183))) (node (node (lf 7453250302387237781643) (lf 98966247473176) (lf 1071986461069115480) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 116560447045686) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259986953) (lf 1044936279022436408) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501035) (lf 8707691946493453205524) (lf 8389501035) (lf 8389501035))) (node (node (lf 99516071190661) (lf 138550545711156) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 1130517864806744072) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 1130537662458789992) (lf 123709085556937) (lf 123709085556937)) (node (lf 65427854778423) (lf 8707610890496253411364) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 5973155865) (lf 7896107267041817853976) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974297) (lf 747682760227078164) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691792317210438565912) (lf 8707655911099364409352) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3350935) (lf 7305739406784581795878) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3227993) (lf 9076861034940148318264) (lf 11074117765)) (node (lf 7046832167) (lf 9372080991117006307372) (lf 7046832167) (lf 7046832167)) (node (lf 12953526449) (lf 828753601303609382) (lf 12953526449) (lf 12953526449)) (node (lf 7852564549) (lf 8560027918612425900046) (lf 7852564549) (lf 7852564549))) (node (node (lf 774704907278172292) (lf 109961632350236) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318524510375) (lf 7896161332227578953792) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147913) (lf 1044942876092203076) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735087) (lf 6125057705276382412822) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447000599) (lf 123158187999296) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 738675560435449868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 1130538762775740532) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023609) (lf 828752497295687716) (lf 2023609) (lf 2023609))) (node (node (lf 1302683) (lf 7084324429206577840156) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 1130533258775068692) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 7674737322161552801800) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 8560226090190170095654) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 1107993268392230980) (lf 4765048839)) (node (lf 11611234443) (lf 138550143057966) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 1098969578946330662) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 8560226076996030562318) (lf 7047274567) (lf 7047274567))) (node (node (lf 95667109314694) (lf 117658348077086) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959783715618958) (lf 139651667968076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128656552321162) (lf 1062958374113345606) (lf 128656552321162) (lf 128656552321162)) (node (lf 7315529777) (lf 7305703369191469744150) (lf 7315529777) (lf 7315529777))) (node (node (lf 118207768879239) (lf 1835104) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730988573316399126) (lf 1130531059214909452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587159) (lf 7231799291609604079624) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020088513050675216444) (lf 8560181053094384680996) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2080563215) (lf 8265042150715703230492) (lf 2080563215) (lf 2080563215)) (node (lf 4362575925) (lf 1130511268676403222) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 8781695088973470040072) (lf 6241755165) (lf 6241755165)) (node (lf 3178785) (lf 7305793455477668479024) (lf 3178785) (lf 3178785)))) (node (node (node (lf 110511187370119) (lf 3416479) (lf 9003056051943247773766) (lf 110511187370119)) (node (lf 90673421238059478307602444) (lf 8265042163909842763828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023044231) (lf 1062946279485440048) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 9076536755975767752724) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 98967723868206) (lf 29139004497941) (lf 29139004497941)) (node (lf 105564995961004) (lf 1130484879457419272) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724033677) (lf 1130538760359821392) (lf 114912724033677) (lf 114912724033677)) (node (lf 13724936101522781798484) (lf 936831191771381782) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31337759301653) (lf 7895981166252251250712) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 882790748645785614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 6494001586253917896712) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089153) (lf 8707908128071660404772) (lf 2089153) (lf 2089153))) (node (node (lf 6510092317) (lf 9371765731446508404766) (lf 6510092317) (lf 6510092317)) (node (lf 12684992669) (lf 747687700647411739) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 7305658327697637818380) (lf 6376054815) (lf 6376054815)) (node (lf 3506491) (lf 9002947953457562779696) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 1107982273275953200) (lf 155653)) (node (lf 1297089473536032792) (lf 8265060166213724373022) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592311) (lf 1130500274499485732) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 8707655913298387664908) (lf 17114587351) (lf 17114587351))) (node (node (lf 109961364447366) (lf 3359103) (lf 1062963868517204048) (lf 109961364447366)) (node (lf 130303739125925) (lf 7896161325630509187124) (lf 130303739125925) (lf 130303739125925)) (node (lf 126458200121478) (lf 1130537658700693552) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638241481) (lf 7305703368091958116372) (lf 15638241481) (lf 15638241481))) (node (node (lf 83418980840616371656237074) (lf 1425454) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12282405043) (lf 747682759421771784) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 130852286480472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664576181) (lf 1107967979624792086) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301641) (lf 100065759117336) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 137998239465486) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 747672310840082440) (lf 53332287348821) (lf 53332287348821)) (node (lf 139654889996480) (lf 9076861023945032040484) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 9002902921859335503928) (lf 1409392645)) (node (lf 100067236438150) (lf 7822284272944942678060) (lf 100067236438150) (lf 100067236438150)) (node (lf 17114325175) (lf 1130531060825522212) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 9076861010750892507148) (lf 1925351) (lf 1925351))) (node (node (lf 9887797112474035109892) (lf 116558433779736) (lf 9076897092324469669996) (lf 9887797112474035109892)) (node (lf 8707709974640019669132) (lf 109964048269376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166948361) (lf 1130534360702631992) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639725) (lf 8560181044298291658772) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136348821) (lf 1490998) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573477) (lf 1062934733338279944) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 1099008061853302892) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 7305703376888051138596) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094446217) (lf 123155503644696) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 1130504671472320532) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 8560117987306438590472) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 9002839861568947552294) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3473755) (lf 8781541999571487998020) (lf 7231862348606289805445)) (node (lf 3288637449) (lf 7896026214343152943150) (lf 3288637449) (lf 3288637449)) (node (lf 46734412128261) (lf 1130512369261789222) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 8560036925811680657422) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015240155279) (lf 9372081002112122585152) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044949476249747652) (lf 1130534361507938372) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407344877742) (lf 7674584207470803320854) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517438318590189256710) (lf 117661166649416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 792718755963994124) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 6124958618387998687240) (lf 117112149942421) (lf 117112149942421)) (node (lf 1908921) (lf 9076626836764408348708) (lf 1908921) (lf 1908921))) (node (node (lf 4093878293) (lf 95667980976156) (lf 4093878293) (lf 4093878293)) (node (lf 1564843) (lf 1107970730417373204) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 9076689871766028861448) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 8707908129171172032550) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3309941) (lf 936857580050448454) (lf 10134610055)) (node (lf 1053937981860438154) (lf 7822239241346715402292) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026937276696404100) (lf 1130504673351368752) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986798631) (lf 675621313871790100) (lf 7986798631) (lf 7986798631))) (node (node (lf 1543675923) (lf 98967589650476) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 117661971955796) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162573) (lf 1130537660177088582) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986913395) (lf 9076590800270807924758) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 139652204838996) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 1098963530625744908) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 6125057697579801018376) (lf 65426780905495) (lf 65426780905495)) (node (lf 9335178535360133824700) (lf 936838888352776228) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581552459926) (lf 116558702215196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 85222218203158) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 6051198665889813790732) (lf 15101304989) (lf 15101304989)) (node (lf 3326245) (lf 7674737344151785357360) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 9003074054247129382960) (lf 1106053)) (node (lf 99517413499013) (lf 7896161313535881281566) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 1130511269615927332) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 8707691942095406694412) (lf 6510288977) (lf 6510288977))) (node (node (lf 2885804043) (lf 3473791) (lf 8781695128555888640080) (lf 2885804043)) (node (lf 130304007577765) (lf 7379562420672666271798) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 1130511270958104632) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 8781442893991406600212) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 139649654702126) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308953267) (lf 828747552714588168) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 135250333057112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547861) (lf 6494001601647080685604) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410069) (lf 105563317338136) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 1071941932995690510) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348761) (lf 9076545756577952743432) (lf 53332287348761) (lf 53332287348761)) (node (lf 3219847) (lf 7305703377987562766374) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 1044936275599753272) (lf 4630683653)) (node (lf 1035927981531652230) (lf 7822320301741961707564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1581121) (lf 1130534359360454692) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 6125057700878335901710) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 139648178307096) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060967) (lf 9298077853035035983936) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 1130538758749208632) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598604) (lf 9002947938064399990804) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7822230220957885309074) (lf 138550679928886) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 1098963530357309448) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 1108015258960576620) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 8707655926492527198244) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 8265096191712208519192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 1130512368053829652) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 7305793433487435923464) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 7674737338654227218470) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 8560226106682844512324) (lf 2617319431)) (node (lf 7046733833) (lf 8265006131814288850990) (lf 7046733833) (lf 7046733833)) (node (lf 11953940565910847266820) (lf 137999850078246) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906676901) (lf 7305793436785970806798) (lf 15906676901) (lf 15906676901))) (node (node (lf 1215997189164187654) (lf 95668115193886) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 131403384971407) (lf 123158724870216) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747592) (lf 1130538759554515012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976913) (lf 8781388851895389683734) (lf 7449976913) (lf 7449976913))) (node (node (lf 87421443301523) (lf 116561923440716) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 882790748511567884) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364932) (lf 7305577260705321746440) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072827) (lf 8560172045895129923620) (lf 2072827) (lf 2072827))) (node (node (lf 121508719730837) (lf 8264952078723155656732) (lf 121508719730837) (lf 121508719730837)) (node (lf 1466523) (lf 747682760361295894) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 9002947931467330224136) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 7231952435987167510576) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3309943) (lf 9076734941847163109446) (lf 13355901063)) (node (lf 59926672416805) (lf 7527136372163099492404) (lf 59926672416805) (lf 59926672416805)) (node (lf 1468220762355195910) (lf 1130512369932877872) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15638257863) (lf 7231862348601457147924) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 112161729380396) (lf 14161191059) (lf 14161191059)) (node (lf 401453) (lf 139652339056726) (lf 401453) (lf 401453)) (node (lf 100344827939109294114897932) (lf 138002668650576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880275) (lf 8781478923887937257494) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900690) (lf 139654889193596) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418983) (lf 738675560569667598) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 7305649318299359805448) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093884496544902398014) (lf 9002947946860493013028) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4362330141) (lf 6420241643651337650206) (lf 4362330141) (lf 4362330141)) (node (lf 8389107741) (lf 1130533258909286422) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 6789140486433576091660) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 8781541988576371720240) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 7674728341350577111096) (lf 1204359)) (node (lf 125355869642884) (lf 7379508371979579588652) (lf 125355869642884) (lf 125355869642884)) (node (lf 8523341871) (lf 1130512369127571492) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 891789697939456012) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624254603) (lf 86871619387416) (lf 1062977062656868440) (lf 13624254603)) (node (lf 103915460010125) (lf 7896071254737473241142) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120453641) (lf 1130517868027969592) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 7674674278363839266836) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657349) (lf 1474612) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 891797947497889800) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 1071984265065775208) (lf 6510223437) (lf 6510223437)) (node (lf 9298262528114529304756) (lf 7674593222366639472676) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48932092846101) (lf 9371810764144247308312) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825639449) (lf 698140415546802196) (lf 3825639449) (lf 3825639449)) (node (lf 48933972287513) (lf 7674638242969750470664) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293443) (lf 8707655927592038826022) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 8707908139066776682552) (lf 11074084997)) (node (lf 7046750245) (lf 9371864818334892130348) (lf 7046750245) (lf 7046750245)) (node (lf 12953575601) (lf 1130538757407031332) (lf 12953575601) (lf 12953575601)) (node (lf 7047258149) (lf 7305649321597894688782) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093893) (lf 98966515908636) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957880799342247591950) (lf 123158187999296) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 110514274869385) (lf 1130517868833275972) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298226494919463764140) (lf 9076843000750429503508) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 1572928) (lf 1237015) (lf 1237015)) (node (lf 134702859460773) (lf 698139315498287116) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972369477) (lf 1108016360619688046) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896681) (lf 7231952429390097743908) (lf 16577896681) (lf 16577896681))) (node (node (lf 253979) (lf 9371657643955939688476) (lf 253979) (lf 253979)) (node (lf 417835) (lf 1044920335634071572) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 8707745983091911983112) (lf 1827027) (lf 1827027)) (node (lf 3326221) (lf 9002902911963730853926) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 1044942872669519940) (lf 4764852231)) (node (lf 7046897673) (lf 7822338317239982850094) (lf 7046897673) (lf 7046897673)) (node (lf 112713432342661) (lf 1130533259983028262) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 891790797451083790) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 112160789856286) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 117661435084876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 138001997561926) (lf 15772262603) (lf 15772262603)) (node (lf 7449747505) (lf 6789149499130388987926) (lf 7449747505) (lf 7449747505))) (node (node (lf 100615985504407) (lf 139651667968076) (lf 100615985504407) (lf 100615985504407)) (node (lf 93694038668630720082395158) (lf 1130517865075179532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 6051207670890045292552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 9076680879959936892964) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873420) (lf 105563585773596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056347) (lf 828747553654112278) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 1071931485487562760) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 8560118009296671146032) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4899020805) (lf 3219847) (lf 1098987168514900038) (lf 4899020805)) (node (lf 90671650296583557193433100) (lf 9371810779537410097204) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023060679) (lf 138000521166896) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 8560027921910960783380) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 123156845821996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 1130480481410842632) (lf 105564995961004) (lf 105564995961004)) (node (lf 112713566560397) (lf 1130533262801600592) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 891795195497594902) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 86871619387416) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 1130500273023090702) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 8707601867903835865096) (lf 122609976533143) (lf 122609976533143)) (node (lf 9408965512754617893054) (lf 1071946878650351652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092319) (lf 9297942726354516951070) (lf 6510092319) (lf 6510092319)) (node (lf 12685058221) (lf 1130537656955863062) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 738667310608580620) (lf 8523620447) (lf 8523620447)) (node (lf 3424565) (lf 8560226095687728234544) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 872488965) (lf 3293511) (lf 7674737348549831868472) (lf 872488965)) (node (lf 3691372583) (lf 9297969755648862617644) (lf 3691372583) (lf 3691372583)) (node (lf 12953575583) (lf 1130517866685792292) (lf 12953575583) (lf 12953575583)) (node (lf 1594336947366314084) (lf 9002947933666353479692) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 1155085) (lf 100065759117336) (lf 1108015258624950360) (lf 1155085)) (node (lf 6936768500368374268044) (lf 117659958689846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852101) (lf 1130531062167699512) (lf 48933703852101) (lf 48933703852101)) (node (lf 8389501005) (lf 7305793440084505690132) (lf 8389501005) (lf 8389501005))) (node (node (lf 117108257235077) (lf 139650057355316) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 85221278679048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027423944) (lf 1108013062084804712) (lf 14027423944) (lf 14027423944)) (node (lf 13798732086116386258998) (lf 9002758795676143108132) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 48932092846089) (lf 7822338305145354944536) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416639157) (lf 1130494775867523092) (lf 12416639157) (lf 12416639157)) (node (lf 12691760790363645214744) (lf 9076590792574226530312) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3416479) (lf 7674674288259443916838) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 7674737355146901635140) (lf 13221601413)) (node (lf 3825524745) (lf 7822230230848925761582) (lf 3825524745) (lf 3825524745)) (node (lf 869299194305118384) (lf 1130504672680280102) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564517) (lf 8781388847497343172622) (lf 7852564517) (lf 7852564517))) (node (node (lf 918820095354028164) (lf 112160655638556) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318524510351) (lf 8265096213702441074752) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 1130531062973005892) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773485231) (lf 6493992586751244533782) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238650327059) (lf 138551351017536) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 738667312957390860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 6124949611188743929864) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577798329) (lf 8560118002699601379364) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269907) (lf 7527046286976412385308) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 1071941933398343700) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 891787498916200456) (lf 1728715) (lf 1728715)) (node (lf 3260687) (lf 1044926379995103270) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 8707908145663846449220) (lf 9597689991)) (node (lf 15772000427) (lf 7896161322331974303790) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 1130537658029604902) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1044913185855569934) (lf 7047274535) (lf 7047274535))) (node (node (lf 95668115988618) (lf 123155906297886) (lf 95668115988618) (lf 95668115988618)) (node (lf 8781505959233624260750) (lf 8265096220299510841420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 1130533262130511942) (lf 1679437) (lf 1679437)) (node (lf 7047094321) (lf 7674638250666331865110) (lf 7047094321) (lf 7047094321))) (node (node (lf 118209782161559) (lf 2064508) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 1062934733606715404) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775720983) (lf 675614716802023432) (lf 52232775720983) (lf 52232775720983)) (node (lf 14020088513050138345532) (lf 8707755005684329529380) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 86441664369572064459407374) (lf 112160655638556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 891797948437413910) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 9003056017858387312648) (lf 8389369885) (lf 8389369885)) (node (lf 3244321) (lf 7674728336952530599984) (lf 3244321) (lf 3244321)))) (node (node (node (lf 110511187370117) (lf 3441021) (lf 9076843028238220197958) (lf 110511187370117)) (node (lf 97318390292645) (lf 7822338320538517733428) (lf 97318390292645) (lf 97318390292645)) (node (lf 126458200129735) (lf 1130533260654116912) (lf 126458200129735) (lf 126458200129735)) (node (lf 9076870068535266164902) (lf 6494001592850987663380) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190542357) (lf 100067235512366) (lf 46731190542357) (lf 46731190542357)) (node (lf 12886352046) (lf 698140414741495816) (lf 12886352046) (lf 12886352046)) (node (lf 130306155323533) (lf 127553751547992) (lf 130306155323533) (lf 130306155323533)) (node (lf 13724904574675183108148) (lf 8560226081394077073430) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48929945346069) (lf 95667712540696) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 891797947900542990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 6789149491433807593480) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072801) (lf 8781695104366632828964) (lf 2072801) (lf 2072801))) (node (node (lf 6510092313) (lf 105563719991326) (lf 6510092313) (lf 6510092313)) (node (lf 16980091053) (lf 747687708499165220) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 8560036924712169029644) (lf 8523603999) (lf 8523603999)) (node (lf 3522875) (lf 9076734929752535203888) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 8707908134668730171440) (lf 155655)) (node (lf 1351717) (lf 116558836432926) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 828752501791981604) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 8781442889593360089100) (lf 14967038111) (lf 14967038111))) (node (node (lf 109961364447364) (lf 3383707) (lf 1098992666073038928) (lf 109961364447364)) (node (lf 130303739125901) (lf 8265096207105371308084) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 1107982275759226928) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 7674638249566820237332) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980840614172431630340) (lf 116559910174766) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 1130494775062216712) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 138004682096728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980549861) (lf 8707908120375079010326) (lf 16980549861) (lf 16980549861))) (node (node (lf 48929945346057) (lf 7822239225953552613400) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655861) (lf 1044920335231418382) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 8560036922513145774088) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 9076870031144286797860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 9076689898154307928120) (lf 2483134469)) (node (lf 126456052433063) (lf 9298023798844391161900) (lf 126456052433063) (lf 126456052433063)) (node (lf 12819226783) (lf 1062939682415673380) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 6051198666989325418510) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121270128132100) (lf 117657945423896) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709976289488437388) (lf 9298059838636526469184) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 1098979474550980664) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 8707754996888236507156) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283269) (lf 116560447045686) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573461) (lf 1130533257969762312) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1130537662727225452) (lf 5839167571) (lf 5839167571)) (node (lf 16577880247) (lf 7674638258362913259556) (lf 16577880247) (lf 16577880247))) (node (node (lf 828746454143238280) (lf 138548666662936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 882790749048438804) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 8707691939896383438856) (lf 778315) (lf 778315)) (node (lf 3260681) (lf 7305793449980110340134) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3490139) (lf 9002902928456405270596) (lf 1105927)) (node (lf 7046832165) (lf 9371765740242601426990) (lf 7046832165) (lf 7046832165)) (node (lf 11953940565911115726917) (lf 936839992360697894) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15638241445) (lf 7231916388498450808846) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 138548935098396) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 112163608428616) (lf 131404458762415) (lf 131404458762415)) (node (lf 936859236700815496) (lf 1098986071620747332) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139654017663150) (lf 738672808166719510) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 84023517546408279848181778) (lf 138551887888456) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 31339772796951) (lf 1130500272888872972) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206597) (lf 8559928836122088685576) (lf 134705007206597) (lf 134705007206597)) (node (lf 135256306679992) (lf 7305793448880598712356) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 6241361941) (lf 7084360458003596869660) (lf 6241361941) (lf 6241361941)) (node (lf 1564827) (lf 1130538756333289492) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 936823495189987336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326229) (lf 9003056034351061729318) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 8560226107782356140102) (lf 11208351879)) (node (lf 1417261) (lf 7896026217641687826484) (lf 1417261) (lf 1417261)) (node (lf 1026937276964839556) (lf 882802294390292528) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6912794663) (lf 6125057704176870785044) (lf 6912794663) (lf 6912794663))) (node (node (lf 82814444134824463330082835) (lf 100067101294636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 401455) (lf 123159530176596) (lf 401455) (lf 401455)) (node (lf 59928551661581) (lf 1107994370387132486) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 7305739397988488773654) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 1107970729880502284) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 6493992579054663139336) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089087) (lf 8560226089090658467876) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552459918) (lf 138548935098396) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107765) (lf 1044920335768289302) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 6051207673089068548108) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 891809489148756016) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 9076861030542101807152) (lf 1138821)) (node (lf 125906229502117) (lf 95669054717996) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 891802890870751259) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 7305793435686459179020) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5033287691) (lf 3506559) (lf 8781713142954398154832) (lf 5033287691)) (node (lf 103915728511117) (lf 7527136373262611120182) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 891813891691561016) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 9076590799171296296980) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 100067638165556) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308920467) (lf 1130504670667014152) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898083468) (lf 138005219033176) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547829) (lf 6789149506826970382372) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893717) (lf 7822284261949826400280) (lf 5972893717) (lf 5972893717)) (node (lf 3825655833) (lf 1130534357884059662) (lf 3825655833) (lf 3825655833)) (node (lf 48934106505241) (lf 6789194527430081380360) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227907) (lf 7674638259462424887334) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 1071957873766629432) (lf 4630814725)) (node (lf 3288653861) (lf 112161729380396) (lf 3288653861) (lf 3288653861)) (node (lf 4362543153) (lf 1098968479434702884) (lf 4362543153) (lf 4362543153)) (node (lf 7315726437) (lf 6493992582353198022670) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 86871887822876) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060943) (lf 9371864829330008408128) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745161) (lf 891820488761327684) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135037413930598572) (lf 1044916484390453268) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230218758660702340) (lf 139650191573046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 1130537656016338952) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 1130538762238869612) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 8781442902787499622436) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165338640520) (lf 9371909843336049639448) (lf 101165338640520) (lf 101165338640520)) (node (lf 499763) (lf 1130517865612050452) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 7674728314962298044424) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 891803991590617126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 8707800059272789360708) (lf 4764803079)) (node (lf 3825606665) (lf 9371810776238875213870) (lf 3825606665) (lf 3825606665)) (node (lf 11953940565911115702276) (lf 1044926383417786406) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547845) (lf 882783598196326414) (lf 16443547845) (lf 16443547845))) (node (node (lf 1215997190170861574) (lf 98966650126366) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131403384938639) (lf 139651399532616) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249731208) (lf 936857584546742342) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976881) (lf 9002749780780306956310) (lf 7449976881) (lf 7449976881))) (node (node (lf 100615582834835) (lf 117661435084876) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 891797947766325260) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 666607517547266056) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2089211) (lf 8707745998485074772004) (lf 2089211) (lf 2089211))) (node (node (lf 846763051944411276) (lf 9297969746852769595420) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056371) (lf 1130494776001740822) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 9076734907762302648328) (lf 8389402717) (lf 8389402717)) (node (lf 3326231) (lf 7305739412282139934768) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13356032135) (lf 3342711) (lf 1044943972181147718) (lf 13356032135)) (node (lf 33538393350157) (lf 7822284277342989189172) (lf 33538393350157) (lf 33538393350157)) (node (lf 1468229558448218118) (lf 936845489918836784) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15638257831) (lf 7305649324896429572116) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 1409068) (lf 12013723795) (lf 12013723795)) (node (lf 4362477613) (lf 138553498501216) (lf 4362477613) (lf 4362477613)) (node (lf 114912724082885) (lf 1044949473161969744) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880243) (lf 9076626829067826954262) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 7379400274593406222360) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418967) (lf 747682759824424974) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 7674584199774221926408) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544365527102) (lf 9076734923155465437220) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6509813789) (lf 6715398556030482104350) (lf 6509813789) (lf 6509813789)) (node (lf 12953559221) (lf 1071941933532561430) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 7231862344203410636812) (lf 16980353181) (lf 16980353181)) (node (lf 3391789) (lf 9002902917461288992816) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 882806687940509752) (lf 1204363)) (node (lf 125356406513796) (lf 7527082324569524437036) (lf 125356406513796) (lf 125356406513796)) (node (lf 8523341855) (lf 936838887815544859) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 8560181039900245147660) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 94568200896536) (lf 1071984262045827160) (lf 11476787339)) (node (lf 130304812884133) (lf 9371810780636921724982) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745223) (lf 101165472350264) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 828743701202665492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339658901) (lf 116560312827956) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864357) (lf 1130512367248523272) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 1130534363923857512) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 747687704002871332) (lf 2023543) (lf 2023543))) (node (node (lf 3825410057) (lf 109961363914776) (lf 3825410057) (lf 3825410057)) (node (lf 4362543129) (lf 738675560972320788) (lf 4362543129) (lf 4362543129)) (node (lf 12691792317210438565960) (lf 792708307113869320) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3318163) (lf 9076590809066900946982) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 9003056044246666379320) (lf 13221568645)) (node (lf 3825606695) (lf 117659287601196) (lf 3825606695) (lf 3825606695)) (node (lf 106115557171377) (lf 792724804284579878) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852630117) (lf 7674584203072756809742) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835717) (lf 100066027552796) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943850287122169870) (lf 138551351017536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035271) (lf 107762542116932) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413527748780) (lf 9003074038853966594068) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 17044108140563) (lf 116561118134336) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702322458773) (lf 698140415009931276) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 1130538762373087342) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896633) (lf 7305739405685070168100) (lf 16577896633) (lf 16577896633))) (node (node (lf 221203) (lf 6420241642551826022428) (lf 221203) (lf 221203)) (node (lf 94905178124558540946620442) (lf 1130531059751780372) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 8781532959386884407304) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 9076689888258703278118) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 1062957271447437380) (lf 2617434119)) (node (lf 3154485291) (lf 117659421818926) (lf 3154485291) (lf 3154485291)) (node (lf 125908377215173) (lf 1071947981182058534) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 8560181040999756775438) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206178758790) (lf 1294366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 123158993305676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 1044943975603830854) (lf 13758980235) (lf 13758980235)) (node (lf 7315726417) (lf 7305658333195195957270) (lf 7315726417) (lf 7315726417))) (node (node (lf 118208171548823) (lf 1736788) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 85221547114508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653250196) (lf 6124994647185017716744) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14020088513050675347548) (lf 7674737337554715590692) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8117414155484147122316) (lf 9298023790048298139676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 1130504671606538262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 1107960283043397640) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 8707691961886615994416) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899151881) (lf 3375485) (lf 1107994367903858758) (lf 4899151881)) (node (lf 90673421184014633310388236) (lf 7527172400960118521908) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 118210990497927) (lf 1044931880975925296) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 8707601874500905631764) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 138550008840236) (lf 1220629) (lf 1220629)) (node (lf 105564995961004) (lf 698136016694919176) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510062301381) (lf 1130534362313244752) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727329415253) (lf 8560181045397803286550) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677910037) (lf 7895918115857467949080) (lf 1677910037) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 828747553117241358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 9002749773083725561864) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089213) (lf 1098968476817227812) (lf 2089213) (lf 2089213))) (node (node (lf 4362313753) (lf 9371729702649489375262) (lf 4362313753) (lf 4362313753)) (node (lf 12685058205) (lf 1107970730551590934) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 8560027917512914272268) (lf 6510338079) (lf 6510338079)) (node (lf 3359031) (lf 8707800048277673082928) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1409359877) (lf 3342663) (lf 891813887195267128) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 9371756731943835041836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114341567) (lf 90170356072484) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 1044912086343942156) (lf 1892581) (lf 1892581))) (node (node (lf 24740957888523) (lf 105563317338136) (lf 8781713156148537688168) (lf 24740957888523)) (node (lf 8707709976289488486564) (lf 139650191573046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 1062950677531951160) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389500973) (lf 7674728321559367811092) (lf 8389500973) (lf 8389500973))) (node (node (lf 117110136316053) (lf 105565330604086) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 137997836812296) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034097868) (lf 1130538761970434152) (lf 15034097868) (lf 15034097868)) (node (lf 13798700558169410289718) (lf 9076545771971115532324) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84122774184073) (lf 8265060162915189489688) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 792718756500865044) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210438467608) (lf 7231952413996934955016) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3449251) (lf 828753596807315494) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3293529) (lf 891820484265033796) (lf 11074183301)) (node (lf 7046897703) (lf 7084369475098456277038) (lf 7046897703) (lf 7046897703)) (node (lf 1613893) (lf 882796796832153638) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 9002749776382260445198) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891447050372) (lf 1277980) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155303) (lf 9298113881832055013440) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455598217) (lf 1062957274601717828) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773452463) (lf 6789140491931134230550) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830836371475) (lf 139650862661696) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002839869819446395028) (lf 1130493675819008012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 8559919828922833928200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007273) (lf 8707691955289546227748) (lf 2007273) (lf 2007273))) (node (node (lf 1269899) (lf 94568469331996) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 1130534358286712852) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 8560181037701221892104) (lf 2056403) (lf 2056403)) (node (lf 3326223) (lf 1062940778773020710) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 8781695121958818873412) (lf 10134560903)) (node (lf 11745452171) (lf 9371900848231422787630) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276964864197) (lf 1107976778201088038) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986864231) (lf 8707908115977032499214) (lf 7986864231) (lf 7986864231))) (node (node (lf 95668115988614) (lf 138549069316126) (lf 95668115988614) (lf 95668115988614)) (node (lf 1450033) (lf 9298113888429124780108) (lf 1450033) (lf 1450033)) (node (lf 44535388921925) (lf 1071965573368102982) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657385143260282928) (lf 792716003695263766) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 100615985488019) (lf 2080894) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 1130533258238197772) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 8559964864919107715080) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852565098911132447113276) (lf 8781541981979301953572) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606218043535) (lf 7822338307344378200092) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575901) (lf 1130512368188047382) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 9076842994153359736840) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 882802289893998640) (lf 3277089) (lf 3277089)))) (node (node (node (lf 83572078723204) (lf 3473789) (lf 9003074066341757288518) (lf 83572078723204)) (node (lf 97318390292621) (lf 9298077846437966217268) (lf 97318390292621) (lf 97318390292621)) (node (lf 117661167575174) (lf 1071953478740197424) (lf 117661167575174) (lf 117661167575174)) (node (lf 1908841) (lf 7305658332095684329492) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 105564793733166) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886352044) (lf 1130485978969063432) (lf 12886352044) (lf 12886352044)) (node (lf 130306960629957) (lf 138004279394392) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980549875) (lf 9076734915458884042774) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677910025) (lf 7084360455804573614104) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651826838) (lf 1130512367651176462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 7231871349203642138632) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072769) (lf 9003056033251550101540) (lf 2072769) (lf 2072769))) (node (node (lf 1297071879068287000) (lf 109961766567966) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 16980091037) (lf 747687706351681572) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 6789194529629104635916) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 1044931877553242160) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8aa914c7730d8d489e13083d6a3373d2425984808e43466c405471d8e42186c38e522580464822911c1db1c6d4886337915ea43f19bc115521d8112006290dc6630abe11c290cc2c322b9485621d9214a42f10ac30481e4a42b0bf4154821f06a6484e39d8f6e84ff0a3c13f83d6a423443c40b520f90921faa906c5b70a09482e1498503017d482631d85370899160625a91908aff15fc2da8580a40f01bc89852058a5215f2373c6e70c9e18aa901c539089947fe8fe91ff02914806238814523ff47b440d499b830e15844cd51fd8cc6159423851fb8cee0dfe031848286fb0df41e1837ea3f300c48e151f780a2076c0a251f580a2022c00551f390d21eea8f8c011001a05a28f7c00d02d547b642c87cc868701a4240433f86860eec19f51eb8bbe47a62ff8614a3cf01bc88651e582ae181c2be51e3823217ac2a84a738a36476a509d1e314e60fac50951e387c20f6c1ee8a1c82e300c403f8013017d05b60b8801502d9478601d8210a3bf0e541c38391130547760748128a3b7177c30a46b7802e02bc86646b38d6e188435951d98a36178428751d790fe1fc642f87f0a3ab194c10c51d38a8a171a8e8c0910175079e1df83b90c06079a8e7c423084e08b28e6c42106ed46f6074816aa18f0adc3a590c68fdf46f43f751cb8d1a1dfc35751c981d204ba8e3c09101b5471604880d6a387024405f51c18b720f5a8dfcff71ff21b2c7fa51bd90f6222286fc1bb21be171a8dcc113237146ee2ef85e108cd1ff644883b7100e1ff21acc3590ff3222c43887f8a37317ac85441d5837207528dbc6030c2946d604880bca36706fc0dc80bca363205c430c87510c146be04880d8a35b1dcc36051ab84b600628d4c895112607bc45451a7855623fa8d2c41b0879468e333846e90c7216443151a1860a0f5a8cfc6750c5546761558904a33721d43d25199a30e209a8cbc015002e03628cacca9062a2f0a8c9c87d105f21c44175191806e11928c7c62b0ea21bb42e3518d90e61e1a882d1050415462e2038430a313173c3ab518790e620528c2c5b30b8a141a8c1c1c312e1460644a81ed113d1d5e3a48756a2ff2ed40c581771642017c5f347598e920f9c3ac46e98ea21ba28bec633093e112a4d6c18f0a7226b2374c6e90b8d214e074812a818b079421584270d8d0306060800f01891696211885289db0fac351875c83cb06ec0f244e989d2169427650bb8b96164430741338bb21a7485d412d825a0044099517b806a45e63288087865e085a042c087001a02128bbc05f01091e3602084608f17002c3c6878aa2eb1a4c26d5173812a13c405f516d80da45b28b8d0b3109543d617990f4a2df000489e516d8aee44828b5c4290ee945a6322845ea2cf191c3435165a2761e9a8b1c2c122c319ec114515f86ca08aa2a3c5430a8e171a8aec66f0451456e2f3850aa2b31c443a351578cda120a41ec041025d1e4e3c9883d0b3920d60dc8834a2ab03a40b747758e9e1dd28a9c0430031454629485c6a29f14cc2ce514d8966450a87ec64b09fe119a432c007000243f23e1c8750f851e5e3cb8864971b2e3c5c685c6a297194c0218462a1fb041c87e859c8fc320e443a87e0a29315642ce51478c16167a8a2c4b7228719b424047e58a7226623cdc79b0fc91f1e42081030f361f1a8a0c1bf013544fe15f82bb07ad44f62ce90ff089944ee42c883ca273026406c48358b8e0f040eb47d7906a1f5a89bc6730cf60b52192c3250ca21bac38a5135845619bc33d84caa2671a3436051318cf61202897c679045544b60748168a257146c30a50ab8bca42aa894c3fb03a5449e091811300314496087811d0031074e2f581d2a247179c2a751218cee121288fc67b090944760dc9108a23719ec11651198bc2146c2835117901a1ebe43487aea20f06e48835115901e444e42c87c4a223178428350fda1fa1f0a887c8751015443633d822a9063221c418510b90f61fba41ac88710ed20ce42888348f3f1e7c41950f9837243e2884c5ed220f0fcc0ea5105902221243f1510387e243aa880c59d21ff202c87ec875107142b62f690aca15f18748578808a1f317bc87c50fb837606fc06c50f987fe075242dc68d0d5d1b7e42d86dea1ab1fd4438887c910b19c4360487984b20b5242ec6270c521b023cec61f0c421b02370c8790d3e1e7442e86e090b72214443885a824f049c22e855687d30fa486a50f7a16621da87ac3f1087943ce1d290b0a1e30e04877c3cb05b943b605a81d4a1d7096415150e989ae171a865c7492195439e02e8081001e0362872c06501b11f4e43d87d2a1c7200c21850e181aa079a86fc0f103c943762938568a1b702dc10682a4a1b301b424050d78d3e09e286ac5dd0d3e1d72869c30521a309641fa83d6900742e440150cf87ee045c85450cd83aa07441fb812ea19717743ad50c9823e06c2429c1bb02aa0792364c64f08c91b1e36386250d91037606e801301bd201644884310f431e8440247898f12214c30e50c7a1861dba862c159035d430e44687f390be1fca860c0e9003142fe0dd81e6a17b14a42a850bb8dbe1d7442e90b990f621e285bc05d01b142d644387d68fb3223c42887d8a167221c44250b187de10f2857c87310a520064428887100142b60dc80b921570fec0ea41d3837204640e950a98372074a853c4d50a09) (ReplayFast.packedGroup 6 0x95479c8365044a0b0471b82a902da0764067499b82f635bc7ab849b0cb6090478a8ec51336019c71b8f65030e1584238881510e6076c3d1928f240128061b38679044d266e762817b1ade3d5c24d82411e2a095479c92a11e4e19fc4378f6f0aca3d94266899b0746089415f82c114014af6115822906ba44fa35bc5ed0d6d4aee40a88730f4601e2416c87b10594ae63199202a56f1ba42e392b581e214c2959c29305fd4ac616091c6a55f01bc88f51d381da171a2a4c54923a54ab62b08acaa54b14f422642818d220a0291bc2c3246d4a860bd82531add4a5e2b08470a517479c78a522f86ce479a907c04d00963c5476291ad86ca479a7b3c069090921be33c922e8f9f1a348d6468f8d1e171a0bdd20f02f6121c7b3866d254a4a2c7b387431eda1cf47b786e5252e19947b2920f02f6121c02b856306a61c7c43787ff0f9e4aac73892a11ade018c93c52a19ece3d94907866d02f6121c25292a0a55703940be8148a4f3069493c456d8ae615b2954c66d254f121c24052a5a1b23b12951c06d0aee120a94bcf67241e19b40bd8487252e3c5294fc5e70aa14a76336929aa517483c7b3866d02f6121c945929b80c61202945d29b25163c5294dcf67241e19b40bd8487252f01bc240520f9ece3d5c94d8047253a35bc02f80611d8a3c54333920f1e721cf43a18f651ede3db42b08353253d483e7ab929b253a35bc0308f150cce017471b805f1d8a011c7b38349252e19a43358f6b1ede0ac42b2920ea52f4a5c7ab52a1a52a3d2294fc6e50e3e21ac42c881b08e54a767ab817b09323d9294dcf5702f6121c7b28499091635bc7a49299806e0202907c21f241e11ca94bc17b1eca122c7a48f67090e4a563228686a52718ec29e86fca52307640b5528d814a0ac43d59235819a1ede43987b6a46700240a1417b9ece05ec023923500de01b40318f151d8a35bc946873d0e863d947b78f6d030e0d4c33285630dca1c7c435886f10b21ffc3d387cf24654a3e0028078a51b01bc78a8063251735bc11e8f38a4d7060c935410781ca05f429c802d020d48d67b3817b0e8a48d2944c1930a76167293ec3f5068148e6932919aa46b3d5c0238f39246a017c030805d1d8a3c5471b83490cce3d940c4856108e2206c42c87cd03b6052a91acf391ade48e479c806b1d8a3d5c7b28d6f246a49f2943c64124614a161a28142a50718a436251ff8aca0d348ff5235869a48d2940d11524d90af60ca861882f70af46b78f6702f649fe33684bb0901491e397837c8aaf067c041417b857a35bc7b3874502f5154e2a985ad0aad186629c802d0b3a20e441f88751092202c436844d0c321c7a0bdcf57248e05ea93dc7970df9491e79c8f6524f63c54923927d8e723dba923c66700b6157c1a59247243549ee7b2866f04560d141ba8f6f0cc6157c2359247903a2124436871f0dca491a479d27b1ce2236e019807e82f73d5c762817b1eca158479c818909823d2402c88db1e2a199c238881510e620dc2ce8537248d236e0bd8f571d8a3d942b08f390d063064115822924e610844798f27249638dc0f081db11b523ce21782ed127243d4479527b81ca14e40a4859d128b1f3c3ff884082f73b1479c894502ea05ec73892798066020a4a2cec51eae251478a8f390692199c02c8f650ac211c440d88590f9a05240728e7124ef00cc04049458cde08ac7628f571eca15849398944a4eb1ce41bd4a019d8a306471b81e103b62802939c72f0afd49c6019926f831e39c2934d269103149b601480e50a72070c081526b80aa15840ed847124022064004926990d21eec064526788de49960669263a3e62062930c5eb03a1497e31086c4a4bb0f2c169525b877a0b4a92cc41906ee0eec21e5257805a14e4072844d0292202492ac8730f9148e611e8f14865700f491c432186560c841eb5253901614e443a88390b4142be34590aea4a30aa40ec91c4a47b03940a4471d902248f438e524b85824572907d20f103948e628184628a03140427a85c68adb15b42e352379ed6466e330846e857b3d9c8cd82bd24723da215ec6371eda1d0c7b28f39047a3c54337924b246e3d5a140c2bd0502025c132524f82ba06ba926c68d24931b04391862a86e7013c90d436d86da0dcc1eb519ba3363d9a922c4b30d0d466e8cd9239a48a48e291ac1870cc648d2922c641047a093c78a8f270cde08a416086871c6e01247b2819d246e3d5c25992491e9149062ac848490ab21d442a861ca47b2124436519ba33648f291dc0230a6e482437d87978f2e20428cdd23b248a3dbc3368f69045608a41a284211eca492c79c915f06ba3b142b192412335492e3368229049e067479382c11c6e0124924914d1e91492601180790f4a21d44059209248f1cfc7b652458cda1cf479c823d1e2a490e115872f090949060c3804b183a306401180790f4a1e8c43a887310161f24904844b089a05247b684e70a6614e40718df31ce200e419880190262024c0e583d6a47f1c8403c523b9eae48ec337923d9e2a08f491c523b9eca48dc91cc7451e7148de027823d049e067478a8f270452486415482c11ed638dc330846f102a206443988690f461eec03c8003019948d6027856108e2205440d887310b21e8c3e6923380f200140a452318d1a1ac2917c367045548b634686c4a2ab06848aa522b868a)) (q (ReplayFast.packedGroup 6 0x3d940688f150cf605ec25a8f49090e023402f8e710a724b24405887510724902068c1c5132e00cc04680d1259d0716046916d1ede05ec32e81c5132e12d47a48f65090e017c60c8c1d1ce24b2430c8811047e08ec2ac88491e723c9c24287eb0ce63dac3658f6906a2087c0298e37069e0a041b1835f05220f5a1a8c2a9090e05ec4cb84b51e923d94738823b1e4e08fc79c834f07420bf20e2c345251603440e28e71132e4b4404641c5868a023424389971eca12d47a4817b01a207121a7c0d102f6265c04681c580be14e4964880b10ea20e403f859d00224b32068c17b011a265c0d187ba811b3b1406880591eae265c04680511c6e19ec1538f27038a4afc79c42a780c20b0411440d1838a265c04680610136034433d92a685430a841de82a6838f03dc0d541c59eca3b140c1817b1d8a0714046899700c201647ab867b102a3dbc2b18481090e12d47a4863322de14dc7b641c59d8a060c7628997011a20547b785630136479c1a28061038a1f3424384b511e63d220e2c08d132e026c8f3834500c219ec40a8f6f1d8a158c0bd81a51ce246347a484b5090102367628f6503063b1478a808d2455023e90490ff0b4102364cb808f1ce200cc04680570136018c03f408f80ae026c4cb8f65011a018c4cb928100fd02360bd80570136265c8fa84b51e92121c7b280630cba306c60b81a51ce2039429c92c9005a2044404880f109221cc42c87eb0f0e1f243e2800b24da040c0448df3038e07140468e37011e0d3c1a991211edd0d3e02b821f24a2050a047c559028a076406c408d80ae076c8fb808f011a050c2ae855b069e0d442d483b70ff6211a8facf65132e47d40d28e712502015c04d92d380c60202940c997006e00c49698f49250237ca969c99702f6006c01b8f492573128c95c51f5932e015c04d806323ea0d4c7b78677090147d602b8f650f9b026c3e6899700c605ec93c80831ce200dc7a4918d8c66128c92b47cd8f9a265a068c17b1e72034496247cd8ab2158c8fd8f6e81a3265c04d80630cf612048c692d3013619ec4cb806304520b0471b82bf0552479c1a28f651d8a3ce40c4807d23ea3dbc1bd85630616006404481db02961f3442c87bd01a147d604d867b132e018c921429182f61b2c7b4829108720bfa8c6c9970136018c8c68f49006e12d4041518da5a6026c33d899700c608a41608e3700fe3d94762899702f6006c01980311ce237cc07292b923ea4634404429b85360f5a969c17b1e7209447935241a4821672964c02d25714b1e031926f8ce61202911c063226147fe34686ac8137026c7b2926f23fe3b144cb803300be026c90ac17500fd47fe7b2818301350cae325832aa2130bf486882fea1a7108486947fb90a21fea40ec1db01952056030886e8fdb1ffc3f6409b813605ec4cb881d034a3ce49628997013620740d28f39102a4afc7934815932e01840bd8f570cb63d9424b809b103a067c762856108e2206c42c87cd102a19e41158229068a0b04911814a902b265c0308f6502f63d5c24b809b103a067c76285610cb611c440a8873106e1674299859f103621643e681a51e7200cc33f8c191ede15fc1a6814b03b2076c0f78e37058208a417e91c50102230c30f910908ce131240ed2c902f63d5c7b284970cb647fc9698ec50ac211c440e88490fd64b1c90a8f26a5a7265c04d92d180664b3e02f807ea3ff47fc96452cd8ab205ba964d2c91e294b2e0ed808b01954b264cb806111b6026a961c4d70a15484e0e180a481373d5c7b2809b1ce24b0c90952c7847605ea961c17b092e157c90d881510e620dc2ce853b1edb1d047b6516b8c0a45aa04dc09b24573c548ffc17b0f7708fc79c409b9eae05ec79c8f65092e39c432d899700c2026c76280e50ac247fc2388f6f103619e4915409b932e01847ab92c302f63ce47b284971ce2196c60e8c1904a244bc7938f6f0abe486c40e881510322124439886910da20dc3dd859d0a6614ec29c8f6d1e92193c01b8467258e0d141b8836b029e1c7c00c86e301360bf417c8439057746ac1eb409b89ae088c16182bb058218ac04d85030d2d4b1e4cb803702f609447938061044a0aa41608e3712b2054400c808901994b0e0bd8f651e724b0c962c23f1e294b0e0bd84971ce2196c4cb806125863dbc33c92c51d8a1584238881b245721643e6922b25554b1673892c31ede265c030912ea58705ec24b855f2436205443988370b3a14e47a48997006e4b06030807ea57f09440bd52a180fe483e00780daa25f0dd48974d6fa39e07824cdc78b102d265e0bd8d6f04aa3ce44cb804f241e3d5a4cbc17b1ade090478a82551e724a847938c19132e46b4037867b23ce3b141148361058238dc7b281871336078491bc1db12e925164a28148933735bc0bd82551e72090478a89970746479a4cbcd6f1eca066491b8e7102f63d5c32d8d6f0936266c2ac8471103221a43dd881510e61e8c1208f1504aa3ce44cb806b00ce15fc71b80791402000c947c2a90199265e0bd867f099a35bc7ab849b04823c5412a8f3910de15fc0d08996a46f35bc00f818b1eae05ec32d8d6f0936266c2ac92bb08e1266e0bd8d6f1eae126c1208f1504aa3ce49508f2713360d940359155044a39c491b801f102a206443988690f461eec947817500f14a3e9508f2702f635bc1208f1500d6) (q (ReplayFast.packedGroup 6 0x2612970c65d0cce3d6a3dfc7bf10554b7e7ac926d03064b764d2928d12e90bde17b8084a5b70784211842704494b661f990a8a5af10740f052d5805a4822968c5651ef14b36763855f1da14b1623892ad903644ec2cf42f785ee250a928c42303c1307618380f485ef023417b8c1ca1af235c0f081e3251a0ee420e85ab12b642a495342f7811a0bdc928806322ae435a925ca5702822902865c061010121ce18580f485ef490417b803121960234439924b03b6191423288d703c24a341dc841d12b6074c953c935242307ec45f51fb8062020271bce371e7a3c3c11d8f20a23717b40e84f398c2e112a17bcf392196023460e82f71bc638cc7158e3923f638d402c8561223638ec0468c1d254d446e014865b219a484423849ff8bce153c2de850685ef0bdc7ab808d1e72307486589ff1eb23b1c565856521571ce47bc49ff811a0bdc7ab8f39183a432c85592ad24da076c566928d13fd42ae0468de71d8218342718acd158e178428388878b6e18521a8c0611be50bde920808d1e7230740ba90cb258a014488d803305ee4ab41a842f780a23d1c7ad8df124da42ac01490cd0116076c404880d0f6e1ebc3e080c9014e080c1548267085a0bdc443511b811a432c79c8c1d24824b1402892cd1e963dc46fa8e730052433404580e522354b369568f471eb637c47378029219a445442b52cb80a23d1c6f88e6f0052022c072887510ad4b262b085631ec54b166f38ec71d923b0495fc60d09c6438601490cd0a321f7440643519e963dc46fa928100520d448664c1d983a018c8ab90e11e96127c7b852a79c72432c7158f57255a38d2951c60d0b3d47ee715806323f6120c7208e2d06a6158c54c83a306f948ce91980caa52b118c230864f0aa14a3630181e2a51737c40e18e6ea50337d49658ec69e733ce44a15271847e3c4a936c60d1eb1306e60d8f3aa4c3152c364524180c611fa79cc08d24823ce47ab92519c6a124471c4f5780c6455a79cd29900c2018c01b92410c8a118c26e92511092023479c81a51ead494694c80632196023492581db11ae0784213841d05f93d5e9288f57225d495e30481e8a3eb39bc8fa8f60a4a33cdc2488f3aa4973b1c2488ec2a4830234920806310e54906046847f10e548ee26b9140a457304460a85c6a44347b400550f1884243c2900c1db1d9147d618c8914a347076c75d519b83b63afa8c6c34906963b428bed10f089145de225915f8c2e11ba865c94300be432c8ab8f69006e3074046512f9e263cdc11b8f24a2371e1c40450f59eb63c4c11d8f24a19702347b480371286017c86550ed9bd2138c78850cb88fe432c7ad849f1e8d4386254849d1e9913d604a84f522e9435e71c84a91c753df636e86d51ef94336271917ca197124c2448f4ca157137427184e51e8e3d747b7c64b08c53db633486870ef21e72738ce711e513dae1288f289ed3017c0404f658cde4a527abc4911e5208dc78b4f498cde1a1a79ccf491e2638d47378df11ebe014c79c4f4981a2124471c8f171ce637d47ba8f398116070c012928c9e4f03a48de816f08463c5630190be9d8b17940e8487390e63d642498f709ce3157c7994e379c6e3cac11b8f189c6f08fc1288f0c9be70b0c6b7c6750451307660e8f5909123d2a60ec49d09223d1a60dcf17183308fc7b84c179cce070c6f448879e4a1b747ad487b868a05b243ad113001521ce25484911eb5120e33d848290e305f492b40df80ca037a435c059240121a6252923a82671d24099485f8372433242cc1bb1add215e0c7926c90a30fac86b484f806201fa424c6690d0d13b63a484ec824f179c09348458bda43b23afc7490ebd07260d981c883bb06d40ee4843884e43823b5c74b0ed51dc63a587708edb1d2c3b647698e961da21f4c74907d11d6e3a4875a8ebb1d243ae476f8e961dba403c4a325911f5640387d4904b214442747ff90a220923ccc7ff0f311efe3ff87be8f6b1ffc3da47a98ffe1ea23cac8490f2920fe424883e8f6721243d9482390be208a3fac8710fe9039e43d80e6904321ec4104791910e1e423fbc8870fed20a642c886a8fbf21643ef47dd90d220a23e0c8690fb91eb643a87ac8f0f21cc3c3461d90ae18722d4c8450b511e4642185a881cf1f04073400b8f22002a3c7c78f00151e1e3c3800a8f2b1e5400547998f32002a4ccc6290d5d265e0dc926092df19cc23e48f380aa466a423c5e5236d0dce24c83729023016c8d1480b883643d23fdc06b22bd1fae33791668f9b06e485540f5837a03d2379c7510de5073e0dc81ce83a306e40e841d78372075a34bc7530d2d078e0dd81e283d306ec0f441e1837607823b2c74d0ec91f261f690ca8f8b01ac89747bb8cee4a8a30cc06b2441156e033924a82f701bc88d40d180aa016c716409b89f6118a046c0d1132e023402f809b02f619fc8bb807f006e13121dbc5290af1026e0688f570136016c78a80551c6e265c046805f02f6068c79c82511e4e0b0406fc0df02aa08921afc14d003103460688175132e023402f8f6524e201fa1a8c7b7101103460688997011a017c89880d11eca0d7c1a88f3886bf4b140bd4351932e02340d1805f183205ec0419279006e00c47388f491be614e425181c3133249844b7434f8e121e12148c1a322ed03464cb80d1011a0a0602f8033038b067c03f40d1932e) (ReplayFast.packedGroup 6 0x14dc29c855f1cf21cd473d42038982121c7a5860d04061d8c760881d83061584453476380be4bb2101c1750b42167c2b0855f1d823d540cf8e6d0a761cd47a94201a37a3c9c074816f084642fc2d585b70a0e2b5a071c2f7001212ec2608f47090e02340718f5924da080440e884e840302746098c0f00a605d410180f7034a067c79b8ec30692076c10087b724aa48ca101ce6f005a14e42d08839221e482422684491ec218e426e8f5d05260bfc06086b307e61d8c85440e385ee002425d84c11e8e121c0468df109c6022c7ac926d0406038c019807f103b017c761818303b64b72071cdf109c600a402980e2840737c40148e6f251614e405291170891038e6f8808b0f6a14649458827033e1edc40e8ec28013080c71c820300120bdc04680e309891f6e21d82fe81c7121c01b8f171ee23d6402988111032207c8f986d71ee6306c0718ec72502076c90580890195038e02f81a3109e37d404580cb03b205ac8de80e30fb639ca101c00905ee13141018e2d1c7638d497080d105ee121c046860d167238ac0c1856125892cf689d881a967300dc02f807f034608fc718482ba436176e2af92ac89bf2174398420385ee00242628487011a080c78c8f1300aa196c237881910361f7489d86d71e36192c01b860d0a32137423385330b42165c0cd8183031e157c7878ebb1cce3c7c02f836922a9080e17b8009098a121c04680530406176c7ad88111032206c40f91f30fba44ec30684df167220ac7644b3980be213c6fb808b019607640b591bd01c639d43edc0250f31176e04682f7090e15742ed80370f221efc408881910361f7489d85190dae13743ed882b830615842cf47db9d96192c233853325de165a3dfc08d1d86076c96f47918c1a02322edc053006e017c42785db1022206440d91f30fba44ec30685190dae13743c880e9237a076490e80ca8f231e442d08597031e157c39d8e7a8f2314cc233864b0c9e39dc29d8f828bb7176c07491bd22aa108c85f8019073a16ac2db914123ba0ef40ea45db9be2022c9368053251639bc0c780250f6a4a4426e84e5106e3d742d0864b0a66119a2aec2f7034606940ba8487011a435c7618e631022183440d913b0b3e1684966853b25f9080e00482f7098a121c04682031e7a3d6c408881910361f7489d855d006e18340cd85190b3e168426e85610a663b24233805f0c96213c7bd84e51bed1576408881b227620643ee84df82ea00dc30685190b3e168426e85610a663b24233819f0c9e39d429d8f7e84070bdc00484c509be023417b84870c1a014c01b8203047e3cdc4088819103647cc3ee913b0a321b4436b84dd1e823cfc325868d0d62119c14985331bda1684045818301963afc0ec805f2379080e17b848725e6080a26fc00905ee05d4243808d0c1a080c11f819f1e6e3afc40885612559080e046860d047e3cdc7358811103644ec2d0859f0a76157c7a187331e89002617b8487011a018c25a82031e323c5c004884f0c1a137a004c2f7096a3c4478b808d00c638b45fd8bff090e05d49858e67033e468c75d860d00a2137c04e82010f6e4954065800923ee158c8908f1e8a6b1e0c46944df9e2237a487690e08407018c04682031c761b449818e3c84070bdc25a8063011a014c92882031ee23d2c26f884f1bea433498488090f6e4a0226fc1a3034a435c763420380a60bdc25a8063090e02344158f51109e4c146f280f7040637dc900808b09c6183406587bf0a31080e02992bf1bce2cf459c818303b608043db92550196033c004821d0285080630681830fb6209c41b8203040214642d0859f07be176c0e484df0a6a15743c84de580c6213c0298de51d9239d49838df69bcb4c2c95f8de4a60b018c42793050066455407491bd06c642fc2da85ab0b6e00648a083bd03aa4774429930d86621532982c063109e014c982884f26194c169828df6a61b4c246f2930b8c1a063c929530981164334014929110114bb603f801102d605bc21190bf12b2228c301858d12b53d4617b81a3034a3d4486b8ec89ea305d4243808d0c1a435c9298e6290570bdc25a808d1e9a018c24286730da23d423dac519014a1ed441547c78f8e1682974c2f7096a068c0d28ec121af076c86b525180a60bdc25a8063090e023460d930925da4c2c79e884f1bee4c14764818906924ba4928530589c600a40459305252214cc29c87ab1cea029401981c110a54c1604584e325224c12985c07f00664bcc98552ed85ee12d49848c1b011a121c031930d26223cf4764834922423b241be92ed12514c1e016808b09c64c1a988c08d05ee121c03184b518364c24986823f22423afc7a2837d261f0d4c2b189288f231e443e8530d82ea067c9858e750c1a00b429c85a11072443c904844d08923dfc31c84dd09c63dec6fb82930ec21aca985c23f1cd61834929d253100d4c267a6823f1e694c1e07285390f0e4c164048448a60719cc24252918f6e1e1c06580e325214c062ef854e827f04fc3c552ff9012461c40852fd8e663b3a97dc42b0c1242fa97cc5e10a094bde3de913b0b414bd626e84e1017e0a4c7b952f3a5e639cc0cd8e6aa5e706340c78f3aa19b00a486652f18c761132977c73b25994bb67b885631f014bae79485631e654ba6900919b047e468a973c3b907014b9601b92e38c8a118a928c97524a2)))) (q (q (ReplayFast.packedGroup 6 0x8a479a82a9033620ac7aa87c5181e3b0406785610bb71ef489d8bfe8537023430680551e7a066c14d882b1f021f14764920110b214d62b08a088537195433c846f0bb63e02102c00900aa0234234800305ee121c33f865b098a11bc40d913b040a000c40a82f700c2121c04686dd0da20a6c33a8df3045639c41b28bff1d790a6e1008f86840b00dc36e865b0da20812143c6250d59081602a846f103644ec40c91f300c2081411482a9019e03340ec8089011600641438c1b1be649ac75e428780c2081411587c5029e46f497982871ce24a8a143c0611be6213c6fc42058cea19e47a08f87033618342af859e80130bdc0048ae10f7d024e34a809304c900260018ae111b63d6c0048287040a3cda143c66f00c2186440a87ec840b0024001806115c2236c7ad866f03360814761885903b625dc39c92c8840b2b8417b88db033600240018f5b00c213043c8400980062b84004808d05ee183446d8f5b0cde01841158229084213047a38205085e1d1479b420580c2121c04682051d8621640ed8534840b05d460a8c11033e0dac7378539005a1684609883b09ba138c27087c11be23d7410281c101820a1c14d45358a6a2372570c08d0dba00223f6cec310b2076c0c192c912ed1f1e9648ec28abb014459c400985ee157400487bf9eb212ec7b840098cfe0bdc2ae8009087e236c262455d800601842ae82f70006018457087c70fda3d6c26087bf0c321e440cd8f3695c3000c030808d0f8e183446d8c11182a3d6c4ac866f22ba256c11583a30e721e0c39f8f3725920bfc76190d3033e47d23e3c00300c237cc3e348db80061fb6030911e8f8f000c030808d0da2447c7af455da23e3c92001c08d0aba38b40018e2f0dba38ec3a282371c611d8e388854c8abb1d8c046855d00061f1c78686dd1e323c5c3a287391e1e3c7c0cd855f13451f1e04680030ec6157417b848711b6130457080550cce204440c91f3103e1fb415587c7046e033c3a2919a9837076c7664c0f83b63b02570c811103e1fb440c91f31e523c8c3068c0f09c23cb4570881d1d792b8633380550f8e0aa41588f2f134319a491648db85ee121c3b18811103e1fb440c91f30cce01542ae88db0556033c3e3823b2401236e00188db1e511f1e3e380ce91b7000c79582f7090e1d8c0468811103644ec234860d047e13146078f21006e137436b8f2d0c96119c29985970e7639c243dc639011600a413880a7222e112a3b1c00305ee02343b18f0d1e2612ec36e8f188f23023493688a71e8e3d64046926d1cde14e44d289a10bbe476c2da854e8ec70bdc001876309761d148974763800637942ae800305ee121c87a8063096a1d8c04688db0c1a014c3c882ab04763b249008f4d1cea060c067853925ed1d8e2ae87628f8f076443d821e8f233c8c795930b1cd11576046800305ee1f1c2ae87911c6e068c0d290d71d751e462608f171e2218343c8455d8f8e015400182f7090e204440c881b23e647b489d8c1b034606942ae84c115c23ca476382ab1673076c0674ae1811a05d42438ae121ae2ce22aec4690aba379260dc00318363ca411b8f3a9837023417b848700061f1c60d84c11bce204440c91f300aa05d46f482ab046e033c8cd860d033e038c7354de985ee05d4243808d0c1a256407185611cd2067c75e4de79e4608dc79a4c1b800638da3e3c00305ee02343e38175090e3c4c78b84bb096a183478c8f1124a6399c0d28e368f8f0bdc03e81750006121c04680531836068c0d28de7097613049368f591d8639bc7a392cb01ca14e401687c7182616840e084dd107202f4044878a9bcf000c6f290f51ea24ba26f2cf291bc708ec7b84c1b9c6e12ec8974c178ac23aea570cec11cda158407291f68403157c4ac40099eb212d47a5400385ee002425d80031c5a38d4068866704010d8e29c817d0b39080617b84bb1c6a38e4243808d040238ac2b08bff167a11c2100c08d05ee38e430684c11c6612ec71a848700be08044278de30052138c60b819b031e38c4713915506c646f47938369217e39042d585b70abe141c5704c1780be2db460985330a72389c0198f2701d204ac4cf86b70031304e2d090ff0891303e40891990a3108060ba819f1c4e00b429c85a1107220dc88791872412486c71f87351c81000e17b80090976000c7898055011a3c5c24382011d7615842368827967a2ffa100c2f70006002425d8f131e2e1304788808d0c1a1e44243805f109e37a4876808b0052080460b87b48f230154243817501c6399c0cf8ad71d75038e01685390b4220e441b910f230e457c22640038012000c07142038a721122001c2f7090e0234408881b227620648f988170f5a443c0298203104e1e44607800d00be000a607c84f00fe37d40198bfb1ce52ffe30681830b3d229e79389a48f23023417b8487102220643ee881b2276080c41387910a321374270876305ee229c0b88293103a3b2a413c487102220648f988170f5a443c029807d104e303c001cec72502076c065800317fd303e0cf8e73005a2fec6fa8bff97fe138497a8f7301120a4c06682a905f12ffe225863b0e7e3dda5fdc02d0116138c90948279022206c89d8175104e067c59c856125452ce630685a10b3e14dc96687351d9d229e243808d114e2b5e2b08958914f379c30684e30a31209e30685a10b3e) (ReplayFast.packedGroup 6 0x3f2c03083512146424c4538ae113b71b4485049678ca60852453c7b501be014c7e583512126018442781751cc2428c84088f3103644ec0e28eb920c6427429c860d0b411ed60298fcb06a2428c03087b51c4a00c404084bb0972428436890928f6b014c7e591e7068a01840e28eb901be398404580250f6a12e424180850ab205d40ae8f0b00a2039491081488f6b424c3da860d21391ed60e28eb90386037c730909300a63f2c012808b013a01843da84dd09c6418c01b84b508c2120c4cb91eb13b5014e84e8053038a3ae44b390a1114e017c5709063005a14e460984c30976424c8408811102e443c22684490c5a18fc2718f851c4a00d460dc28b0429304e453805f01020a4401a903b04623e12453c96721423c2c45381c51d7242740be80e500a6037c730866717ff15840ed886a92cf427402981c51d72197411f823520763e148bd8035214a14ec4b3908113363c2c0be8b398f2215843c9c7931035236e072808b004a236a4cdc05f034601fa4b3c0630102143e25a84b90a1d236e4cd879090b300d41084053890e427402990a1092e128c840906308e7018c94c4053a13a121c06f8e6100a6071475c847320c6122c29c908100c619b40408687006a00c43218f851c4a42942a9831b01161ef47858291067e245a3dec02d01ca21d408344738f7a424c24380df1cc2014c0e28eb9006e1914570809b0d0e018c02f8e250caa4204785808b004a03942b08799103e11ca3dec487213a12a424890a1253a42020e2d09d00661ef4785805f03891ef609a803301be39840ed87bd21262164840857f0ac2236c85084c3219602147e581a520760df41a489f9251a148246dc8592102158409a857f0f7a424c06f8e6103b6060c24b865b0f2221ac40b881b000a443c89d8acb097e418c319844b09ba451c28f48598f7a424c019806310b11ef601987bd21420a9c8408063118712ec04048a7a102215e031927e8f7b12a430680df1cc214440ed8183026a00cc96e81a520760a9c84087bd0ab2018c04084b50a1e1fb688f8fca8f7b018c25480df1cc2076c0c1805117fe20dc92a823f02963f2c1a2910c854f04d423485610afe256206fc05d054e418c01b8ae1010201fc8508487097e12d4453909d2126420406f8eb9033e1ef478540df80ba0a9c8318ae121421fb47128037010212d484084bf2126427406f8f0b0afe158407b860d0386259c76288c281bf0174153906315c2428401b807f034640ec11f8fcb0582037a153c05d1672121c60d903b054e3f2c6b7807f034a068c75c909d1e16236c40b8c13101e444c42b8e250fda428425d90810cce1e42609cc1b207601746b7807f034a3ae484e8539005a2ce42438807089a428431f8c131f09236e60d903b00ba35bc03f81a31e1642740d28eb91672121c88787c311b6215c7124d6f854e3f2c59c8487003600d40198f851d7218fc11a90a109764274840853925fe1132153cc1b20762ce4243805d0ab60a9c16090a10cf608943199081068a0d9478592a100b2069475c909d0ac221c260dc05d1a5e34ac60d8f85006a304c850823f1f960a9c160861f044a085410b8305051209f41eb842301b9304e02e803500fe2ce4243843f0976130c323909d2102424c10a821705160c4c712850909c6304c75c819f1e1615fc2b0894e982700a40ba853904062bae575880e96730174040801b006a00cc0188f851d72389431f8b39182640ec60dc24b046242842ad8fca98270a4484e8f0b0a72215c88a844c9673017459c90a1213a12742459093181f45148404b3989464272575d11303860422570c0370982020246dc02d0a72112422684dd0c7e47e41458f84914f195432e82a71f95216625c80809077017403f47ed812200c402e87ed00fe3e1414591e1017e02ec413c11707ee17b485447ed80ba08d49588fca8a1f424c84e9063046a08fc7c2903b006a4c2c75c81a500fd142628485af0a1d080e01682028f830b3c6b747bfa59a158496847bd8ac2209c3c8c059252d002637292090e3e20a44074003801238e400480031c56236c56b8e348bb70e7c21e40038012236c71a80030f8a38e41008e408abb158475f454b80aa23cc157926485ef1b743688f2e85370c1419c40e384c218aa067c1db0aca2822004c00305362054067800900aa018417b848701c619bc30c8f7904523b1c154854a81c7000c067806101c5152e2ae926323f9038e7b8808d01c61b74794429b80060a6c06782f70012121c030866f045608a415480550a9620648f9855d019a3b1c044808b1bea00c403f814f0031152e02a846f0cc642aa14dc0cf1ee2033c00180611e763dac071cdf301c508162a5846681c702343688f74819f000c004846905ee033c21f84c501c6186440a8061011a19bc11482a900aa121c306829b1da24b3490d881b2276165c29b87431d9d038e001806105ee0024234808d019e10fc262866f04520aa4243860d05361ce407182051da10a6e2b085db0ab9081602a8663105649ac0cd8ebe81c701541028f450336038c73d819f114d081602a855f105605d49798f2715d5033e04682f7040a1834001800900aa018424380cf102a0a6c33784c10c3208a47aa8ec10552198c935429b9f0220ac0c1818f1d9239d41b29154819f0bdc0018009011a081402a8061090e183414d866f0982)) (q (ReplayFast.packedGroup 6 0x9f489f83d706c20892219c00b1bc200746978d2b0fda42042198e61009201e43d287a30f5a1edc46190a104820954129824d1f9640ec8078f85181f01bc33d92bd129f0a2419482109187002c6f0808b0092230c7c282331f9601bc947915c918719b40058de1003a191c10a8267014e1374461906309c6424c49cc4b70d0d230e25984628867002c6f088a708664282453c0690016378412082531f96458c80747ed801637846978d2b057e39843f690a104820954129824d1f9640ec8078f8500ce0b04112822906ba0d8430f8871842e0854194881d84fa0f5a3f6c00b1bc210ce6978d2b0fda403c2ad8fcb046608f47c2903b0c8e085c10a828904fa0c7c1eb82c508660bf23f6c00b1bc234bc6958239048a3f2c7c280670ed50afe00e87de838b1984027801d257611ba0bdd0a3001637846978d2b02f63e141268233048a092401090a11f96403c81d855b0c3219bc7308f0b057e0a3c95e806f210207143f687de838b002c6f08487092a123c0e247df80921f7a15fc00b1bc205ec7c282331f960914807824d2142156c730824920761864785817f03b6207415f81e100163784124903b048a403c44a88cb0412233c1d282fe903b1864785800b1bc205fc337822705ea0e7c45147ed801605fc6f0417b8016378440e903b02f63f2c12082390fd920760058de1049e09543f6d00f21420a2c06f417ba146002c6f08d2f1a5605ec3f6900f04a64284323876b0c32085c10a80671e160cb418f82831cc23ae41eb82af02f20ea4785897d084e48da3f6c17b051608548f0861f0c420c7c95e913f0026089c132836107ad1f7e95d88f282f70ca40bd47cb87ee073a3dac651042d1e3e2d5857c8a1f187c24043478c3e0852153c3f521d507fe0a880f4828b017c0d1808281bf191c10a40c983b6022c135802700a2070c05187ab0f621edc3ef80c905ca07fa029c5b50c29002e005805f00a6403c6978d2b01be3e1401a899b2076094411b87b481bf091c117824321423f2c30c903a8017002c7128031028a420403180df118642820bdc2950421037e0a2908100c6037c2ac87ed0ab20a9c92040df80a6403c06f817a854f018c243850e81bf051484080631e16037c730805100163894018909d054e121c25a90630c6601fc8f3834510e21f2c75c42a7828a488c8404145828a42720e2d09320c6191404d417b84763f2a0a2c2a71e15037e0058e2500623c2c84e8053201e0174040807f090e05147e5805702f642042b0866708e2205c88782372076069475c822f01be3e14850917b0982429496a906282f7014c80784bb047642820a2c05d00163894018808100a6403c3e090a3028a420425d86d32141051602e87c12146002c71280310102121c0488f0b213a014c6978d2b00b215843308471102e443c06f90a109821dac33790631f0a08a431f802f08960b2c26e80bf236a0fec14f41438ac21244238400ba13a002c730814300ba0274029900f010200dc01a90631f0a0a8413588eb093a128c2459093181e42820a1c053201e050c84084bb0972428436e909282874274785800b1cc211a42b0857f0286037c8504143813a1304261906321261424271894e81bf0174029900f04763f2c3e086d32145002e785909d0116037c24381c503b2002c0a28033028601fa0a2c05100a6403c031806121023f2c2b08667055649a42384143818e014c807807b034a4b6c0f0903b085e3f2c213841d234d002e0ec8053201e022c7858eb901ca05f4012805100161e3c8f691f30286051406483450ac20aa4155908102f63f2a0e2c0df1e1642740e2807d00f61f2c75c80e5004a0d1a3e5c053201e34bc69581a52076090c12882371f0a1ed6850876b1f950d1e03d81750116014404e83471d72076c0e188af00163b144cb91ed11ba23642c291f68ed719bc323841f845608a410b90d304290d1e0ba805100a6403c0d2903b03b6094411b878b21423f2c3e5866f250a08aa0e2c0df01163c2c028909d038a42042bf881c84df194c10b41c5813a12d425d84b920c6428484985090052138c86688d51142202409b878681bf0214029900f018e0274785909d01be3ae401981a5207610bc0ed87b511a60714134c3f1087a071e1e282a2838b014c8078f0b03b610bc46981c71f0a031c6948d2d038a09bc134834721e608421a3c4030836106420f88cd11a2238415783470ffa1daa3dac1e103c64a3420e8607126224ec2c58938838f031c04e820704d60a840e2c8e925ae232a06fc17500a6403c0458f0b00a2039401281c70386037c7c2826b0146040e3d7878e81bf3c2c072909d22f6429429d88750205014e06f8e61038a3ae40298fcb00c21ed424388a7182602040429063006a00c47c28e2501164274245908123ce120c0ae83a31e1640ec02883150f79229e84988a72139276e0ed88d4914f1ed424380531f9612a424e90a11eca418a3dac0531f960d44851806101be39843da908100aa23cc40c91f3114e38940458de521260334154915d13b5379684e80531f9601846099063038a3ae44538e25004a037c730835121461ed484088f3102e443c29c92b9089a42843168d6f8cde130c3434c13806e12fc04048a781be39840298fcb06a2428c3da908111e6205c8878061038a3ae40188081114e130c25f90a1213a201c83148a780a6) (q (ReplayFast.packedGroup 6 0x1c4e294854e866f0cdc92847058e0a1c4c31552a38846181c0b381e4a543133c263866d09094a5e211815503c14a46303815703c54a3e303815703c94a2e211816303c14a163278de508ca0ec605a81d684f716f42db857c84ef09ec1d88276a50722e40f788d2a503149c2c4853ea48b17bc922527f822e0cfa936cd751ef6090478d52518ca2086216dc5ef24a10b5e16d83c505ad265e08c8996a43b0fdc90e44ed8b9a3ddc27652698232153a932c7a124c70e44218526182b606ba92fc5e5219d494608b924587fe42a291bc52f01e91f662fe84170e321f6291ac067044945d68ba887ca4671aec911c4170bfa1dba910ce0303863a2290ec117039d484e34e86df8a2a1b7a905c64d042948062ec875ca3eb1bb429851dd86ca01ac89651cd85c63e0a3ecc1410ee21f640ee45a780d60892275c4eb0b4e183a8dec6510c9a1d928d3c25705c609e28d1c5d909d9466e1ff81d2a3331cec2bf5175905e14fa8b1c2212399457e205876ca28f0e448c545db8832176a89ec3e70df21d6a897c8330ad144861c882f10861445e35d876ea21b16dc28550f58a16141c876c64b08c9438618190d78df23d8286ac43110061d72860c5bd0a1542c63fc876ca157047c2a850a58bca1f348548039015a042c00c4f6187ce3d843ad50a38c9e118a850c06705b142763008614a12714ac07a508184663e4a831c3ab0879416e14e903b8c9a085a807c11706793f2e294857a86af08741ab4f87910e142a7c2c11f06793e0e35d86de9d9b188c7664f77910220943074f75865a00fc10b46df8dbe1dba26fc67109bd3dae20c83a108791ff630185a48e971d2c38c83030ff93d9633b847c9ec3435418e4f5f8a5215327abc3c5053d3d5604e81c89ea704948544f51a1ee1d6a7a0c4410b0e416a3fec7fd0ee13c9e38c876c9e3f0f8c2e980a102020722785c79d109120ce419888e9da339740ed8f009d9f0a7412e86ac9d9b18a43564ecb88320e648584ec7807e0842761c41703ba1db409a871706f53b0632382129d7f17948834eb98bca075273dc06d08fd39e629c85a1227600b440792029ce3067c8de4e6b832a14e4016913c9ccf191c731c0350429398625d8f569c8301948604de181d60c42696c06924dd05ee29e92f0801734b40bd87c100163f2a3e0c0670f81002e0058de1047a090481d8745214138fe31392829a5b0d747e5800b1bc234b411e903a9c7b007c25292029c6b00ec10a4e318ca2084a715c43507ad37e632292449a5b002c6f0835d1f961d1412090a086c3194c6fc435d80163784730804906ba403c71590a11c6a40ec69686190e863c2c85283611d7205e41228f850fd6121c03c909d0f4a1e9c29d910f2276167490485611c610d8671590a11c6a40ec1ae900f001637841b08e39807e34a271ac00b1bc20d74127900e9c67181c85f46eb8dd60c42718d06309664202715c00b1bc20d74129900e883f194c021841e9a5f00fc3288337042d21c601e8460884b194c0218466812b02548ba4361848a3e121aec17b058619d492f817b058619d4114800d044e002c6f08d2f1a5610948508255049a40ec7c2836106ba21c2212c00b1bc205ec6978d2b0e8a40ec1248f85042a085c144827d060a0f5c21286c6827f11b409f80ca9c4f0b0417c4e2581d20cb40974df9808611926f4c4b10135379e32284bd013537960209260813700f404d45a989d6208c2d44d2d8016378400d8021003e3e1475c8d298c8e303e1968216929f01bc8a648a780da450a3f6c63f089510de336894e8867135434b428f860a0dea0bdd0a3001637846978d2b02f6003421990a11a521fb4712803b1f0a08cc12282491f96403c81d866f257a10dc14782fe8fdb10cc850801b001a002c6f087ed201e08e412782451f9640ec7c28619008600fc78590631d72012c0bc80790f4a443c0058de1038a229c84047ed8866428400d800d001637843f68fcb046608f47c2903b008600fc8318eb90fda3f2c0058de1009a42740c980790f4a443c90487432149253e25b8342914f451484984e3040642723f6c00b1bc2156c8ae8e610552012404587ed00f248d43d147ed801637844a7800b1bc2186481d819d213910ce00d800d001e002c6f0824104aa094c1268fcb2076403c7c28043007e00ec8318eb91c4a129c2199081009e1fb47858365044a0aa41608e61011648e23f6c00b1bc205e415f8e610582036a219c63300163784253824d1f0a094c8078255207609047e58d2f1a56229c8d6867b1cc23c2c95e804902f20a24194807904261e94328910f254a42920bdd0a3001637846978d2b02f6389421987ed1f0a34a4850824104aa094c24d8fcb2076403c60790809a531fb47c28647213a121c0058de109324204461c66d0d0d1fb60058de1090e093411990a11f961fb4840806f22851fb60058de109324272219c00b1bc210cc3f690a111863e1411982491f9640ec30c894f82fe3c2a461c00b1bc234bc6958647042e230c785876b1f9608f44a7903a8ed701ac3b5494f801637841968eb903264272461c00b1bc206140bc903b065a3ae23f6c00b1bc210cc0ba801d1a5e34ac120825504a609347e5903b201e3e143f6801500de01ac03390811e1639840bc808b11e63ae440b832d0f5a084409482670382028a3f6c94f257a187c10b8215063e) (ReplayFast.packedGroup 6 0x28e651c8c6b0cf616ec2e08c8390de303e2be84849473006c5e88c770cb6125c3c88059102e207c88787a914722c240c38078947300dc0198c67100e2e7a31ac6330c6a319c0218c02933b013c026804b18d630dc8d68bd090d309541268c63181e300a371c4f908c507160de81bf003213945a281c518ce26745848c73094a1b8c32083cd0b8221a434384b718d643ec0278b73011628e434686c10c561c8c39f86f294732dcc1e883c718fe0b6491c822912f70ac461b486987a20f1c334866f0cda31fc61b82d518d6013496d8b7301160ac491c46e3838a319c4ce8b0918e6129400d84e50c8246144bd8a390d1a18ac35686e30eaa1bfc641863b10d128e66398c670c820f342e08c7f0e7e1ce464186f3190e18ec90486e50c56197c40486890f112706320868692f726740e2866d18d6131c4bd49bd87a20f1c0df81bb0cd219bc16a80e0933b07142728c7318ce00cc5cf8b450b66170429c854f133a31bc8c284e31299267632085bb0b82130c343866d0cd631ac64385790916157c56841c589ca2d141e883bf00860a740e2497b98de2c244bcc495128507160208b9f006e2c24639819312f200dc5848641090e11542598c6b038a48c463f4979806e2c2402085b30b8225e427c91690d661c242a8497998e631bc43dc4ab128513961e883bf05464b2c2728c7b168a21ec6338037161201045cf8c730326010c6018273037216ec2e0824d049208cc4bc8c7718c630dc43786190cde321c2be8bd10456158c4e0897b147204041cd8a1a92f300dc5848043180601042d985c10aa209341248c770e86318a43dc4e5168a31ec965801b0b8a16cc2e0843f0c72139c286887b04e6300c01a803f16122e7c639854f094a064c71e8539133a204c56487a900f2013c026804b18d630dc5e8911f08ea0574115487b8b66171421f850d09ca2d1463d84e725960efc1e882a310f600fc5cf843f0b6617049778c7290f716cc2e2843f0a1a13945a28c7b09ce4b2c00d83bf07a20a8c601887b161201144bc8b0918060924631497989ce18e44bc8175034231cc5e884a5009648fc225497989ce06ec4bc8233186e47745e8818718e521ee0dc89bd0066070c5cf44e5a5960efc1e882a309ca2d7443d8b25006a4b1496f52e189c623b296fc03325ee2ee2064c177019121ee27283bf07a20a8c43d8cb384a6344243dc245184e191c11c824f0426314c64f866f073a08aa272d2cb077e0f4415185c50b6621ec96f827109ca00dc28692e125d24bb465984c3048e32ea974c27125d14b862d980370b8a143496f803704e21474659ccb311d913961df83d105464b2c43d92df09ca4b8427392ed1622010498484dd0b6617048b4873f0aa14b8643d92e125960efc1e882a325be13949378b15163a09c498392fca617022c05353078b8a16cc21f848b0a1a28aa272d2cb10f60efc1e882a325be13942e285b3261610fc273850d260d4c2e9768b11097a4c261238b20a60f4b2c43d83bf07a20a8c96f827111d9139613883bf07a20a8c2e285b30a162c6427288eca5fb2c440208af904e24bde0dc81c3137d4b7e5798037006a00cc9628b3b048e2d6439f92dea5df153c29c8a30a5bf2cd459d8b4d077e16cc1e685c116ca0d042aa92ee90f721ec970825316b219a45ac83bf07a20a8c11c8245049e2d0459d8b490456191c1ce821290f74b8496592f725fa4b7c43d8253170e4b6c16793058472313a43dc25310f632ec02192ff848a308a43dc48f10f54b7e96f825319ad4b7e3398481090e12c496f90fb0db22e1a96fc87b25bd4bf697b92fd09ca094c67752fd8b8a16cc2858271077e0f4415188eca5ef091497b4ccfa5fa333c2558cd2a5fb125424c8ceaa5ef4bdc03992d504e24b2c1df83d1054617140de85b30b8206fc8a9803f0c8e143412792fd257e155411c8c3f1736316c273853d14614bf611c8c3aa5ef093c970866904e20efc1e882a3037a06fc3e0822b25ee454c76087eb073a121c5bb8c8b10f7139c43d52f78cd208ac1df83d1054616ec2e08c070c3221bc5e48c33183e15f42b18187074625ea978c3cd0b8221bc95f86f2a5c306fc0dd83d1078e4b8406c82d8a5df14f418d8a18a5db4bb4021803716014bb65888035181547c61b291f0832306f40dd8175032205e46038bc906ca05a2970d2e125da4bbc97852f5833a307a979c041172d4bc658092d504a608a43378c22a5df4bb497092d5048a091c114866f164148f6025817924794bb697092ed1676091c1178b5922ba2d02976c5b30b8a4b2c01b850d077e0f4415192e1258a00dc97692e918154bb601b8247045e28bc2738cbb22ba30fa970c5b30b8a06fc0de91530a1a4b2c01a83bf07a20a8c9708af304722d04114866f04a62d62970c27125c24ba62738a2ea5c32c4411c8c3f045219bc96fc25319754b1696f92c516b94b7e1358271184d4b7696e82af0556315a96ec5c50b7616cc2e08b6f055a2e3296dc1bf03760382659ccb309ca13845a64cb396a6139c65952d5a5aa08bc1228b04a5ab2ff411c8b00a5a34b44123823b17f94b46611822f189d4b361238b58a59706f40df8018a58b09b459d47938abe1e4c90d441f8cf601bc20f52bf865e084a95ec64b0c92153295cc5eb013202442e383c103a94ac687c803924894ab60fd81fd11254a960b081650031))))) (q (q (q (ReplayFast.packedGroup 6 0x152c49c8cef02061b5468a4103838a152c97b8939164233bc5ac81bf037a00642e281b90b66040c2838cbb09c60914611803f176a070c45e410389ca1a3497b893916b206fc0de8019038a0f441df864b22a60a74611826b0d6201045da8b2116b2006c0dc84dd08aa11746968b8711e222c4024808b261603e408149399272152c272914d0c821a348cf867b0b8a16cc1e685c123ce37e439385070de61bfc356514d9272152c2dd85c1229a4aa48d6886f0afa4a848ab52a9a5524bd2999c24f16914bd697a854b038a4ccc1278c92a6674bd40e286d5263b093c65152f5a29a24e45948b11163a06fc0de801900361ce439f91e7223e2cc459683450ab2197c0045249a5ea301a52ac73d0af924e69248b050a962c6457989390cda13940e285c507a206f41e385b30b8206fc11b92d5161a454c71c850716222be42a78b1d09c614e498282d516520ab452a53058c820f342e0868d0c561d0c39e86f2a49324e42a581c50b8a06f42d985c1037e08e412792d51682311c61d91531c72141c61f854f1736312c2718539129947760c98c4a981f311c61f8bfd09c609ac5154939a5ee07149828b208a974bdc49c8b210a9607142dd85c10472093c98e8c4f193619ec8d68c0e8a974bdc49c8b21038a2d6492483d1037a0f1c0df8cd70a960b548ee9321a2a64bfa8eecd1519ae1984590801d1976123c02781bb08de093c40f8c9b0f5201e40ba818b02fe2ed48ee8be699c7093c64d4a5da3e22f9a2a5d2f712722c849248d15038a2d640df81bb19fa12642a580e1170d24e692481c509ca0f441df864126660a746718af314ba24e458a8b290cc206fc0de9153162200a41e883c70d0e121c2a58b1d15ee4b6c16a822b068a4c8439c8b30a6431a1c243855f00122cb43a18d2f161a0af457c4a5d965206fc0de915307a20f1c337866d0cd64b2c58282d5007e0ab457c8b31162a2c442dd85b30b822c742bc854f0a72157c52e4ce3a64207146719249267e19bc336933ca67f4c840e28ce307a249241e382d909ca190449c8229267b08e45a08c571886152c5b75321837e06f41df83d126660a748a984e50c82121c461932099c70efc1e89333053a49241e38ce3090e1fac99cc2d525b5338e21b81bf037a0efc1e89333053a454c99d9249038a0f1c96d82d50cde4cf4671804f00962f743fd8d39849e323a671c66f26721e8c8c38ce3198632bc65b866124361e4466587c517b1338e33793390f46461c3d2910f267e489469c8ce2a67f1e948878d09265e38e41278c969a73489490d8d311a7219843e2879117e54cf6337822b037a16ec1e383cd0b8206ec3a187351a5e0dec2bc81b102d54cee00e802316994ce603c824f02fe06645f287fb192d2d5e5a68b4f16ae2d9c59a804f266f14e43c95333a49243ec999533585c623a2999c1c507a20f1c16c933122ba4b72998c2ed11c54cbe0bd922517614cb6122824f180d4cae87d82d904514ca62aa93278a7a241a992c3bf079a3b04965803f06794c8e1df83cd0cde3b04965822b0e1600fc989c39d06794aae121874516194926272868d24924c4c9555321a64212642478cb6a64332bc2528cd2a62f008400e8b3aa6271904357866925e31ddc36052ab89ca492497b81c525562c8219bc03f066d4aae3468239048a093c6278c23193619d432692f10c55492627292f7038a0f440de83bf037e0a74326915326264c5c9248b591976007467e8239049e4c746278c9b1a3a19d43e0822b0ff62e1c1a28be70092061c2b180790f4a1e8c887925524124aac68c8d2f17694c7e2658942a63b08e41278c4f10de326a98dc6690d814c660459266a49349242e08669077e0f4414e84e50c9a1a341e6873f0de618aa924c4e50d1a0efc1e8829d0c9a19a49245317838a4bdc272868d077e0f4414e864d262606fc0de91530b6617045888b210cd2451458a8b1d003218ac01f820d15f2153c29c931b160a016c98b8b1d162a06e42dd85c1166215e498c531b963a2c540dc85bb0b8208ac3e0872715ee2cc42bc80552633157c3c98a8501f627aa98bc73d262b08dc5865313837e06f48a9848724de4c4c4248b20a627121c989848f1092335a989c487109232ea988cb15091a2c4297bc1c504a64bdc98681c4a5ef4bdc0de81bf22a64c4458884a316394c460df81bd22a64c2625784a7196d4bde0e2825325ee2c722a5c08b0a954bde0e281bd037e4bdc9848b1122a64c361238b00a613094c0e252f7a5ee0712983c04f08e14bde12992f6a5fb06f40dc803f02554bde1288af3161a00a4123823b16022c1497b880724122be46978b2ca5ef21bc59886590b76170440491870da62ca433a87fb15fa15f43c88485162918d6346919e838b071463b863518c64bdc12a8b08a5ef071463b863518c606f40df8019006a092c60152ef837a06fc918c07d003118d631a92ca9473300c11a8c368c6b28e463981c518ee16ec2e09231186e21bc64392ef17a215f431a8487092e120c63546358ac618d4584807d128518d631a81bd037e09346019153007e319c5cf8e3d21fe0d8a977c1bd0b7617040dd92e986ca05cc8d685789473071463b81bd037628e40b48365186e48c49654a3994724b2a96fc1bd037216cc2e0812b261a04a2962c64b0dc528e663981c518ee28e461b9231846a090460180351611) (ReplayFast.packedGroup 6 0x93c61d4519813e0034584851915ee019c4de83bf07a2152c15180df25a9152e4de809f0a322bdc034806700ca2c1458483d1078e08dc58689d916520b54156873d0a9527663349304937b027c28c8af700ce2c14584823b16411b8e58a84971639152e57e8b05162a16ec1e383cd0b822cc41c085830aca0d4c5224519813e146458a806d15fa2c240378b0505560f1c06383d105a606ec29ac1db1199146658e80c715e62c2404f800d07a206e41e3851900d62c1416982ab11664b5411d823703862c845868d2915f1146623485bb0b8206ec57e857b03b614d20e2c68d0cea0f1c1e68641260a467c393837a8323250c068c19101a212342518cd2832332bc65d8497196d034628c8cd68193192c01b84bf0dc5027e04f92cb006600d406481c5048e2cec5cb81c3137903260688b59013e07140de81bf032243ec5c381030a964b4461186750486032464d87fb17cd26f604f81c507a206f41df81b9037e0bb400c88b1006a0a722a5cbb50066006228cc48b19f9064687d80d11a2a07141e883c705b22e1c15780d116b2027c0e283d1077e4b2c01a829d184609ac50740d181a2027c0e284e507a20efc1e3864109861a1c334866f25960b5401a92db053a4b741e883c705aa4cc2068c09f09ca17142d980d11272141c28c8191137a152c67749bd813e03440c885190cea0714272822b137a193401a821704a20e7464949bd83221f3c0e2461780aa4c620c8c1c5137a139406885c50b66027c49c85070a32152c3e08191037a06fc00c80350066185c866880d0f5e091c5b68bfb172d185e01a8616937b139406885c50b66027c49c85070a32152c0c88cbb0fbb138c4a5454b8cea1a342a5419181a2146433a84e50d1a17142d9809f1272141c0c88b590a9719043ee4191838a027c0de81bf0322091c59d45198a32027c0e281bd037e152c6778019006a1f3e123808c8a97027c0de81bf0322071404f85190a9624e41e883bf053a17142d98507145e185c27187ce8c2f32ec1238c0a8a97040c30b854a902346b464146178c2e1f3e9668b3a8c2f09ac36a8c2a8a972d4c135808c8a330f441e380d10cde4caa068c1c501a2152c04f89390a32121c96885c50b7616cc2e091430c2d14660e2851907a203441df854b053a027c2e285bb0b66170428392d10f9e12ec30bc61718851f3e96885c50b7616cc2e09143181e185e117922a8a33152c30b81c481a3152c0e28617078e0f443e782d30b8a0efc2a5829d0a32027c0e285b3137a24e4283881101a209ac97040d197fa03445b6866701160aac9334939837a06fc49c49bd837a06fc2448811127300dc00c481198162dec61f826b0556283a3e7c54b038a1f3c96884e5077e0f442a5829d013e19044de9287230a130434347cf87a20f1c99c4617968208bc59d454b8206027a28ccc47013e07140de81bf045e02340c8c0350031040e01a92ca813f152c0c88b19038a4bdc081809f037a06fc11c8245188e453404641918a3206440de81bf262e454c99d41918a32040c0c88b4f092a07142a584e525ee027c30b86550cc2198c5b087cf16cd185e027846f04720914127881f16822cec5a487a91c72186403c8b3502f22cda0c8c1c525ee152c081809f0322138c30b84dd09ca19040e286d519861a3433487dd8d821ddc35646178a3207142a5819109ba4bdc081809f09ca0f440de83bf037e454c14e92870daa09146154519832213740e292f70a96040c04f84e507a206f41df81bf15e6138c5889153053a4a1c36a8b288323152c08185c5037a16cc0df81910a322c048a98507162a06fc0de9153162212242638ac68a3307140c88af302062c5497b854b013e0f441df85bb0b82081c135829d04864b54586861910de2bf42c18b310aca28da0c8c54b0206333c0e2854b25ee040c04f81bd037e064411c82451682453459d4191838a091449c801d038a152c97b8103013e17141e881bd077e16ec2d985c1037e146414e922b009e093c96a932d13b21864437881f1792160c61987a90aca01e4519819100324bcc8c24519838a152c97b8103013e14640df81bd22a608e453b8c428a3324e400e804f0c2e205c40c881f0f5a1f743d480ab00f207e428c46178a9624e40e292f70206027c127804f037e06f48a9801d0c2e29748ab881108de3ce461f5157837e06f48a6d15314ed297671c804f10261ea403c823914ba47745cd4a5d809e204c3d48079101a1f744378a5c94ef131c3f54a5d8a3211bc236858d0cc6343230bc04f037e06f48a9801d191608e461d8a5d0f4a01e430b880d0f5e4c2c5bb87c10daa328a30bc175037e06f48a98c8b0376112c22486170a664c1c97e8559174605ac0bc8bd494bb443c8bb4a2b99861c84651817b257e34c24ecc5c50b7616cc2e0922b180e013c4ec861910de2f248fe8c3293b320445fe493985da0712390cc2b194638e45de44c98c322fba04fc5c5037a06e42d981bf03762d645908cef19ae007424a804f12721c841358c2322a6141c2648cbb13b2027c00c803f176a03e43d280790472093c0ba8179189e297464d40f9a21e1e2c07c84488e432d645908cef19ae24e40278495003a17140de81b90b6606fc1228c2322a6141c2648cbb13b228ac00c803f041a2ed453b80fb020201e43908448927306f40df84e3264232ea081c1c525ee)) (q (ReplayFast.packedGroup 6 0x340425b8cdb09862c9402788191772064c0558cbf0a722b5e39a8793001520660528cf300e203e468884c3164a12dc66d80ab197e34043238487077e0f3469292251012461c1b98d2b1032085c39e833c903301c40528cf31a0212dc66d84c3164a121c0558cbf1a4a4894404918706e634ac407913b0a6e17042d9854d1c724bf464f8175047a16746298561103103e60558071037a16cc2e081bf01f22c9456b854d16ba4bf403d801896bb0294679807101f22c9468080ab197e12e466d865b0c66121c0de81bf177200b49018809230e1e445f5805f00312b5e03880a519e603e459284b919b634040558cbf0c66121c8bd8c9f1a5e2ee4735823f0abe15846298d2b10331f145f540f98cfe03e466d8c7b229903e605580730cfe01c423484ca8157029467980ab15ae2d72055c0a519e601c42588cdb097e2c9402784bd1a22196c6808487037a06fc0558c2722a603e45dc914d00ce01ac5c588db17d503e60558c270ca6010c0528cf300e212fc59284bd1a22095410b832d193d02ae0528cf300e212fc59284bd103101c6055894300e22e2c034805d01f101c64a180ab00e22fac02f806d01f101c60388b25026a32cc6298c83197e029467981b9078e0f340dd8ad7010a2d740ed88af03862ee40d28c9f06ee0d244684071996604d405580c700e601c46418cbf229a34863368df89967250c055806f00c203e666d80f91649320e4a18c83164a12946804c838156018c66d848b1a0102ae0558d11190632fc4a184a31a01320e0df81bd003206fc0de9153184e02ac6888037049a2c9256bc03d09f646ca3dbc48f08dd02ae0528cf301562c948a28cdb128603e624c8d0081870b7417c40ab8b8a16cc8fd8ae10a1a1472052c0a516ba1edc01e80c315ae020456b80c301f22e2c3db83d1078e018462980ab1a2219144248d2105ba0ac448240ab8186018462980ab046a309a56bc0c30f6e02ac61384c11a2224e4030823518a50d7669287351a55030e56b80c301f22e2c59280490156309c0108cdb092a0d7464f8c8308de08cc126881f18a634443d4866f0ff601e45f581871a01320e33086670cc634846298d2b058628021aec35d1649030e05580a516ba14441e883bf018531ee0de81bf00de00623dbc5110b66171428280a516ba06e40df87b715cb00c405e47b7997e1edc66d84890a22131c4a1435d81560d7256bcb25015604fe09f8c268f6f14442d985c50a0a02ac61380a516ba46cc0188b25027f08cc126824918a6344409b8c9e81f302ac61390fb00ba2c9403380f881970b2406e40c3853e17140dc85b3037e030405d803d0a0902ae0528b5d0a2217140de85b3037e00ec0559153018502ae0558c53014a2d741e883c701962e2c09f8c7b066f0b4c8ce413f807606e40df813e819702945ae803b037206fc0658c7b027f0a2c05d40cb80ba2c94055823918a5030e28291b2815702945ae803b0a2202ac030806f00d62c94061828b18f6032c3238217027e093c64f413f97d6336c2dd85b30b8238e41978bb91a4a1544680857b0ac214ec57240cb99662c92061c03b0b8a06e42d981bf0186259c28240ab837e06f40528b5d00760062052c09d014a2e2c09f80ab0f6e314a055c0cb164a013410d8337003a02945c5823d229a327c71c8bb9015601a40328cdb17d605e403c87a3230e47f439e8d2a81570cdc71c8bb90c8e032c592801d037a06fc8a98cbf09c6070c0c580790f4a443c3d6817b0156349413392be866f032c5928c27066e20661268d108f6f019c27280e18582038219bc0a51716027419b8c530ab6019c04f4337984e032c1198b24827f032c8ee8b2481f308cc62940cb814a2e2c0df81bb216d02960528b250b761704065806300be336c5f5857b15ae3402065c0a5164a14442e285b3013a142c0de81b9037e24e465f84e313ba006401981c31771029628885c50b66027428583d1077e06e405282a314b902968bb801d0092022c28885c50b66027428580cb193e04fc6909287221e1eb41ae82551a221edc65f84e30942112c05280a70c7603e41338d25066e2ee23dbc1bd037e452c8a98487096601ac66d8d0117d6061c3ef435d8492309a09fc0cb193e45dc00e808b23ba0b0c0248df316c201ac66d8beb030a01e43d287a3230e1edc09f41378c3219bc2dd85c100de320a065c08b22ee4aa400e85bb0b820d7469088110092336c24a87df247223cc154881923e6032c09b8beb00d60d941124137826e1e2a1aec049018e16ec2e081bb23ba19d416187fb16c228045f5858319b60d748fe8565103e28243d48799026e01e2954c049018e205c9438d2123ba19d416187fb16c228045f58cdb23fa0d72943c8170f72012406682a916c2336c24a88f2810f021c10b9267865a15428eec4ab1a0145de629823d229a1d1464f5157837206ec4fec9fd13aa26c40f8897093fb455c4fe81eb1319455e0fb81ed12e9453662982411a2103860df81bb00ce038279cc8dd03d62312694c5dd07da1d72667cc7f0472315a607cc77093631aa5fdc0c900c603425b0c06f22c12d4e2dd85c1102301bc33d8810969f21bc2be4a779856093468a4a5d917e23bc050894a946f235c45f8a3383da24d2517c1bb0372283e49a8a0f115e07d44624a0f83f607b446e49bd937a30dc1298c4e937b08e41208c768a97) (q (ReplayFast.packedGroup 6 0x130c4d08615101628ba435c64107a20f1c17c82ff23960b72272c02717aa076c1e683c706ee031c27247dd852602ea272c103004e2e2c0528c9b0c8230ec1e883c70376234410e8353119a32ac16e866b2499040e01383d1078e06ec3ee84e500ba0184169810317aa318c5bb8c3b03b60aac466410389ca009c1e683c70fba01841bb805d077e10f4081886b0376076c469838b11a121ae5b7823716e52066326829904291f7602f84e5813e00c4965435d8c2a28ba0c8cc731716307a081cbcd046e08c45e88b8b179102ae6118231189d0296052824b047e2ff2052cc07046a30ea013c5bb0b82009c0d180a5015621bc49c857d02064bbc2418190820719bc1d1822a8157009c0d185bb0b8202ac0818a551cc1040e05280ab0206009c0d283d1078e16cc2e084e50fba153c1ae8819097243ec4a1926f09460b7468a8c4f176a2e1c1588539120d206608184e5037a06fc40c92311285206624e84a319dd1f76052893889cb1f7460f435d86ba30fa055c0a521f61d14055413f85ba0bf2055c0a5004e068c0d281750156121c40c80c9020617142dd85b30b8204fc5e48b6d184648ac5cb8c1f17fa03940ed85610cba21aa09fc5c10b66153c2dd857b15ae1f7409f8c4f179a310c5cd865b01ca2ffa09fc1bb09ca04fc11a835d17ce14e40ed8561141920662dd85c10af606f40df84c522a6000c40c8bcd046a2f9a055c027034616ec2e0857b014a06f40df89f9128603440649153000613943ee84910155029601381a300f601740308063014a250c5fd8a0517c22f942488bdc940b009c0d1807b00ba018403180a5001a06942d985c101a22064876917b0aa127e66278c431896236e24b8942814b16ec2e0857b07a20f1c1e681bb13b21cf416e8381014a236c62f8b6f019e310a46dc8db16fa339c66f8cd305620d4c2b18a4491b716ec2e285b30b8206ec46d8d35171a0d4c2b281db13f1236e0dd876717062e4c2b0835315391d9e158871da49627ca052c5bb07a20f1c16e85c10af62f945b58bcd17ba2fbc5fb855f0562295a013c3d1078e16cc2e080a5004e1c74006805d00c2017c1698bcd17a22dac11d822f05562f9c5e48e3922f6236c5ca8bf30aaa4c9c5ec471d804e213c04f4027814a06f40dd8b8b004e2f2402f816b02d20da44278559068a30cc59d874518462cdc0468a050d1a2d3c3398c1f0952250c25a86c118161d9c38e90cc969f16ec2e08578966f16ec2e08085097215e2502cc2b18461b440464027804e02941e881b9078e06ec02e806100be2dac5e6823517ce27645f782dd056227cc4be81eb1389009e05285bb0b821d1459b8bb9169e0da4013857893c328e40dc81bb133f22fc0f588d6804f02943a28b3717722d3c1b28369109e2e2c3ee8027010a08d45ac87dd0b8a06e42dd85b3037612e425a85070c2a02ac1ae84e30c1a278450281eb133d009e1a285591682313c62f80270cb2021424384b5187e00243a08c5a969f16ec2e08be7046a2d3c5e64bb9837a16ec2e081bb02d22f9c11a8bcd10de479c2c14b37909e06f40dd816b166e06e49658033172a070c45f4b8b806a03e2592c4bb0af1230e32088c2814b02940068031013e10ec01981b903762c945aed18111252c960c18177176128e60dd81b923510296052843b22ad206651c81bb10322b5e5c3823516dd28e60dd8b6d1033076c46b47dd99fa08d462540ab988e08d467740a58fba029456b807f00ba01840318819147204d42dd85c10af64b7c055822f000528e64ec806300c2017439e8a3895af1f740528939026a0f442dd83c70b820174030806305a620644ec873d0b06000c51c822f25ba310c4d58c5e947316ec09a85c10b060f1c1e882d316e631ac61b8c7f190e0ac44d5c56514ad20669688a3918ed1f76052864d22f6085c07c8215065a0a6404f80610fba236c451881902ee2e7a46dc5b30b8213042a890ec8fbb0a6404f805d078e0f4403082d3065a1f7446d89d925ba241246dc7dd013e01844518819a2fe05dc11d8b9a8fbb17142d9850718de2d143ee8c66814b032409a85bb0b661704042807f090e130c25c804700ba01842bd92df0a9e02ac40c864d01f2085414c88db19762ed466b80a519f9236e32e823b16e62d146398c6b11b62e7a40cc5c10b66153c2dd81350af604fc1ae84e5014a307c11a8cfc89cb335c11a8c1086bb302c11a8cba827f2ed411a8b9681f30a3490540ab8b8216cc2a785bb026a15ec6258c43187e2e6c052c5610a7205f44d54071837602946798071090e02ac65f80f9184e00bc31f813f164a130c25c8d011a22336c32d82350496314c64f835d17d61e4440b910f24062ee401981a525bd0d760d191f1133504fe680813f19b6013c0558cbf01f2309c0178071090e13945f5818700f201c4039813f0156132c66d8cbf090e1e943d1910f230e48941b9835c89cb01c4039813f0156132c07c8c27046609246298619193d04fe09f80f9815632fc0388487014a33cc07c800d003600ec01a803f09ca2c945dc881919b612dc6808d110326201c40987a9048201e4629804922c20b045c548199a0203e401a8b25009e00fc5dc801b00e2121c0c9807901f201c401a84690156132c65f803f177214e45928193009e006c24387a5221e05ec56b8d2481f320646978071090e03e468880a519e6) (ReplayFast.packedGroup 6 0x2ac57e80d115f205f409e8b0d0f5a0ddc0d68231069203e406b92ed0a9e14e44c3413d95fa2be458e817d160a16ec1e383cd0b821cf42be838116620d4c2b181a91311034601380ab15fa2c1458e85bb078e0f342e0813d0f5a1cf42be8381261e2cc2055c027160a034405587ad027b00fc07c40ab804e2c740de81bb0e7a38e40d08b311602199409e834502d22c4496f80ab005e00340b585590e8600245964169837a06e4020839d025104f62dd85c1037644b40b6806d0af1034601380d101ae041e3a287ac81af010c07c40d1804e2be458e8b11015603443a187ad01f2003439a8b0d160a06f41e383cd03760de45988173069619942ac82bc81a302ac0138b1d15f214e40168b050c822cb431d92091012203c43180cf0e7a2cc433286e525261bec3c4831b0eaa1a241ae8b00819f009c1df83cd0f5a0cf41468ec08157009c58e84870916230c58a401f80e2009c0de81bb0156007c103864d01f20a3401f803b257e003400d804304260c4c06780d125da2c8458e8af9165a18cc25192030a72203c889913b10c6041c9498afd0dca2cc41b4816902e605d48a440d181a2035c5da8b591a3232ec0c985390c762bac71e40d784824c245a08b9b18b630fc912819313c1034667e82411895033e038801f0c9a0a34109831301564afc07c8043007e006c006803b040e009c2dd85c101a20384437857d019e196406b8b8717062da45c88b7b261204f4912465997ce2f645ca8be517ee2fcc3198e3d0a721b9493d40d78092035c67e8cb7176234249848179247e4cba06bc0d70ac634746658bc50c6638f409ed115020d035e09e8bc501ae2d9a09ec0490aa606ec3718bb517822e9c59a93090cb2489429b80090116204c506813d0f311b8e06b8b5916ca2d34984922504071b943cb40d7830e012404587bd1976331c984928922ca01e2067c01b25da2c7457c8af315fa2bdc08380e50116014443a401f8156009c0c8801f1642038457b80cf163a034457e886f1662158c2dd85c10afa06f40df81bb03b6060c4bb81a900320e8c020913523ce4c444a140cf8156009c0c8801f1642038457b8b1d01a22bf40378b150dc6196c93582a9019d007e0558027032203443f6801f19fa035c0378cd70932019c49c8c230042061c3ef886b14ed035e0558027032203443f6801f1846008467e8187009616ec2e0886f1a3a15f406b87a300f2121c24c848319ad035e8c38373223e335a068c1bd0b7617040dd806b0f8a4ba200fc24d183e009c0c880ab01a2080c5cb8193095e007c006803d1be62cec53b80d716a6304206bc2bf01ae2db200fc04b049a307c0138191015603441018b970326007c25785c50b7616cc2e08c7b2456196c95d87908407192c60f84af0b8a06f42dd85b30b8206fc0208c7b003248ac035865b1792061c2b08791103644ec8a790ed08ce13e426640d1849a307c25781910b761704408931e8157009c10180d101561c4a068cb0d01a22c82101c0270206081c32680f9051a00fc01d801b0086084c1898e2704064bb45868af915e62c8458e8195100e278629c8aea840727840248a0519fa326c65d8bb5094a067403c87a91026080c26e89f90d652816024930904aa2e8c6458c97032648fc40349f9877e0f34385833c8207040c5908b05047e2c324f0cb8704aa2dda4d6c28d26461aca3d6c7ad16022c141188b0c8fbb06e40df87dc8c2f315c1198c2a8323185c0c88b208f2f1e5c9494939970e09345b6486b8cea0b0c91647ed97ce09345e440cf804e2bf458a85bb0b8206ec5008b310b06033a1aec28d0d5d040e081835c8f5b1eb4124823d17f91eb661d8233180d1c4e64d824d180d02ae12a80aa8c2f185c62782331845185e120824d17f90d7664d82411875064658282351601040e12a823d189d03461258255160102ae59082491845009e1ae8943004e028c030893922620342052c15d0355028e33789c0804f0d744a180a302062e2c01380a50156230c0c88c43189612442458c47019230fa0c8c5bb02062e2c0518027014a02ac1ae88c312860b7c2e285b30b8208c491581910922122c04680c918150d7605181031716009c0de85bb0b6606fc1ae80a50156130c30a87130462307c0cd86168e2716cc2dd86151896066c0de81bf0c2f28e4272c07b24610d76081806101462e2c1ae85bb0b6628bc27284c30c290d76030878306b9035e0df81bb0582035a272c1bd037e185c12584e519f9185e0de81bf183e13960cd923111450d760de81bf003201f44f040a38206009c272886b0e26250c051835d191e0d446518c9b0cae0bf417f82a905820a4c5bb861716910d762dd85b309720d72389cc9b00c224e464584a3192d028e0308939191616ec2d980a3223e12e463d8615192e324c019807d0c1a2e8c38989ac8147121c5c58c0700c224e4645802f06a2328c0dc8c8f01460b044058b7711e6205c88787ed09ba030452e8b4881472e2c60380611272322c0178351194606fc0dd80d705f24b2c5bb8267052600cc4798b491746205c04581c30f5a028a435c5bb0b66190433786870986324c30a8c970c1a256a272c027037e06ec27290b716ed139601381031716029464d8c3b07a206f40dc83c7037e031c272805f10d60a4c5a489f905ba328c15888b3038600640198ba293f319042dd85b31092)))) (q (q (ReplayFast.packedGroup 6 0xb40bd47a580be39c23d1c5eb1ea51e6620e8f148eb3438c3ac472183722112389c1bb10850c9e1f981d281d70c9c07541eb8c9e07aa382c04312cd1bee26092e4890701bc24146e380864752344c41d251d197e0ea92b1017d196685481d50122449a30bc305024a4c4a2ddc4170ed9152e2fc8f2689ff117c2f6928489931c442a8446f87f642921e8c58521b90f362d585b5077f1c44855435d82aa108c1bb42bf8082152487642bd8856495a102c4f309fe171a101d1cf03c903ae07586ea83d7010410241c589824a720d0c05f01d2067c0b741858ce61b020bcc1eb03e623120b4c00d090104f63058784826f13e4356410786a6290207ec4bd258903860c987e4819b033444d80fd1169033608080ff112502ae319844a813f12c4010c4f92295007e038801f015604dc4de813d019e027c03780ab026e04f4067809f01c226f4033806b07a216ec1e385c1020e094c66b8be7170e033401082d91a2a160c68e82af1355041e0558137137a04f4067809f00d6041a09ec13d18ee0934601413d84a64bfa09bc0ab004e14645848b21019e4c32066c68d01560f342e089bd0cea03843fd810704a6091466b8b8717ce308c027864d019e027c5ac800d003a022c8cf8217065a0cbc5da86f301ca280415480cd0f161ee2083c0ab01c2303c5e88c6b18ee2674126865b180611bc32680cf103e027c5a287a9001a007403c886902f22e7a070c0e104aa094c63140e199c631da055c64101c219ac92680ab019e009c28c8137020e4c7463f4107804e02ac0678519026e027c068806f02d204f408341699a7231aa09ec4870fd5041e33080270156033c28c8137027a007404f804708de207c3d4810700f104f69998b44820f02ac067809f004e146409b80d100ce01bc0838169049e06145e841378e7a03860708107804e02ac0678519013e01ac03280d113b2333c0838b7304722dba083c09f00ca0f1c03583d105a6241496e897a81c3038405580cf004e1464337874501a103863a286410156033c04f800d042e009c28c83d1078e0f342e0837b01a2019c11382d90d1a18ac38186f281a303442a58c3681a308e411e8c62819f00ec40c40ab804e02ac5848b01004e4aaa055c0ab18061d1499640ab849209143a28c6280430f441e38a01214221ba00fc071003e00840558027020d02ae06780ab0d72008414680f9001a0f441e390fb0185033e01080270e7a1eb439a80f9007e033a055c021004e02ac08386690d1a19041df83cd01f20a3401f82130d5e4c14382833c81570084055864118ae185c6828d35046608f407c828d01ae328c390801b0426330c95f8313094a34c41018a2a804302ac2e285b3014600840e280e101a201bc25984b718f604dc6518249185600ec28389ac81c3071401080ab0e2e1cf439a813d01f20a34006932481a300840e28cdf004e028c1ae8d050b8a03842d985bb0b822e3424380ab01a24c5c61581a10492061c2648ca2838b19bc6f982c300d6071411341a1809234d495d921a81a3190433780a3090e03842e285bb0b66170407c828d007e035c0068213243208ac1ce8b8d1a0a337c69a8bbd1986328c024819d266d008606886410cde028c24380e1015606f42dd83c7079a17040dd802101f20a3401f803b01ae003400d8213045626b41ce84dd230a4c9425b87350af20dec0b5817516ae06845bb8b9317062df45bd8b690cbe157c15e41a180920afc03c8cd3175632bc3d2853922f9008633780a301c202ac01087c50e7a068403792428343121c01385c50b7616cc2e0835d02d209245b692490341008635c80d10146121c07080ab004e17142dd83c70b6617043ba8021183e2db461980490cb215e41ae922b1676157c0458aed0d7648e232ccc330cbe307c243866f00de12cc2428c7b1816156400d80090e7e30ba010c5bb01a219bc0518487015617040dd82490042196403791e70966121463d85590afa05748f88cab192e322c32f80090e7e329a32cc0ab0492028c24380e1004e06f42dd85c1037615e41ae865900d618640b58b77191e2d240ba82be8cb3009c051835d0156092424380e10e8a05a21aec1b905261f74060803d09fa131a068c0a3090e19bc07080ab068a479c1158227001a01ac16180f901a204f439c8d0d17262fdc6738187057e1f745b341a1a4560afc59d416997aa2ddc6478c971692061c15f413d985634d4124873d194503462dd83450cde089c161822b001a03e405184870156009c1e387170eea19bc1a2822b00d6011c00691e701a21c6409e8bc904921d145ea413d8b7617042bd81bd077e06e41e6834d02d21d1464b81870f261cfc4d18533067604c40d640d18b7617042bd80d1027905a63a28c8e81a30344669856315d904f62dd85c10af62f945ee855f15d903462b28aec81571d14055866f0146121c01380e1163a16ec2e080d115fa01ac3e2921904562cc459483450cbe04f42ac8579096631ec588801b00121cfc596413d95ee19bc2428b150abe4864594865f162a015490d881b10521c7c39f86e5165903460138b0d015619bc58e83bf0b760f342e0813501a20d141c3834d23ce08ac5988b150af6003439a856101f20cec54140d1826a02ac0138b1d0b76170406891e7162a15ec2b08a9c81a304d41e383cd24e902ae0138b1d078e16cc1e685c1160a) (ReplayFast.packedGroup 6 0x7cc0fe88d2a22b2254886c1f5113d43ee17282eb11c543761ee83e111ed26b600989ac995f0054006813083bb17ec0a081dc8e031c0465747efa34e1fbc3ef50d7a24a06c2866c7df218743dc49c50aba1ee1d72852c15904420df2850d1e11d8e073a3eec5eb0fb942062f581d4a0c701940b5500f8c9a0862800c6e304321934282436f816604540e740ef86de03ba619c05d1866036261bc00f186d3e16007800d01b13da66598ba29ec300d403f47f98ca218aa377c4cb0a4103be07783578dde0c420a3c4110e32051c3fc83569bff49140858dff252d389e2f681151c4d2016402854a90070f841c287b91006462a15ad0c305693d4e3888f848e97095c3a54f4182820d62793c15b00ba06ba52ac3fb14a92b9e3dc8ae699e733cc1884ec1846a3722738c411028d38f630392049c6b147c046435d86ba0b0494b431d87b60c72713c0b503a137fe9588af69bf305540d54d3987c21d7269ac677231d2c062db8b009a6303fc9404d2b813234562f3850d1a2a142a692c64d0d59347600b801501b5346639492049a2b11442904129807204a2378c6f10a5e0c42386c54f0aa21c342314d118e323d023b8c30f07ad02f600b80110179052e37c85d501fe3d820a3c5f90ee1001e0a58007028d34361f389389a1310748314d0582760d62680c30b06f533ce42e82dc99cf19b4315421b8436031c169474b881a1aec2fc874a99c7055492c435988221c641ac854a96d74a5c0aa8b6b06b90ae614e864d0571337e3238216857300d410b42b585720ecc15a4cdb8e5e05749238b610afd333e3868701130d17762ee810121ad332e0198128998f05341884cc3808609ba65fc05d01b532ce008801500fd32be386862a99570a8c14f8ca780761ed2651c4b90af5261e35e8986993f19d4360427987ba09e2095c00d0255307e1fc8c1f0ec9326e19e803f0675325e16c82d500ce46ba649c013001a02fa647c0312195321e2138c8699170fdc6134c87978a035402f81e0990742fc63fd1f90361309e08b8c27243931de12f80af247531ce2948c6f88a2448a0b1c16322c5192632486ae98cf01ac16b4c639fae3c841398dfe98bf01748d74c5b8c9a1aba3b8c7190ee1315e182870f0e0621a2629c753244d313e31286ae82bf058c0af80189897311c03582d2988f0b641698c438cea08aa61fc5e722a130ee2158b34986f003406d4c33801e01fa617c84f0062004c05d43b18bda0fdc1d84c2b8a5e171a51cc96707ee06e42f688270e421adc51c8842984f308c71a833898470ce4328833c8ebf0fac13c91d70ebd307e19d864d1539099613283d6983700cc09542b7882a1aec15b4c11883a42fa607c24b1f252dae5b5837a981735f46b2824b1b0d301e2df85b10a9d2fce5f98f2b210236625f9cbf3048209347864bff85160ce25fec05d00c20b4a5fdc15922c52fde14c81d697a30fd418f8bd097e7359c11a8d7a97df19d436141658c0e05940f44beb8b6e02b48a04be7849e094c11c8fa097cb08dc6bf4be18e6a067c19e4bdd823602025ecc73b0ee92f56182837697a30a141eb4bcd83ca019485f4bc987ea048405981ce978b01fc4278033039d2f0643b90b30a952ef68e381e08eaf464c3ab4bb9976a2c3c1288b22976b2c2c632825518f12ec66328c39047a2c2a5b5c67916d52eae02e91c6974f0c8c1eb4ba380be05ba5cfc03105392cb63048b2c973701841154b97a0063ffc3659000972b17e43ef4b93884e43425c8c58921b904962f58124970f0f843ad4b8382ae06aa5bec711023e0cfa5bdc6710e611afe21486bf05aa19e43ba4b77878a0a925b9c05d00ca06a223bc15b08ee15fa084c44109d10416084800502092dbe2d685bd0a192db62d5910c96d7019c114425d8ea609741eb4b6987ea083c387833a86bf054c1af4b67840e1bd419f4b6580ba020252ac0b914a92d66107870f067d2d5e0a6909296a706c47b481aa969f14a48f14b4d837a0c1c8684b498e1e1d1a57bc0d515ed2d16106811b067d0ec609083b096832cd490e4b3ba38a00348e14b378dca1e5a59ad0bf01222782598c6090b492cb61eb90bf012e2782594c111024200624d1c5e713452c3638285529603135c4f04afd843a0e2c7c44af987960ef419d4af781a60062579c10d00312bae0f290df02dd2b5e2ea875e8f2f1e5c0bd4a9d86760cf401f821495071ca48b54a77860e006252ac5ed03ad1e8e2f683f70f461c8485487130d6e28e60888018945f0b5450282d884cb135426b82649457097c16e4a01a15228040ea4a0d81c60f5a06fc03b01bd2816033822a940300e405f49f983aa42a401c91c293c3079485f806501b520761fa831f1039276601e8466935b005c0b749ab80c208924d1c4510a09267618f83d68eeb18242158774824b04940eb49878d7e18aa32cc5eb0cb110ce12e843292f7097434b49778076306a4b3c3f70f4524e634e920090eb047c2a9486b88a2154a434c62b108a088c1bc486385420a9412c82fc908b1c9c396862a90870fdc8544819882a4732070c4a501c11fb60dc92b88fcb128c92946b7801e1ada30bc7110c2d13fe32784fe8fbf105488b43d18be60f423dbc04f0f6d1f7629492688f7b0fdc807414380b2050a0dbc02d2405039e0db80e68b7717f42dd454b8822152a3dcc5d522791eb6252922482f7)) (q (ReplayFast.packedGroup 6 0x16c42df92bf259a0d848bd9266841f454402e805f00c2011c04d820f148a2e246288be90a6a0aa436183a919391b0e33381750692087c3f491ed03b6329c67f453597d231441e485b90ea61d3c1e785bf0a6a1b0c17e8671074a0e0468f8583193a15941a589288a6b2fa46288b89079216e40f48d17056214d2522d15100c2017424383d30792191c42482dd0a421e0c17e420fa2a20f2402e85b900be07a4030809b07a60f3c2df82d3041e44b433586690702160c1d482af19022dd461c876717a50abe1e483cf070216e40f482af179e08dc5eb42af855e2dc411b8b78855f4c7461e8c6118b215941a682af14894c763b38237194944b61e483d305a616e40f48b8918f22fa498e83a503b644b298ecc51046e3272107c3c907a6454402e806105a61d4c3a8862b0c8e083c63c90f3226945462439150877f0efc1b053198952124466c52fda5fa4c6466a848919d94c6624e848b19a14bf66588cb5092232e204dc48725fa455c04d531787a60f0410882170c9a0a8a989cc71095231d2988d2ff0ca64774628823918f14c362e185b101ae49ac28552fd8d024bfc97e8cbd0ca64774628848706c2452c6619311261a346a988c32f25c94c362df86f5253e0cb4972c23d1939027e62d8c6881374bf4589848725fe2c8c9728b1b255a19cc59587050ca64bfc59183d30782027c04d92dd05454bf697e84a7090e128c8ab8b1ea61331d411d8c4ca5fb4bfc97e8b23090e455a983ccf1260b127467f52ff8c8e339a97ec4a519fd4bde3a992f58e9e06128eec7530ea24772979c55f08d54bbe36e86d119014bb63a8874f0cf20dd43984e25807e3892974c48d02f504de3a9874d0dba1b6458d8137164d4b962548b1e99cf1d4c3a88ce6a5c300ec14591c2a5bf08fc62a444b89ce112a62dc7530e9a316a96ec7530e9a1b2c5938c5b851a316a96dccff09362c7a96ac35317ad4b469688b1f19aa123c65c52d1a5a22c4c24c8cb0a5a3122c2528b16a59b326424b8c90a58b03748a052bfa57e123424b8cb8a57f33542518cb0a577324402d8c3ca573312402d8cd0a55b1d4c3a886530c554aae31b853709c2111a954c6330c62332294ec3610a361092949c06122a14a2632792429a7b08ec69e52878d421a7c4a9528587e6073a941c5370c761bf2331c55f0cc61c7a93fc3231bc149ee301841d03c9329e2b08006889f18fc227402b805618f41054861865e329a30dcb390ac2186c2ce86fd10c220e293ac05f0066155a2b9c5731ec949ce26a850aa4d70a2c382401d803a01e2934c1870ac2167292cc28b01bd3a5618d8e949ab3368c0c18d58a4af00bc1054da99e863cd429b8f3a9b3f367c29b8da8a1030fcc84052538b7a16bc2a6524d8bfe3f2a848d085212214dc827524b995e49da924c24f04923cb2882c5e70a99113e882844e9283145c4a0408f8a6e023a095c01502553d7e2ef8f5e8eb30f6c177869f0eb1490e2ef90bca473003c006807d21ad1a3e95e86ad0ea61a3a682c3031a0948c6213860925f648ae0f2814d15ed0fe638583f8a44f0bbc2185225870a10c2671c66d08f92fde3dc86f922e92f460dc8bd10b622fda35bc39f19c5103e0dc86b683bb103c0ee4b57821e2d5a30bc3f70c2d3b0e2fe8ec2a433104451f520b848e08bc7dd4a478816101c2028a46a40736c424f8dd0a4030fac3ad51fd82ba49ca586c11f0e222c345bec3a916f907fe08681fea38b19148e24be597ca3e6411c8d9e97cb093c5f251f39b223e2c11e8fcca3e3193c23351e38bea17dc47051dd8cf618aa4ecc50313b147563e285788d2f09341198fba84c7098c34b4bf787ea0cb45fb51b3a35236c48d98dd0a30b46146e8823b1b090fe61fc8764a39f0f0c1dc833aa39b005c00880bea39717bc3b24bb997e6267463c8b0b048230e25dacbb9176946961f791a4824b0fdc09241798c1605e28e3c4a720950a6614c927e97732ee4127825319393e4e59490a897cf2f9c7c951c5807a11928d4d1a920aa123c83751b3891a36f28d4c49b094e40fa8d3cfd31b2e092479441ff8a5e07fa8c9c5cd0b96253232fc5ef21f2024432f518f8c86191c19d51858472094c7de50b18c8a11921adc41121620d6a8c0d181131e163455d51818b2616144c8517f9dd240cc1a98f9ea2fb23e448682e1127d224e2e885cd0b96277a0bcc179112a07e4457417982f207bc4494da591c207cc4564be797ce369411d82511af936965f38d87046e36921a0c741068145de1fb8a7716520cf23afc6a304ae1d7a183c64d1cc507fe18381fe93c7173c2e885cd13c545ae46582eb11a545962e785cd12a524c649881fb11752bce01c8af2a2c74194841849b1b8d276632589d8a2c30f7c1ee83e11385455e0319151806a02028a7c03516c92676194899c9e7b067c0f24c0b9e7a45448a78235049a302a8a8cf3d04aa08fc605514f9ad209047874f3d9e7a453c11882491815453e7d082331b493cf679e8f19047a35ca8a6d14d229e08d41268d84a29f35c41208f16a29b3dc46e882331f79452695688b903f2227a7c9d1491f123e4c12a8d7aa29345246cc823f1b1d4526120823d1fa92f56032806717a9451694181fb03ea22ba89ec90305c223b289ad0fb266a23fa898c06500ba06b2896c8cd05ca234a88fc8cb05c2233288bc5cf0b9a172c56f5115a22a) (q (ReplayFast.packedGroup 6 0x26c02388c5006a0004697917b0f6a0c4c0db865b100e20248c383630e664bcc65643638136011c4628035000234bc328917b0f6a0c4c0db8539042a170c2d88251032a06243f2860b0e66322462d828b0a1a147a0dbccbd176e327429c81890e66347a0c4c1950abe21943c94001918a011c04d83c10b620f3c2df854d000232f468d8537036e32740c48be906c60cf45db8319122d0d8e02f819f1ec1062664e85370c7611a41e085b9079216fc09a856113b606242bd86670cc2186c6288d1707220d4421e8aba836f18ec04d8b75176e06dc407913b088e2fa42b08362800323142df85b10a9a00d404d865b2552000466486630f222fd44cd80010b39198e04d8817221e06dc5e18b750b3b32a411f825118ba321462d83511a4e1b2c6994001993e00042ce873b118a026c32d85bf08d216e409a857b0ea20f243a783cf06ee1cc43388663047e08ec6528c650d96316c6504663987a310429b89da8b3b000464f88c50b7e16c42a6803507820f3c2ce86631052017c4ef8c3d04a230e403f819f067a42a45ce821106320a2c4e581c31685277e02f80350b860f042d883cf047e08ec6468c6518b6328403f819f067a2e948548211051614345a584e70386277a414cbcf047e2f5a331c7530e9e111c5e7823b17de1b2c4428bf0888f00d44cd4001993e23142df85b10a9a111c000859d8a6e14ec5ed8ba915a2068c7124001993e111c4628035008e1d1c414800113362f6a000c55f0136167441c8837221e461c90480012435167604d86630b3920a64cd8bf88b3b00d404d92150b39198e3a6874f00be2fe45e7823b0abe2f4c2cb860b08761e12223c8c52552196c04d85610f22205c40d910f227620a43318537088e165c26e860b0a3d198e6668c410dca0d4c3314c9f918a196c04d8061193e329c3c8881b105232e429b853b199a2ea43728663068a0d345cd8c8d0c3e3dd265cc0350136485459c4ca7918a4aa464f8061006a026c653899b17f22f6c29b92150abe45bc3c94ca7993e011c3a34c9f918a205432d809b194e32e404f8537193d027e6468cc104a2027a65cc65b0d961b6464f8537198a0d446344ca78f8a20545eb825117de2f4c365835117e1327e0c18b3897df2f4c62d8bec93b7062459c48c5918a276c64c8255047e094458f8c4d18ea316c1a88d030d96341a5c2c67916f308f462848c5918a1cec6874b75806a0cb40d28b71996604ba3dbd1870f6d2316462809b12852b46620823f19192316462804708d2026c3a78cff1972341c265803515a245ec68586e50f3a3dd410b8bb306261e5a568c7530e9e326411f8c9f18992b3e9728c5094af0a2c2864a458ea61d3c161c2c317dd24a65938c5b161523164ed88c5125127ce6508255164d276e0238cfe9313090462e49298d96340a480c7530ea218aa462cc5b0da631d2454c09b198a341c6918d37004618e41b98817221e48240db8d331a5e2efa023c583008e22a4323884901360f4c1e487eb05aa24043a782ae8e3b1d145d84047808e191c424871d190222a6454851c8e3b1d4c3a882390c5619bc62c44c9990208e462c42af8d762b3a023c047055e316c26485838c8e1d4c3a8871c89932c2c3f58b07046e1d1458742af808e13245934047806a130c66f914f010a0204023805f02ea16e423486471092026c1e983c90b7e1ce43f582dd0752147429085831152182c1578c7510563222264cb130c7213244628739166523165978b130c8e11a404d87530ea216e42d885bf0e2e153458f85790a6e157c568871d8d0618aa264cb13013634bc57d8b1f0e861cd45878b330abe39aa083c7530e9a1ab204dc71d118a4ab4335866f1986121c1b08107013616e41e483cf0b7e132471c811f06f215e4494898916661264687498993b62c7c5878b070abe066c1a5898893b7126464c823d189924a658b8c45047a3242462c10701364b42454c5c30b62316c92c850c8f63170c2d88507019e1412264c5b10b7e132238ec71d020e026c5918cd909324b6a3b3d1130f611c7604d81070e3a2c5c24b8b1e8e3b126c2578cd4866f05e479c88a8841f4524454893b03ee2312083c09b006a041c66f8cc3041e4afc66c420f820e330c01a8cdf22a2018419b871d041e32f238ec48d091633fa19bc09b020e330c01a8cdf042e193410883c922a201742dc805f03d2170c2d8828b0a1a0cdc2468d1317122fa45ad84e713b50cde95f8cbc820f026c2438107066e4bf4361d30d22950cde08386c3066e31c42488c74866f454403081070d861d9c02e83370e391d9e624849118991c765c0849117090cde8a883c907a6017403083368d87026c8a883c907a6017403082d316fe31148ce8c6c827316e41e483d305a61d3c36381e9079e16fc09c8c7916ea30e4640866b0702160c3b341398e9e1b1c09c8c490daa316209cc5b90e9e1b1c1e481e902722e0436a8b8e82731d3c36385b907920f3c2df82ab0272345c33583810b061c7209cc2ab0b7216fc4f9897d046e04e436a8c9514ae33c439e85828a6b31c411d8c48820f121c0838084841f310411d8c68820f0f248a8805d00be018404d875307a61d441e7820f16fe31145ef853519b2191c522862b05a631b433582ab0702041c6744535a2a2026c0308c45047e14d2107d15100c2083c24b8535047e313229ac09b090e) (ReplayFast.packedGroup 6 0x664305808e86a302ac97b825519490c1e3a8874d0c350b0e01a86b901360f4c1e4929316ca31145bf82dd056229420bdc5b90b7e2042055c0ab008d041e33f8bb481571b2c004c001001232c466e8c5b18da041c66c80ab0da63382055c17b162e0c1c13380cf16a200a40838cd918b631b404d869b09ba02ac40687af26162dfc3e0823b188905ee0838cd918b605c61298c6c820f316c636864d0ea61d440838b1704723114337862a827b4c6c670410798da35bc62282370e8a3242004d2ff0012344c3268c5b23ba31e4628823901c3037c59140098ea61d3c0c280e118b63304691865718b6037c593802301361d4c3a889f30482315433d91e70ff61fe41a2836717da349c0058d030ac60022070c0e123ba193490384b90b3903860708c390482037c49440e18476094c58380df8972455a023c0010f62334497f8cf1008e33d432682af23ba14d2023c00119a24bfc67880470ab5027e1288c70808f027c64a800119a24bfc0238cf0813f000466892ff19e2027c624806f0d9633dc6f98170813f0004668809f19f232d406f92ff19e21d3c36580e081bf4bfc678865d0c66026c3a985c30ea20f542dc85b11a6a3dd43158cfb175e19cc372817b215e33da04fc00119a24bfc67887510e9a194469791dd06c6312411f8c94808f094412a823f18e22c6c1a88c48800300043d8844b027a037c678810719f218d467a804705862d5401d91e1042a027c1968baf25d220248c3817101361d3c9708b8111e603863ce8cf6813f00ec10a91e107820f3c64a8c2304aa094458d8c71013e0382161c0010f62112c09e80df19e2041c67c8635008e33d43a9874f09ce3b1c1968c95047e09446248c710d960b0c67b44e789ce33e42d8874d0b7e2ebc2aa853d14621a7c56f46358136033c32682af18e2094c128823b163632546248035102a3dd498b8cfb0cc62eba023c001027a037c6788cf5008e156e3658cf6808f04f40008cf501be33c40238b55051605c636c8c70808f04f40008cf504ce112c06f8cf10c6611a404d875307a60f043a7809d0052139c02382a3101a0b0c3d78c4904822c6c0b8930b1701041e3a9874f0ab631c41578cf50d9633dc1618c49048208fc083455b84a60944083cb1b22f6325206fc0010f62191c0838647027a112c000846901361d4c1e98751079216c42df8cf5028633dc315866b0cde33ec62492b90ab62d5406f828b18e20b541568239046e2c6c64a917b1c7233e49948bae8ab718e40238809230e486c67641438ea619a43a786c0827b1d4c3a781432636050c225866109c2138c00087b10e9e1a6c6898b5f027a1e744bb413d827a1d4c1e983c90e9e1b04363867505a504f600084690f82156c01d86351872094c09e8b068c6b00ec0008469048208ec09e8b0a8ab72d1c11d8b42828718d4000844b0f621a6c69186b51a2e050c36d8c808287191c34d8d2309c218e404d874d12ee2d8c01480471012203440991870f5e1ea40a18b2b009e01e43c48b8f0ab6316411e8ca51c72062c5df478981162b6434f80a68287191c4bb8b630b8616e42d885bf1cce099c0a1930b1719050e01a8cdf01360f041e7855b00ba31647b0866700b6341c90d81431a6e2fc439e8be08d6b18d400087b10d361b5c691463580021ec422586350d9a1a6c3688d128d371d4c3a68d248cc70c4c59b466180021ec4234809b098a2b1a31ac7530ea2191c315864701361d4c3a686ad0d9a18d44bb8b5f09c61a0c56346358daa31f2225c0010f621d4c3a6844b197a191c31a86ad198118d62258cbd000232d43a9874f0d9a4c6c662444b800232d43d886dd18d20abc36b8cc0855f1d4c3a6864d051a1ad20dbc2af14a105c601a813d80ba131404040e1851605c204fc1170181011e014844a80032314023846901361d443a680010996027c65e8b23009e04f43288d2f180e2edc38a80e1032614e419781ad0f26327468f823d0f8a314209ec047013e32f40008b23118a026c68d85370f5a2024407918722760dcc9348d1f17d21f14628823d0e76327204fc001013e2c4c1208253188231a45228c5b198a1b2c660409f813e011c00087510e9a06dc09e861b8ca234bc1b1c32f180e1c5209ec047118a000423484cb013e06dc3a885b10b7e15341b186990c9a316c7ba813d125208ec58386350da62caa09ec74d0e9e094c5d080e103260eac09e87e486c723142df85b10a9a011c00084690996196c04f81b701360d8c30d8b2f04a6321230dc59d0e9a14dc569861b0db22c2a30dc63304a61eb434d88090e761e243728c888b3b2c9c1298c7c86c7231432d800106c6349c59387ad0f6e20221b1c8c50b7e16c42a68047000211a4265809f036e0d8c2ce8989165d167604d85c30b621d3429b8ad30d3e1a745168a5715910d8e5228363088f4b7459543638d96291439d88a8836f2ed45878c5b048227cc61e86cb148a329204fc65b008e231423480010996026c2e185b10706095411f8251176a2c4c583892918b6027c3288d2f12ee301c57d850d15ea14e42738ac8813f2c4c1c18b2f0a6e276c57f87c50e8d00064628047013600d40008d2f22f61ed418981b7013e0d8c5d2823f04a22e745d08c5b06a22eec3658bbe813f026c02388c5006a0004697917b0f6a0c4c0db8c8d013e08fc1288c4118d20d443658cc486c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c58b40218002330c1e083cf067a047c9568085004201cc0839159010a095400092ad0cf204de11f8b06820f0f041e7833d023e02140398b0f22b2021e33c8241187900860008cc307820f3c19e811f0042021429992ad0caa026c97f86690cd6021c5878c91194232646528cad0d160dcc40b8ca90c6e1b9442a4087879e0f24335866f06f2021c2dc85bf0af22c1c5998b17163e0d2c2af8a98810f19bc33580df047a013c6268c61033a1e4a039cc9d16462e148ac404781ae31c2004c073008e00049568009010e19e409b80d7020d021e004808700e619fc1a88000826f315411f8ca08013021c00480010ca616c42df917b0279038630a8784810f0004329808700e61444212930d0ea61d448cf92ee815731b4644855f18e9021e2888001084a4c3403992ef0a220004212930d00e64c240008653255a19c42888425261a01cc33f8087015603846978f750e8d021e00086530012160495686710a221094986807319860c4c04d8137010d02ae00080090a22109498680730a7602ac09bd17b020f041c632823f1871041e11d8251187903865d0823b173902ae642823b18b9021e04386dd1909021e31886dd18da30e4644805b01071b9490d91b10df901ce004804700024ab466186530e0a16e41e485b10b7e0d8c03984c11a26336467f80cf01ae2d6c043917b1eea2f4468d8551176e14ec04186711a3e15e42af81c313d5020e0418c78810f002400080730982011c68980d718f2194c3a98751193a08dc628919f01071b5468b407380120d8c2888001255a330c02183610d8601cc2888087023e49d4041805d00c204e45e78bd7046e2f4a043c3c1079e1c4419e407380020d848a580090ca616fc8bd82ae8013011c000800900e6021c05592ff2622035c68940ab80024ab466e8cd901ae19bc63682391889021e03980010012011c0438cdd01ae05c2043c0ab0a22000404380010ca6477433f80e100e7000400480470ca62c9c58b80d700e502ae00480010ca602ac0838b1700e74bfc0394107815600240008107262231b41278c90820f041c055c009008e000432980d719ba328497f91dd25be344a004c04700024ab400480d7164e02ac65089f3047a344c3378c54815700042888087a61a021c212400988d2144400092ad1986194c2d885bf001219bc2668361176a0cbc09e400980024ab43298009161604dc36a8b230cd22caa004c0ab0dba1b54264800100124ab2055c00119861c740558c78801319a400440e18156330a039cb0b164647741614047860e01cc0708001255a011c33886750e0a1a641e983c102f60a8c1b18043066e0f241e982d30a220f042dc85b10e9e0f3c2df8b350af218541b38381124a24144af8959043a1c64630436793361e9421e90a9141d011e1838046866f00046618043079e16fc19b4363800212d48ab433780ba02448d7807f22a60d7c57980f4860f00040bd92ad0cfe0c1a0bdc0730a22000495686c302f6130433486cd165505ee28885b90b6218540bd8001198649ac288930d084a049436192ad078216e41e483cf010e13347a991590e5a1cac7b08f6900ba07a419b4351a2b2330a0bdc0010a224c342128cc30ca61d4c2e183d50b7216c40438d3522b101ce00092ad02f601cc183c6db0d9a31e43348c8080e70004288930d084a021c361817b255a194c3418073099a4774567417b80e61a64288867f02f6000432985c30b6216fc8a583610d86142c5da8861055f3dd494f417b8cfe01cc28880011986194c26691dd02f649ac055417b8b72000432985b10ea6170c1ea80730a2219fc2668d350d32330c285842522b2021e0008653008616c42df8086827b3dd42a840ab80e60f4c1ea83c9176a094c5dc40478dae1b3468b400984723142000c001008e4bfc0558c6d001214443d886db0d363372055c04700024bfc00485110f621d4c3a782af19ba1b3409e4047801200040238cd901561b5c66e40ab801214443d8869a808f011c0bd80aa858708ec583417b858605ec3a992f51a4505ee00485110f621d4c3a8864d055e4774315867302f50b0e36880088157011c00485110f621d4c1e987510792344c65e80cf0c9a0abc5ad91dd0c5631e42718c510ce6345c16a82ad1205011e00485110f621d4c3a885b10b7e02ac1618cbd1a2e1384339862b0ca2346c67f854d0a6e33fc28885b90b62185402342c38dae00220bdcc5904763202070c6d7164502ae3668008808f183456e40098002011c00480ab02f6038466c417b8c8e4bfc58b84c310920b0c67040ab801200040558cd90e8a00042c1916701bf3244337823d188902ae00492ff197a02ac06f8c9d047a314467f92ff16c20b045c4804923ba194468d8c9d0046026c0ce923f0f59037e05592ff001232f404d83071a3633fc3d68537101e44ec3a6874f08761e1430581990b4102ae00492ff18f201cc5da823902f63142004c0010156002465892f719890026055804706a2037c00486d90c5e000404d85b10e9a1d3c2df8b1719c231b401a8cd506c63244183843b133615343c28bdf16ea182c0c18e7917590d8e128823f06cd037e06f92f716550d46055804700020d441b18ce086cf31b45228c4486c7002400086d918da29141208c4486a3008c05580470012026c3a6874f06a20c1c97b8d330db2320421d8d070f0a) (ReplayFast.packedGroup 6 0x20aa406c001048a3092239d20718d9026e406823501361cec3a289430b7216fc2398c4d10224b6c3d88cd488e716e42df8497094612bc23988110f622c5a408c061010a068c60987f9257d11ce6228c4108e62c1a406c0011842250c0008497094612bc60a8c0d08e62c0a3e7c00104820934600409b8136250a3e0c001184a03861198c5081371d1404d87c101c231e23e0c09b01c24c4a3dbc4a9128503862dc85b10e9a1d3c07047b1a35a1f3a070c43b01c1026e04d8942848f091c3db409b8e8a1ec404d87c100c60184117880c8137026c94c87b0901b31446228493189120262d885bf25291fee39d857c8ff316e42df88150f9f15f424147c1800202346128943095230823d8c74500021ec412387ce8f6330941298b028f5f00043d887af18511ec6136826b16bd14d600083d307820a74195853481371d1400087b1184a026c3e087cf848a2c8a3e0c3d305be0f04000829d184a323c3dbc22f18a1026e3a287b1197a33c498287450f6200046128245164608bc628809b176e32f42d885bf19fe153c29c82ed14591ec600086dd0f9d1ebe1388b3e8f372cac3678b26855b1e442df85b10a9a0004600862f055a294a3c9c5bf0b621534516862f0f2308bc1228b068f13000461c8c0504662c2a396c5bf0b7215e463a80ab18e21244565471d800230b41368d228c7b1b9431e928310ce1e6c34f92568dfb017c2ab46c381da437c153c3b9215109be0218705054e09ba35ac20904ed1a2e8c0868a8d3700448f7468b957a2b0c2c489928ceb0f6c89046638a2e0d8c3ef46618bea1f7a32ec41b05e621e232bc6571e5a3cfc1278d748caf195c6d382451fad195e92482431b35160671b85810486091c1178fa08b0316041188c0e8ca316141b146378d3e20622edc3f30bb518d635088188c5f00046108c0d0a6e30c230dcc4d0462326229ac3d30a6903fe2ea852701fe2fda2cec245045e091c6c345839e1e3c8411c8d688b033e2411a8fd48ab716143074555a156488a29ac001053d139e1f9843c899314544a0428f8846055414744bd8e2221d2175c20905d63c82227c2e717e5075e1ff81d686e70fbc1b9444b88564a3a223c9390d3a21fc41184e8883f10ac4f043bf87ce438c3dc4373860a0e6419e43678bea457a1b1d1710c1d0d461799102866f17fc2bc432f848e08bc7de409f813e3f9a183c5ff0af50b0e20e8e32855f0e948d2420f884e4a3a0c9c5ab215106268d48499095e1294820417b8c0a171a0b8c48b092e36ca09ec02f089d04e62518dbe826f109c0f2410797ca47ca082c2371b45037e0e1818d0209027e80285651dbd026e0309278810f068c5d1408387d61a7c2e7875c808f011c041808709523bdc0ed8e56810f3bd40ed8e54810712442498ed0808f011c0ed8e5b1cb2125c72940479dfa3bcc24b8efa804313043228848803b0b9c7c140098086000463d841e80030004004801d004232540238533084a4c34638808304a233c2041c01d001200040238533084a4c346388021192a4ab433782371891011e00e8009004232546768001255a19546618313013616e41e483cf0b7e011c67892ff0cd619bc6688cfb0af20de495c89db0f2606245f1819d175e068458d4047803a00240108c9519da0004956809b008e34bc5d78195010633dc33986750ce2334495c879319f5020e004801d0042325404f8009003a000406b86cb19e9011e00e8009004232546768001255a330c189809b19f218c40418cf70d9609440238cf48043002400e8ced0002330c18992ad0ca6026c2d885bf065e3dd467c8551175e109429d930d18e20084678863101061b4c67b40838ce619d43388cd12572020c67d40218002330c19786531eea16c42df855106c21a0c956401d803a0004661802109f21c44212401d81be007404380011986008438286530ea60f4c3a883c10e22109427d82a304aa08fc583919f088d037e0008cc30b6216fc06f401d8002330c2d885bf003a037e25f83bf0109007604380011986008419792ad0ca6007406f92ff23ba04e206fcb1701be336200ec087020e00040108d2f255a026c09b8361084a12f427d8bb716462d6c0ca804f027a314433c8d1f06e6207c3d4801c827b08f459141378002330c3888020810f041c0008cc300420cbc69792ad01362e9409b8b0f010e064c64e92ff0cd619bc25e80df195a4aec1b085330f2504de08380011986008419792ad0caa010c04d84bf010a455c040836102ea324402f853316722f5a043c001198600841978087192212c43888360810f0084697800119860cbc5d28b0f020e064c329809b0ea61d440278087195a1e4c2998425048213e461e89f3233e1b2c652408780420004661832f010e4ab2083c001198600843888001198600841978c9906c212fc25e8b1f04aa33fa010c00119861c1401086531eea16c42df8551253a109452a83a70752083a010c001255a00841b084bf097a041c64e8b23026e2de2083c00100420d8425e84bf255a041c587823f160e04de33c8746820f00040108361097a4ab412a80870e8d008600092ad19860c4c04d8533004212fc25e84b1020e2c3c64e8c9919523244318804f0106021c65641078002008425e84bf255a041c33c813d04aa04da09ec001255a19e409ccb791645041e0008021097a0d42039cb33163e)) (q (ReplayFast.packedGroup 6 0x3f400080ab01c203f690392cc81c3125c00092070187092c60a40ab84963082051c0210136023e00080a3011e3022051c001049608fc600408f849608d461e4021813616e42df80e1011e02ac39f87390146030c3d792750afa398407e82ad12860d34248848b036e0084148434d99320c5c68542ad99ca0c5c64840fd8002308460a89430922122c0468c0d0043032401040c38136038404780ab0e7e1ce40518001079e0f0419d85b90b6216fc1568645006e348423285790aa249d407e8021069a2d940014021806e008400083d307820f246f38b65054a030a1a6c61b0b720f242df8579079e0de42d88615069903f62dc83c90b621cfc2df8645006e11942a892750e7234842bc83cf01460de400083c1067603f430a8b650006186c1a6c34d14d2298c2c58a66869b0d3461e92d519590d361188c61069a2f3a156c3cf01c2023c05587390792026c39f80a306f200041e0833b0ea616e42d8874d0e9e16fc2a6847314f22a2c5328411055a1a6432088c30d5e15e421e8a8514de1c641c58cac887b1e0c54385170bea00741798a3c855b16fc2d8854d00020f3c1e0833b0b861d3421e82ac88e718bc239861b0a6e32a41188c5c88e732341188c40887b2a2434e869f14fa2864286808523f602e4925805f03550ab60008ca1185208c462a40a380020f3c1e0833b07a6170c2dc83c90b621d342df866f191e2e6c0518687054a0dec32292750a9a14343d78835028633045af82ad1a0614dc69342ad9432272c0508a7c8287050c34f869d142d050e53f86a1143902ae070809b00020f042d8874d079e16fc0558b0f16062c7c39c873f16660cec5978317028619bc0518687164e19142a68b130a6e18f4544414380022c0c5878231160d02ae070809b000202ac6108943094a12646068d21182902ae05586450d0e19bc1248233187902ae12481431285023e070808f01550a4664a831719f106de6468317199102ae04d80ab0e7e16c42df81b70c8a15341488c75190a1fe45858c690a6e129453c429180020a445878243160506de3a8875310921ce43a68ce70c5619bc0db85350c1a2ec43cd8291800209141278c08836f0f4c1e4884905aa1d34055873f00021d4c1e0874f25a20a4435686af053a13f439681b7194a090c616429187a60f2416a800107820a7c14887f90f260ab438e4291942a0bb43c44143993232342528b0e815700041e083cf0155023e070809b00020f041e7808f01571cfc19d408f81360384055805f0e7e16c42df808f0c8a00dc23285570aa1023e1e483c1087a1ce402f874d0e7e1bf43a787850b7e16c42a68143011e11cc3d88291085e32623d8c42f195111ce2178c8c852314dc53c848b228610bc648408f8c1600046328c0518ea3214634819b005e023c118848b08e630e20a1c5bf0b6215341e483c1087a29bc317814318ea321429b8c6882870f241e0843d14d616e42df91430af229c42c38243193102ae3a6873f01361bf41e483c1087a16e42d8874f079e16fc0f2873906f615f43c28615052215343d880ab14ea29845358a7114de1c642c38d0e8157398405581428f6316fc2dc857d079e0f241bd8c6517a631d43d88c88828700041e983c102860bbc404829f143502ae2df873f0b62153400083d307821d3c055814310120a7c1778a11142a287c50c8d11142d20263a9874d0c821ab20a1c0010ea60f4c1e0874d0286202432084fd053a1aba404c3d30b860f242d8850d05d2325c47d42919bce14d4064829111c91bf639f87af00661ce437e873f079216e41e785bf06f615f473082470b7e16e42be83cf07920dec3fc83c1087a0004406880918422f2c60092c9085e463454a480d8b7e16e42be83cf07920dec64c8bd7187a4c3c65648098b7e16e42be83171a162fd462e8d3b085e0d242b18a948ff300046328c05062e3212396c72d18d91ec61a6856314cd1ebe00087af181230c418c8b988f5f465418b831b1749183632086ae852300043d78c05168e09cc63e42478cde2e6a070c001184a026c64e80e104922c8a09fc23118a10386042809b01c233c40008c25193a0f042dc83c90b620f3c09f819f06722edc8548cff0c2a0c543068a7b139a4c640e187bb16b6347c6478c5106f20d2c534413f8b72250c04d80e119e200046128c9d078216c41e79307197a33fc30a81ab0c1a379419d8d1b062e2462070c00107820f3c0708063048e04fc5ee8338848f018c0008c25193a0c5493b8bb6827f33fc1e085b10b7e091c0cf8bb7215204fc65e854f0a722a02123d2770355038666c8001184a32741e085b1079e16fc67f80e1033e0ce45db90a9062a04fc65e854f091614e453c413f976e000461283d3078200dc06488091a2613ec5ad82a5038609cc4dc40e199fe33640008c25193a0f042dc83c9079e16fc5f4857b0356250c2b080330916432c65e837718a237941a4833b1a360c5c533409b800216e42d885bf0e8a026c61280e1164604fc66c8085052233fc0d28be90af61d041d48bb70ac2346c2a8831b0a762a1209fc09b0e8a038459187b125ee091c21d82910ff204fa123c09b0e8a00046128c79240e091a3d8c5b90b7e0d0c33b9241052215f2070c001184a1d343a7880d18f210ec3c28cff0e76182c68f81991022336407085b90b7e1ec209fc3d3079204fa408c04f0932) (q (ReplayFast.packedGroup 6 0x17d40a58bbb06c623ea0a5c9230296244a1b1c5930bea0d8a5ddc5930a2a287a5dcc68911452ebe5d78bb7926a2ec60fe88a2871302b48a085af14f1052e1c4814a975f1ac4346836f2522112c305873b17063c9c0858019012243e43c2468d86de4a440ab857f0d1a479403485ad0032024453c43638cc214541b146b18d62109c9478ba9917e2e8e0fc88a28d6322fc3588ba183f624d2358d2a30d120b0c063877b174207e4456889d0d6222625d0c8b3116e2324358c21d056b0b9c35d82b50cc103ae0758de11422188c3584b9d802a00340974b7180662dc21dbc427076d0fe60598018853317bc08b870b07520fe414c81d6822714ac08946ed8dda4ad25ccc6a90d4a18aa5c9c42704b20fec1b7819315be2bdc1af8beb217d064e0a6810b032526663118998971f1784308851b159d2cfe02f817286a30bcc12c83f106a20a743268f75167d177618185dc971b0ee459a436f87f60dba5c4c3ab101521468eb885094c3198487b87b88f2b02b453042af85e60aba30ec7950c391f5e3eb87b8970f330c286428984fa0a241eb4b858d8a1dd25c0c11703552dfe08a80b325092b0e2f28ac296f3178428d909c90e321c43c68ec496eb0fdc5a54b6386162bda5b0caf718ed2d7e88e8721237202bc0af8ade86bb0c141ae4b5b8bea484a5aad235044a01ac96b4b51884e48ac37e4b4b8bca3ae4854803915111fbe34f87ee9513108c54480911e292d1e922847321f12d0e10e838b05ca3e2250ec2111c62287259fccc30aa5044e0898c6e96730bcc1d391a4966f19dc242916d00d20af2597c72b0e4a18aa3b2c6a90ec91ebe0ab87ae95e710743038af305852c2e0ac8b1a83d3181c95281e8960701a48cc8f2689ff0ffc58584ff1606075a595c07b21f22c6e05780b500312c5e0e983b9251d2c4e1c283be961701046f290ed14212c0e4ec8a1095eb181c161841d21f24914579c47303c914be0ab81170c350446297816102223072530c35f14c12bae08c81d31c4e265c1dd80af16ae0d7c00c83b916e6078256fc42715ee078232cc3f3083a1962530c41d14c24b6256ed21721f2491423992fa95a713543154ad1a24a006422e854e959f00842e34acb88fa11fc30f800d08c52b262318f5e958f19dc1a14ac387f61f3405690a901661ba2287c00d0a1d2af628e8846957747942bd872b06852a662f2861490471784895432f865e208a54acaf703d12a2e27791d310792a26301815f03c92a1e1ee92268d8706e436185c68cbf0ffc32f4145941e0512542c5630abe3b9a53fc25f228129f653e8da304663cea53ec231047a35c253dcf1704923e7a53cc3fb03a929d612c82dc94e30f0c877486d847a3e3211bcda1046e360241fc83f10d929be7738eef0abe3ba2535c04322f129a649988bd03da2352533c7390b01298e3a28bf294c316ac0f24a57846e090c6b24a538e863cc2528c415218d29162f291e8947b473c79e833e946349b45188fc504663762518c24d046a3622516c04712850ade12b82b6943f173c7bb87b8943b1c1401f855286e3479c8ea436b86e20dac1eb43478032097c8d5834704511e1e2598de480a3039402887868327064c0f246b18c521ac250dc31b027928663298f74942f12c41a14a1580ba2b822ebc03700c612d4040453f8bae040429f4a1187fe472a507c011001a05ba494c39d125127ce0dd8b9282e312640b849eb893a4aaa4efc3891a091dae000876a8ff30e8c3fc47b18bd21ec2346c6070d1918f6008863c93b718fc92b402b863600aa219c6a70865273625c92c69397000460049b9800230a24cec0011829266e0008b02932700046124989800230824a0c001180921a65e68aea8f47209c3d1474b884221a21f1c3e30e9524a62108c5691e70fdc7c9481d80022072462c00113390c3618686f291532cd44cb487f88520f5a2c1c3031e8109162c1822f048a35f218ec38506060c7243acd81046a36fa433c3a319b5219611a8b0682970c0c0a548618b9e2e1a42ac2b11e5d20d62fa876e83af17bc0eb482b8e7e1602414c5cf2401208e6f18f16903f3cfc7eb826b1c19205e11e8f0c902b160c6c782331f11204e74d8eb7062e39da3f8cf8f046a3fd20c6c18d031e06640cd8d4a831b1fc46d1818d1a9d1fc60cb818b1d2d05de3f8817702fe062c73241778fe2353c0bb8d5c8fe3063c0cc81831a910ece0cb817f1dd109e643f88830fe21e8413c83b3086120361e090a8901317847c347c7826a0d623dfc7bf0f8e3d623fcc15d248d1ec638490bc8f5f181468c479b8a36211a3ccc51712851e4e94388ed0d3a23da396c1711b591c76182839b06791bf62138f14883f182420f46e9884e1832317c3f30bca3ae431790a88cb342fc5e686588d1b14bc0b0857c8c7b005c00a91768c5f49ec23987988c370ea40d5460d8c063c5472081e48aaf180436345358cd21a3497886690d1a1b04320868d0d5a18343bd877905fa0b2497d90ad141d11ce04880391c8110f685f83b903a90ede2f1860307fe42a475c92b11e2a07940488e4086f3096443c83b9053d0d36034847e855b1a34339862a852b1ba42a38714852317fc1db41b780760a5419a925081fb120431284da81c3149c061c5d517ed02ae01b8460814700040618c90813700042ac855f0ac230d49768bca8043250c04d80210146) (ReplayFast.packedGroup 6 0x16342fa83a10a2a183a1d0c84b2166152c46883a1101619845e149a783f222fa221c2f31ed5039e07384428d6b0bb435a497d8a962a424bac5f315d90b0e45182c30ef607f449a42c397e22efc161836303f2052c305851f117e4ac435987930f0a0fcc6438dcb03324212486cc8f12e9110622090568fff0bb41048f2c8cb3082471a459388424682161cbb70ef6164c32c82c3120519662c989548587164c5db8a610586031c2fa8c8504ae275c1718a508b271ffc48687ff176e2f0c4be86070a2a052c2fa8c9511c62bd432c890b120e164c27647ff8ffe26a42fa87ff0296327c44b47ff976e269c3ff89b315ea052c4b68c7511f2136451d49b38bea2bd40a587930a2a00723ffc9b3136913ae2e688250ffe13aa4dac1f3141526ce4d981f30296237c4da88ca934f2edc4d389b38efe2eda4d3c9b3135217d44d3897107da43324d9c77f1365327e28a8634936707e44d992a3116e052c45888c9118e103435d82e316b526d628a86bb147526ce0f981f9136a26cc28a869d0bea007264ac1f91165324604e9284991f07cc46b4c2d843a3f0260ec8ef09da2572510c69d0d422882050c8c9014223e214ec3fb05392e9e8d58c1c828b068c0a246db8db630b25c0c333174d16261d28b80856f0b8c15b40ff8b1203fa4fdc40913f50f7602e884e852b193c14a427987ba09e200ec41500391e8e0dc87a29913101c205890c990b052c4764c7d83fa07d44ba461d8a2a2aa2222c69d1a71110e22284430c3931ee95281e4930b26141c2898094770fac171813294271a7451d49d792aa1aec48144d9920a1aec4af426392961a8c477421989b2098a01fc219007e00ec0eb46f1a2c2275c509417b8de205ea3f8c7f1011931e6173890c85770d5c15d4c758a2a255214eca5501720a723f8d20b0fe131c618b8e9482f71d3c0bd4c698b564832632c23f1f1d318601b80330a9d317602f80631f95316e27d82a0865f0cbc7948f91046a3ffa62bcd971fa608f47c84c259fa63ffc11f8f9083d706c40f584ca94fb131462b84cc94f7309453e8a7a98b3316462d8c2518ba08c46bf85371b1531766bb85371ad5316e124823d1e3a3c5c29b8f1098b336a462c8a7d0466367a62ccfa51f3e14dc7cc4c57806e47c2628c08d18a2092c62ac2311f75314681582351f39313681482311f7131264538578988b1a9c6024c418b5616dc28642878c3e0a1a61ec5c10de130e63a386230c4e1a1a5cfc25917fa020401a8b9e986b2dbc2bc4c31a37e30b484586d3211d30b636786d9211930ae76782a0985334f469f4bff97fe073a612ca7d1b0908ee6ca8d8304763722611c739099504160828d8497a7018c2bd429d853a30847ba49d989962f4c4ec829e98430a8c326829c8de316fc37883d6983b00641fc91408713096c1c4427d80020fc413e8e2a93af0f9c1f289d6982b12bc2518dae8ec714a43b14c0f8c0e055c54a4c0d95262a3c2208a8c9813131401b84cc980b0fd486d4c018cee19ac2664bf98a5215e4036920493f7102c20289fa97ef17442e589e48e5715f42bc815b24dd1bce71e872b0de52aee0ab860715752fd601b8f6e8ecb06f4615470787720a7207dc3fd0e0e1d92066c0cd1182229407d891697e314544a54bef9f720d24814487f8e9e096443f4bed87220e2c4874beb8e2a1d1a5f2c15b02a20fe487c4b2f8e562cba5f1c3110c4e08aa5f0c6bb12092f7e8fe92070ff12f7649b893d0f722442355c6ab0fb91e3e2d6878e8d57428c5a746a78d561a9c3154bdb8b9e172c4b14b87a0762e1a5e9ccdf1986132a283c521057f141c15f850a867b1ccc39d833c974f00045d34bcb8816105490c4b998d061a143154b2f8e4a1ccc5a34a95884e2a52296c52d0af9284607e85c690f30f9c3ad46f38a521c04597845b22091aa69038d2d10f11a9650886a90d4a2cbc379862a968f2e645084aab973a483c09746f38a5a1bca536c15b17950fe605683f889932ab455587b914d9111e1e28bcd23550d8e3038427217e07940b08af686a342e43dc8ab08297052c5e981ff83de22fa0a5cb471772052c8568b4714c207fc88a8515167213243bd91e310161d043bf889511be0d8c1f388d90a5217ac1a8854d013a10fc2234b4783fe2e245a34bd38296235a5e8c01908ee1cec5d74bcf83ea24d25e5c15100312f26056829c978723340f9889883ff052c0ff8bbf91ae2ee60f988a294c322840f988d48993226c0f988ce86c707cc2c98a1f11bd07fe5a38b7f03fe2d1c19390ad0ef61dfc2648965120e0d8c4b144c982962d1c3bd877f23c60eac85684c91206242c47d85150f722efc44044c9968e0eac5dd814b064e1dec3bf8a6123c62dfc8568bc3177e2ee42644bc3911e2204919896d0f7224725dfcbbb168e2dfc0a588252176250c5dccbb9015a2eba5ddc151021606aa5dccb7f250a29e408585af175e096c9624a6191b2233446788e114c2237a5d7c01909ca49825a3c14b126a1ac60fa88d683ff045c0ff921d015a00640ad861a829706ec30392a30d620fec856814b084e096485f81e501a62d1c95280b31792073c53c803f0b620a941eb8ecd1bc1052e3588baf02961dec4af414b95ea25745dc8607083a42b432c8af5222e4a8c0a583a709ce0b7c482894b082a1aec5ad414b8296241c1b1c94d122e0f9c86186608297)))) (q (q (ReplayFast.packedGroup 6 0x241409381790c690b8e59481ce82f31dec17181791b4a1dfc4b388ab114a2f6c2c2881890a31c8c44e481982f217cc5ca8889111e42e441280830c1e225c28a90ad14c118d6171910d05c631f44b942e3a22a1dec09d877f03e605e446f90ad05c5104e311861f0e610e8634886ae8533268c3cc41a78bde0e8200ec9590532241409388510c6a07bc20984dd0586052c3bd81a705b6487404e814b09ba1e4c2fb85151032095c00e88f8903323dc40c896c834f22c40d388c88c6b052c3bd851523c6232c31a88e090a32414428899103de26c445e82db12a526c641381fe92a7254c45e8c8514a2095a4c8cbb910a3049c46b46e18dc2020a171c8cb223a027412bc25705c62144041427d84fa264214cc299024e28240fa8ab2853324140938935136e07d414c8a0305d2182c0a582fb0a3e1acc3c98ff685330ba414c81fb1361280e28a8a0285330b0c3bb86c70c160a6417d851f17e213647fc4af383de2752500d18f0e8d26de88a88272289176e2e780830a2e3dda20cd0cf0b62045c0dc83a507de106418285db05120a6a4c0c10d03611d7e17789b6824f241409389148a5f06ec1b783fb032616945e68c3b088e0aec0e783d70eea38fc6f043b586be0e6615a81ae86b747245ce8bbc856b2eac96b42b38b0221645f3427580ce4a2a12ecb3726061dd2093c1270ef61d7a0d3c2e30a5d049e13a8399034e1d7c4af898104ba2d5420e868912b243cc16f83a90c161b1c35d8a010b0a0acc08f8b7d024e2d644bb8bf10a3e386c0e18eaa8567198444687f30d7610542f98927043a1c6415a82b3018e0ed496b813506b52806616892493031dfc3308889217223bc1f4895c92e316144ab486198021cc23afc27512691c2e5f78efa834f1c2c0d388be824f0e9420e811f0e220f34864886b024e2f3404041a7874a433c4138117243a069c2d58c7f18211c2e4ea8117108616ac1fb83a9034e2d041e18c2687332e8c13a89350efe24d420e83a7073222b420a897109ce0b7c45586bb0cc22d6c44488a1217242b4041889687330fbc0fc895f117e259c3af8a3912b20e6426c89250e16255a419c75f05850e6620e839917aa4a2a3afc5ed25b22bcc0ea42658b86099236fc1f9130114be2fa86bb0d421b7a12dc25b247509d613a8bb10a5e2452391c7190a9620cc1e8452f85b6484213ac905176209d448a81fb0752069c45f427584ea245220fd217029a4bec22586090e9e06ec2f68aeb083e0a3e04c85c70a62189c3148723170909d65d8842d075209d49088827243a433c8b285ab166a487404e8827078610ac3de896d11f245f44aa86f50ebd09d65d883a903f60a3c29789592422045c90e90cf013a16ac2d28275219e16ac2d2895912ba249450088ee84eb43744a9913d11da248c12b854b1112442c85c827516ce2182297c52f117d0a3e0fd8827117d09761fa83a90376108c182828f16d2097442241a7822e487442180b3015a16ac1af81e3197e069a647c1fd1135322e745831506323cb4928900c8bfb17f40a0871906b52b462f38ad0985330a411c82531bf9216e916861f10b5321e1208e2c983b053c6804ad787ce1be42ea8ad70a4e161c8ba4ad78df22b5a569c50922b6116c5694c15983a30546bb4b9197862e4263dc3bb25cd307e1dd80f4983b307411a824d1b1530767e382331bb9305678e82411efd2ffe5ff8c15049608c47e24c159ef608fc78d4bffa06a3cfc11a8fa2977f2efc5ff823f04aa36225ffcfc5047a37625e1cbc3182a26a25e1c49d095212ac6d94bbfa06a369c1208fa2976f37248b184971b752e469018dc696d701042314b399ba642541208fbe8e171c2c4198e70949b0bc41738a4c95eb01ac0d7470b8bf21c2a185c30b021e424a442c3a3249d20b6293882c84c309844424aed835e45b43a34079890e01e21d0c305074100fe1ff85ef237a00fa55dcabb252120062118b6a8ceb200433a48058816201256dc303070a3d0256cc157035d2b561828c8a94a3027490e41098a260422086c10d0236006251dc0f71ea9282e87b87de841b083400c4a019782468a4eec60718f5275e1de825f14011ad635a847c936b0bbc44b49a9a09a420c2528dc88d6b0d3435a472da366062439646b58ce6481c16b44458bb211120fcc27d03f21dec09d44438d3e020c8eb86b4827709f456d827d027607e60fe893282771dfc13e81fd126609f42fa82c3088607e456a89230a96277c09d87191116244c3cf896717222532221c27d15b209f40fc83f30bea173c4d4858d136a2fc4307884d2172020c22188ec936b16342e785f512061f7c4d9c88f104a2fc430749a985862b520fcc1f913b920b62a5813b1059269e5c088fd84be0062385c13b0e322e422e6c6f91a6109f60fe89350ef607f413e459384be164a1d0c70b073a307a13ec93512be269c3bf82c312b209f42c685f50a2a307213ec2c312b216342fa85cd074214543078b3904f923462a5882d8e3244ba13ec96707e606e4425884d216620b42a584ed1d960e641828bff04fa03dc19d86f52502198448343a1858625641d0858d07e617d42e6860b0a2a183c46882f31016147c3a28ff32106321c1298dc691a3212c85988d10cc2242a468c84d2172212c85986611a1a23ea276c66111f90e860f9858d0bea237c1d088cb0a2a13b21d0c5cd03e6) (ReplayFast.packedGroup 6 0x37348359087093222ea269c00f001a047422e923921ae148401889fe889700fc305834f067d107e637808087a3109c0dd814d06be2bdc3758a02867f00fc1a2855905860cfc1e88adf021e14ac94f43d1884e05340d08af7253e16d485f433f807e0b0c19f8adf021e06a219fc03f0586109c1a28153029a0d7c57b825f15390b0e08e845d0aa5051e1c38146856f14a455d42778b16198a13ac3db067d00fe15b8277007e2b7405f82751662445c3bd8963129a2a6c55883e7080a0e1447886a305de435215bc275003a2a0213ac277007e1dec598827515ba049c49a890512ba23bc15b892484eb09dc01f844b12b216142f985cb017e485c09a92fb15ba1dec5f8860f109620c41e887170eea0b245f8860b0a3e1acc2c285f306e624d43c98a1f1fee0bbc47b40bf81d6107a01fc95712be00fc05f82c304ea256413b9291251e0ee44fc85ad25461a245e581270bea479438b876d111242e41b3c7b912b90b0e13b803f0cbe4a444ac929712be16142fa85cb1366076205fc95f017e083c4ac82758a4e16141b9895d0f72030c43b80f72166152c49283a31bf102fe13b803f003a02fa01fc2770bda03ac01f9291251e34741dc81d516360174034815704e900fe01f827712b2149c2c280eb024e0d9c07b82c286cf03ac71385ed223642a405783b906be07845b98bbc807f09dc713895f248a43e408580af16360d7c01f8959252201740348275a3322b6201fc03f03271dfc49a403f81d6049c1ed840b085a161471390f9015e0d7c922810b1636007401f85f50b9644d417d833f0326223c44888250f42183c218879907062cac8d3419386ce13b438b83a304ea0df2075ce2701d605345b0835e81d7109c56f81e50216064c2da8c1e817f109c0dd874d248a4ac487c8dff07fe02fc12f80eb07ad13465818b1a863b0c74520427784ee0d7645f81fb05c31dec49a427792ae22fc13b889309a21a244ac85f305c21dfc5f8835d06e5134617081fb003a058c4748911126617d478f87d3109a187430743ef8d1225621d8c01d13910cfe1c2880484ef2fdc45f81fb04ee0cfc3bd8936867f22fc13b81fb089625642c2801d0ef60cfa1b9c01d12290cfe4ac8527122204040618777127909de45f827712ae0b860fd858512b21a2449a42c38186257213bc957117e0b8400e81fb126a0cfc288868912b2149c20e895d04ee055416186991a5221f441789150df214fa19fc68912b200742f9860f109a42e419f835d943e257219fc91b07d22392170c8bf0efe2e82070c58501c10ade170880284fb161450f41b5856e26fa08dc3db148e27a408d81b524ca22420dac6611389046e172875e82230e1c1ac4109914a07cc46c401d8212007408881f9114504468a48967062605e488a860b0f4605c408883b10be2182400a80d52516256456f813502361a2c4c6893f123e20b449b411b83fa229442888ac803b007408d88d7104e487486785ab07520c4c093842704fa42fa08dc3a902120c4c8a28127161a06d440c92fb2462046c19f8035130106d60848313228a049c213928f14a2058c4ac83a9036a152c38c888b0f3e0d741e8813503c2034c06a8a0886bb24dc0fd88c0858707944b98990836b247c0fd88b682c723240fd893e82131dec189810902f206d41f782c310660dcc4ac896702c6228c2c6895f12ae20b44924163874e06ec20d83ef060a314c494863d02c50b0e0848ba8836b042400e890c82130c4c1d28109036a1074093928f21e60d743bd827684fb47e44c0427791de256404188772166081e4af81d98a9624920dac01d11ad04263bf895c803b00745e740e78282149c3a485f7036a145434e860f09d616a4425884d1102134c26890b51062208449c918903ba0f442b3810909d20ebc37b87970e360154073401d8ef62f3c0f9801d114504ce16186d90ab6256200ec1ff03b20c4c099801d034f15642c4413383fe045c9428827034e1e4c04e86b3219e16ac2d683a707de076420d91a50e3a162461382df0362186c1e591f906e20b7435c8133082e488c444910b04fa09dc103833f0e7e2ffa13ec8f716b63212099c96d11f231d44aa83eb0265069e3bb81f503e607643bf8953136e0b6c4b3898b132a0b0c4c781a704fa260c391c1410e45254e3bf81f515e51c7608b83f703720c1421089530e3916261d48117250a209c64991cd15aa05cc2c44a13942628d25b3c5cf0ba2270a5acd1e7045619bc2664b41860a2fec2c9810c80cb01946334593837e164a594d21d104e4734649817295670bfc16a4a9d85fe311a547c58b22c5260606980d513012946182815507362fec94b80d3141304340d54a03a17e097c8e049a7955e152c547497589aa2e62479d1e7173619e42bf472da14e1b02176d19720c5062617882ed11d105c62f6840f11e504e68d9872d031205c409c43738bea25d20b1c3ef084e06ec182816306e60cec64d89a6936344dc7b34495892a41ba4d1c5ad218126460f081e523a22db24b9cb6d007a31a24a9cc53125123f62138c4b03c10a7612c829c9163463c54e48198e1e1c0c3998818914323f4623489d9df615948324635a55e18d416b46d98a2a2282369cb970db21b3c36990948db3426c36c90969033261c3ba463585a621743ce867301c507a612f923a8223109c08883b115ee31dc0f44179803a)) (q (ReplayFast.packedGroup 6 0x3b241208eba87cb494c68a416b80be05aa104c20911e10f8e8f08ec703a1073e1fd81b90516096c10b81cf0c4649fa0f0c47f1cf601a40f043d186be078a1d0c9bb0412271a1b9c14f10e50d3e4fa844513e10cfe5e58a4f081a2a5a18bc6bb14910c460ab81a8861f0f6c172914686171a741c290d4828f0c0c0a342eb87362d02144c5d521c1077e1ed81de82e3259c0b8426387e620ca12dc001051108b62ea85cc82f30c4c0bc41ff8162096a09dc175027507e60ba81f8836713dc545403f807e07bc0ff81b3064e22fa114c4e5218a00620ffc8ef12ae07fc116826304510af64aa87df1205098e0d983ab06e6098c4ac8bbb057a0fcc00e90a1129614541d58bbb057a182c32c426384c60382114c22912b90b3604e825711990af6713911d015e2eba131c0f71922110a0ffc1ff007f00fc46b422d84c60af4114801d007e06cc3bd8943059a172c8f1822d0f32287a116c03f03661dec8f1894305d6007416683f30756182c4b68517045a183c485884b216642842dd82090e2e023479d8523070e389c88e80af012e24b2166c2cd12350bae2ed88de857b06cc01f82290ef6250c15e82cda3c6176a15ec8df03de231a135d017206214f474b426586222832131c5911285019e0338b5884bb0eac0d7422d8bea198c4a1410182020382114c77f036507a68f38bf283bf101491241c98d3e2b8a0d9c935007e1ac208ec14f0615043e1c882ea81ab04c40de91d2812f0e8c8528421183a0062049cc8b1fad00fe04b877b012e10ac304803f012622a49534093812e00fc04981192462265c01e81de812700fc04b87af01262fc4305851f021e035401f80d3224a007408e8401012e10ac4ac825d036607a403e84e506be0bfc5ab830b061e0f2c35f8a2f0392261c22b855283d30354069912508561d3c0dd81b125422f6422c8457059a00643b889868367035401f80d3224a025c0d99231006e077e2a981c98e66333c3ba41b381aa00fc069912503621d145478930821f4bec04b4093812e1dec01f80970c1210ac08787af0125043e4cb80eb166903be5b791228127043c04b8093003a0474200921708561d3c0dd80ef1659043e04b8093166e047400e8401012e10ac304874f007e182c90b85e70376054c0a680ef021e314c1eb85bd04be44941af845d0aa61cd43248d150a0a00c43774093823a025c01f801d0c1606cc3ba840108561d3c0dd885b1c7e024c0da82bd1a3a2cc418841b582aa331a049c3d704ca024c68a41b3812e1dd401f8ccf058648c208ec777012d043e2f385c709ae2b4204bc09707de06cc01f809712b22c5c08789e3003a1bc43038157240a1c5c4af85f5251e100c4ae876d111242e4131875c821f00fc04b89590a52055c30381b3003a182c2f487090f62147c5f8854d023a043c3718c0f011a049c17d91351ff61fec18b8fd0836700fc04b89590bce06ec30381570a5215ec90286f30ea613542b6411b86060e141ac411186060e143e340c183f6244204bc03f0c16025c8cd83270f09025e04b8bf10c16147c953877f0d6603043c98a5d1c3102860508954812f00fc5758097252e046c2d285b70b6a0e7c0aa803f0bce182c3bf84d3035e13b48e8805d1a2a4af435786250221025e04b89248237025c45f81fb123e108c0aa803f0c160e8c26984ed226a0bec3c28709083d044617c82290d6d025e1a2803f003a182c0d983ab09a606d404b925105f22d544154097823606d409383e503661074580860b007e0eac269877f0ba20d142f381bb003a044496b81e5035606bc68e91d10b6a16e407b805d15a23454882809713324af480780c908a20c44357879907ae189404681e9045a10e40e4870b083e162c13588ea822306d4093830303661074580860b007e0eac269877f0236179c2ac801d026a054c1af834f1a120f040ef845110d615340cf85b525422cd42888d15201e0e8419f811118f10e868b68c22867f0c0c3a3867f067e1c641ac8f33062e404219fc96d0dc223e20efc3e50ba2179c0dd801d0c1614843cc9001011a07a419f81df0122141c6388ead038638721a7c1b505f10cfe85f85b5253e441407b845b039202741d041e98fa21f5485988830a9623bc1f4896c836b182c01f81b30756134c20e877f068a00742768153029a0d7c57b825f03d242fc04e85b50b7206d41e88439114106d620e803f023617441a285f30376007494f910501ee11443cc81b51a120f640e487d30faa2134441860f11de162c0418946836b10e40da41b3807e182c1a7833f0236049c0fd81b302c623a41f188fe883f15643058b0103ca07842da91d1220a345422884f90f320d3476e8ff30ac23f921d8ceff2112158483641b587ae2f8c679411b807e182c1d8841f138a046c20e877f07562c044f484d30a96222444690b90fe606d485f85b509d24b5c37a835f253e067c22544e989d22d9c43c89c289d320a44f341b5818e06d2225c5e70c1642fc2da854d09d2116c1d0cd15074248ea08dc3450236275220fc03f068a1564305844b0756134c276841f09d513b656f810f0355107e2138153029a068457b90bf0b6a107a275c60b007e112c1d584d3084e0ec41a2801d035e05341af8af704be07a485f85b509d20f4421c88fc89d304d41818559003a4414371845109f61e6473d808d09d20c5c1ac88c889d3) (q (ReplayFast.packedGroup 6 0x1f34856836f015a00540ac90a5045206bc5b287391eca147447080471291027600e8405007e176434e844521aa21dc16f82ef216a42cc3fb88f50a9609645c9896b11ba10a40a081dd04360d5201dc217007604540eb403f8182497c01f891481072f043ad403f8626027401f87fd0c5e02fc041877901ce44d409381191496297c13a8a42810702fc01f809d0c5e1ff404186f90ef21ee443b887d21661fd409380f7063a28fc2a58a4e817f00fc04e862f0ffa156407080bf029a058c89a812702322ba413a8a9a82c7053405f8559013a020c01f80e10c5e1ff489a87b9100621dc8598b95153d053605f8559013a020c01f80e10c5e211c288814d024e046456085f904f9053601f809d017e156404180e10c5e180c2938127144603dc0618587029a208c552414d8d8e44d417d87550d662aa435184d92015052e94681e502770ee44fc41278bca180c7628b8d215102fe04e803f0626039a01fc01d14b2020c3aa809d007e10b43c280bf1662040600e840707ce254449582e90bb20c2a01fc01d01061d5404e81010f0a0c9c14d8127007e152c44490b915cd049e00e8aa3024e2a82080c01d0ef62ad2073c8470c5e180c1fd846f0f9a44a41b780ad01ce00540a983d109ca111c03481af0e8a0bf44ec40e7a15a1472070d217029a10ac97d874f0bca180c0dc8b3513c2265c1474083803a020c485877d1211020e04180c1013a1ff43be8779125a0ba413a896c81070274060862f0105027609d8101085a039c3aa831301c204640a387791d8a44a404e911f05f6052c4fb89ed04ea1a7c4f783a3023a06c41a786b30062322c13c414b82323b1404e877922520f9c47088cb0bf21fba0a3c01d11b904ee07080e702020304894842d05f644d408c8ec50ef21d542ac813b023a257c13a8924823b046408e8ec482770c4c3598793239a2cec6498e4903b63b8c0b983a3036200c4049411d87460472070c90512ae039c08087b901c2220a08ec11d161606aa080c1010f0624d2093c7b90bf2282a080c01d01ce0f9c49d890911ba0c9c2fd877b12c225ac37c85d51ea21f7a073c0ff14b6064c07f810111be1de44b686bb01ce488a080c01d12d103fe3be80c1803a256a041c77d156d00fe578801d803a07f4451801d03f622fc00e803f03ea020c5c988d68107020c093801d03f605bc06088b30cc2039e44880e18f420c3a060c01d0182322401f814b12b217cc89490ad23262fc426c8835111e20944b8860e81071ac400ec01d174600fc041890501fe038420e813b160205bc01f83ab003a052c4ac8193024e040430586bb0cc2222485c8d290f921a6437a80e7028e0b0c68a82e10769051e0a3892681cf03fc070801d03260704073413b920a05bc07080ff007e00740a589590326049c2f983ed03821aec33090cd028e039c49140e1803a00fc0a58959032603fc09381010be60fb42e881c10182182c0b188ff126e198486680e1111224cc49887d32172114469487c90d321bd41f28a3b10d503fe00e81ef11ad03862f9827681072e2449a401d917e03840c98083126a03040f988a3027642b400e8915018204ec88e809d215a098c4ac80ff03f2277c22188f105d6239a0fcc0c1088623e20f9c0c1114604ec0f990ad223a232c00e809d0886233a041c935032603840414179870e160a041c1790182020c20e8263024e25641f385f3114604ec2c68257160205bc0fc89050182105426c883483f3173c444888f217220943ae860f0d32144414c40838182020c09d81f3215a447416688ca810705e43aa80c11132020c0a590ad07de29840fc90cd07ce226a13eca250c6e292a073c39f007e20041e585a50b5616d494b8d1d186e055409383e706260fc42e7888921721d6c3ae86f50d3206ac0d78131056a153466182a481c322fc49a8193007e052c4ac912906de039c1ad812704fa03dc0708956853705541cf85a50b560e64883427d8f2a4a12073c9350536039c49a8193007e42b4894814b12b217cc0608c750a2a235415e894d0e46222449190b908321ee448940e7807e42b48948193029625642f985cf0182039c15e86511299039e01f9129126a064c0a589590be6030413e890501ce259446c89170d3a433435d841508323e0c1d789270bfa0aac3ec40e7832600fc894827d120a052c4ac85f30b9e1614307884b21661f7c0c9803f029625642c289350b9e0304470891d08324874073830484fb00fc0a589590be603041f3827d12ca4334483435b972600fa0c9c19312b90c16060892e82bf109c0af822321e22d8c1c042eb87e62d7a14dcb89007d098e344826284af10742f683f3223a4b64390835a83f307e406088ac82df03044af413387f60fe487540c182661d3c060801d04ae06ec304842b024e485c97d8713169a434c57b814b02de0ea440c8b44818304cc3bd80c105360bac01f8c8f02661dec48842eb8266049c8568b930dbd0a6e099877b0535030606088b4853724440fa88ce841b0fd41cd859305d60c1414d8bfb041904ce099835c84fb17cc13e42e183fe0244695413385c2095c0998bb084af1ac4170413388561824189874f007e2e4c297410985de23c2073c09d01cd020e01f8895007e22ac2e785f7112e020c12b8881013a209488e908102660422200c7190ad10fbe2f985f5135d0fa68a685631aaa) (ReplayFast.packedGroup 6 0xee01f89590d1a037401f895906de0fec1c48a6d0afe09ec3c790a900ca11dc23d806f00c600fc4ac8bdf215a14748f48083003a293417e80fb00761a1c5f9409584b20fec01f8959037210a45419197235e44e435e80cb059e04cc61087f90d5a17b40bd409382b601a42bf4083803a2464484893b020225a2032c11502162e9a023c5ef01f6005423d806f00ca29c402386a480cb17bc12c80fb0e9a0fec0dc885d22662d1c13282c71955011e37f876112f618aa01fc03f008e045c032841b104e433c15783a5250a16ac641803f008e019415781a680cb011c08b803f0752019490e8827219e16ac04184271905020e0328047075200fc38e81170ab22ca40d54065803a011c08b8a55007e2e4c03283a90e3a497c49d88dd12a224ac1f085d90282024c4b580830dea1ef4180838b06b1024e00e804724be00fc49d871d1256019408b8a5512a20f841fb81b910fe0c041c5809c80cb0074032804724be2bba032c2db008f24540608783008e03043bc85e5007e1df403280eb215a024c08c8997012a1bd43a081ab026a02fc063811b1249031e0608779008e1df401f806501d642b404981d307b2265c2f28119012a1bd43a081ab0362017c58d852b078206e42a785010be202fc0db91af0ab213ec0018113026a1cfc3998ab715220c0c38c854b01060d6444585a3062a250c3cf85690ad6125c75a40bf957227ec4b68a9f070a1d6447c4095a53e154c2da84fb0c29024e0608065215a1df4023877902b2024c01f80eb124a0c0c1c28f4111ad024e0608779008e1df403290ad02b22adc548854b06a22222032c0470182179401f80650e8202544eb82ff012604640e989970aa60ee4649803d2386311a049c0c10bca02541f1877d008e1de404980bf0816031a05fc0c10ef2011c3be816e81270bfc08786b301262b1204ac0c10efa011c3bc803f158644a405f8094818f19d42a582f101c102fe08e89fb0cea076204ac0c10bca0fec85480f722521df40238779018e2ae2032c0c10efa011c3bc8559012a019455e817910e205cc093814d017e03dc3c98162817f02fc762416382c60e1413a82890211058e4938ad71241049e359812702c621dc859854b134e30345468a931442161c82b41278d662a9c0e58aad157e049c22041798232265c05fcc93017d05ce06080950efa011c3bc8159927e043e0bc896c817f3b140d591cd02e5019606085e5007e02544eb877d008e1de4087816f05fe02fc205806500f6056435c819305ae04ec16a41938456091c313861f0cf22faa032c03f036206bc08a810b0326102c2ac815902e61ae403241c18c062d4205fc0c1012a179405f419395ee1bf20bcc92f12ca23e41c284050df21d620b7cab9023b2adc4be90f702c5043e0e9899724720ee464991c315390256060877d008e1de42f2803f15860fec2379129215203dc08e806100ba02544fd80c702b21ae416b82df021d058e68684c8823b030489485e507f642a407b846f007e2b0c3be80470ef206bc04a89fb02c60b7c08e416393f6019435c895f02b317e433a876e812b030401f8ac3008e1de404a414d925a2b6c46f4127954e161c55f411d818e043e13a80e1925a249c5f683be818f24bc5f6896d0512259204acab9123e05e4469409394522abc34e87fe808f00fc060877d008e17e404a8997074604640d8803103a60f6408e85e52252275c21087fd143a0bfc64b86b9018e102c3b788910f42102c17f86b30f2605bc08780930aaa10bc2ec8a8711d9031e359879303250256060877d07461ff42f2803f0ab206e404a90ad1c4e031c17f80e1232e2d940d881af02b211cc89c90f50042058a070c3a30ef2049c0e0814d077a3ae2063c0c1012a389c85680470efa0e8c01f84210ffa1794411851b01c216dc800825f015e48ec75c80c707760bfc49a840b02de043c33a89570fae3b0a087c10f119505be08788f6812b03043be83a30ffa1de42f2803f012a05bc35989d707c60bfc0e08f8516ca075e3c9865683830e8c210812705a60b6442e879d1e161c543a38375035606bc08a808082df025402385f901821df41d1803f08420fec12c846f0442056485281af0e2e2e7c02e82df05ba1ae43b48889112242e43d08bdd07b6102c9314095808e17e406083a3007e10843bc85e50ab206e40b789d7012a3b1475c811502160eec1ec83c104520f8c17f81c113620e8c5fd87fd22720bfc114877d0d6610843c9819303ae18542da895d03ba07bc0f986850e8e1c5c8af888921721ee43ae85d9129907ce1d184210e96119c10c84c7059e067c1bb41ef8e4e0c320eec73f14f9075e30885c723ea0dec3d28656838310848a082d305b21a4c11186c0812b03042f2803f074605bc4eb877d008e10843fe87790ab206e48e68c93235e0f8c17f8c9705a618d435c885d012a1e748cf85310e2a1d4c2e386110381072e51386a11559070601f842105fe0b4c35985f90ab206e43c9819308161dbc44490b90382072c1b6836b0f7e0d9c10441c18362204c001831b062a40e20c9c2ff0ffe23a20b7c46f0f9a0dbc05680150451058e3088b8f256e47d461c8530829b389c58d8081021606c2093c421044249745fd40e19c4e208c11485b502160dca023c0c1008e17941d180bf8ef20f8c17f893f021e23e2023c3a3007e1ff43bc855908de))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c062825710b244d479783db0741095e1e283b904ad0f6e0f28427062e031474681c31c0d08be19787f10f6e0ce47d48fe1045e3d321eccf911f1a0d6c7c543d1a062406c1ad902482e7121c0b94163890e058a1e5c48708990efe243844882b3121c0ac414d890e05321dac48708e10ebe243846a874b121c236439f894a250a1cdc68112850e662538942872f128c4a1407580ea250a1cac4a112850e3e24f89428713163c4a1437b8b0e250a1bbc49b12850dce24c894286df124c4a1436d8922250a1b3c48f12850d76246894286b7122c4a143598912250a172c4af128509fe256894281cf2b0c073421b84360b920b8cf7d04fd048e00a81708227048c08942bd8cda0af219fca47067d0d5e2b886ec83b30f040ec41958c8a06521aac5e51d8a00cc42f4351a482338c041434f8c8a2daa19cc49d12850c9e3bc80c0863b1c3c500430fa40a14a4624430d8b2a250a185c8c103da24da182c91f03da22da181c7250a59027e04f85610abe3b9210dc21b1e02159484c43019db6027c2b18ff085ef1784150929d0a150b9677b906f0ac641f213bc5d50eae15020e3c1c718620b9413b42efa37647a2175c56f0aea0812172cc310da21b5c80542e38cf601bc2ff848485c306c40c688a285b717042de856d0ade0e020bfc17f0332060c6b1417f9e0605fc6ea40838106133c4a142cf8a26250a166c00122960d842778c3e857b12dc8b34165884e44dc14786b50686059205dd0bf03ca21a405d8473101902ee4d68a0f017501de03b89428577104c5a4422b899a08ac4a141398272250a094cb4d041902f605e8128856b30dc5b242af85fa2b0c17f42a986ca2aca14ccd8d0ac6355a043c395122100ee92f803a80cb021c14c861906ca01ac8d68b5904560aa403242ab83da231a154c5ff00a60dc214dc4632512118214cc1a3010a068c8d6861918124b02084c109126d05c600b83f702e247341714145923e24dc49e88b90bba2442043d2af0c32021c26681451285021e1b281a31966021a0a2c61906ca121c0a2822a84cb01fc042806309890976364864f0dce151c26a846284af416c080422585520b941128afc845708ac12e825704ca36f2147d137090109fe17b8f2a84c30b4c13082d684fb240450642799396250411c899a84ef401c366900881f703ec631427595923d7c020924282fb357c0be8d5082f714e40bd426d9c02070c742426984d2351c72282331c7509a61348d45046a350a134c24d190d09061208fb104663d6a120c24d04823c4a132c25d09263742131c08d0d2e3b046c1425d8456095c25484911b7d095e25684ab092908ae5db9163095e126483342298452066c0c08f02845340bc0c18eec80a716b40294221930a477c4bf421d950a409a10dc55f0ac23c2210ccfa5046a0502104c3b916ed07f62d7888683f71e3c8f441f98d3e0fac20282ef071a43520facb9b15ea08aa0f9c739164907be30f8c4e83bb44cc39641c994261a840e441d9879e000419c41d38c5e03020e7c19b1ba5072e0cd81991b55071e36d8c310daa1b7484f41b79e3208e46b941a787c243520cac4c12321064e0ca8178805714ec01587e102dd05ee2519101100d007600e881082f300743f24173803a16620b7c01d0b35058e00e859e82b300742cb414d803a1682093c01d1349046e08d811d024e08d477585612041051e125823f1e3905067e38f7f046240da09dc09b0ac2092c5eb413397d233fc2b08cd8824f3e6c2b08ed4823b40b411a8f9e82373cec2ae8f36822f024457241158bfe208a071c0e305b1044e3018f150fda1832087c397071e247a085c21d05ce3e52080c3b9038d03ee16f881f04da09c46f640eb8bca210a070c73d1e65031e0349302812f031c01f8959018217fc3bc8915012e024c05f882317be038204bc0c10bca00fc4ac91e90ef2011c07f8915018e17fc04e851d012e032c070c9fb05de255c58989248197221425c91fc818f03fc4ae40bf807e25649488157251e083c68e83b909a23ae2049c119169e14a40e9899718e602541dd80af0126068c91b8ad10e6e018c2bf409d807e2564948813b251d025e023803f12b206e45a781d3132e1f7422c83c122e60a5204ace270352446c0578a6c812717ac08c8529132e31843558bbb0356056c58d408397222f0c04189a909424152041c4ad238d019600e8acc808f00ec3c1803f12b200ec5c4886707562eec5bf83fb0372019421a81cf008e008404191070b5a16ac049815b17a60972049d1ab05760f5c15285790dd6230c3a34083977606e4056827f06ae020a023c03f12b200ec5c483ab17762dfc344804717a1019601d803f12b20eac5dd8b7f215a1a241fd84e7078a024c2918065015a0fe45368f270106097439c8063145a051a049c3ab17762dfc5e88093015a40ec134409396fe0fec5dd84e7175e0f145e44065a0b609a2023c0dd071100ee01f8959215a0dbc032803f12b200ec3948b2f0f0900ee01f8959007602540238784810729b400c8baf0afe06bc23d929a808f020c5f2924521f215fc13d810b07f2024c0234095807e256401d8083172609641b783fb0eee18142148a83187a1cac2be847714da02541c4408386de0fec397815d012e1e3c05681d4807700fc4ac803b165e1ca41b790ad0f0a01962f291e908de004c00a8bd10a39) (ReplayFast.packedGroup 6 0x45470f8e1706b6384a08ac1151c220d7470a411591b60e5c70740e1807e256201ec03d09f646d203ccb81026101be1ad8db8809f013c6ca83731fc9013e1b6887b1b25012e3b98184804704546b3804f1e42008c12a8f2a809325140b14023822a359c0248ebd00963ca40c387391e664bac00e8f2500de058c25988411e461ea4011807880df3ca408a8d6700923af40c387391e660074792804f1e42481c40b404f822a359c794804f05ca1d14795404f80923af408a8d67009e3c94794818701c204540278f2500923af4037840725d501be08a8d6700de39a40278f2500923af4794818702c620dc92a8149247901be08a8155009e3c9420381151ace3ca40aa8f2b05ca013c79280491d7a061c9758163106e210492a87a900dd05261a281e880df04546b38f291e560b94025818700f22fcc002806f23ce21bc1a292eb029105560278f251e5204546b380491d7a061c4a08c0302aa21ec1cf83eb011a3c8c3228787008213bc798894f08ca3c3429985490ae63ccc97586e50cca0d4c0b7883f0e3d05560278f25022a359c0248ebd1e52061c070c4b31e460fbc529404f822a359c0248ebd00963ca40c383730ac200740b18f33106e461c1da865b07f1012608a8d671e5201240ce804f1e41012608a8d6700923c9479483691e560074206404f822a359c0248f25009e3ca41d78f23073e0da479586191e1a199c07083b5103607140d040e180923c941b48f2b1e52157c07040499e5204546b381991e5204546b383af1e460e7c1b48f2b096e01b4011804907da01e2024cf29022a359c1d78f23073e0da479584b7011a10146f584e30cda01b40118941180601240268e2f1e1a28148ae82cb06d605c40608e6903fa0b8c30a9119039a228c0aa83be880b0ebc79183691e56101408a8d6700463ca41cf8079009201347178f0d08e6186417044059e5204546b383af1e460e7c1b48f2b096e01b41f6c7a72276058c2ac92a0875f0da479581151ace3ca41d78373114e3c921d7c3691e5604546b384b31e4a0ebc786823d1e42038408a8d671e52066400e43af86d23cac2598f25022a359c79481c50f8a0fb21b4c1151ace3ca433f8bf304aa1f140e28f211e6646b400e8f24838b04542028d66822b0714794841f038a05d408a8037259d07160e28115096a3c942608f2b0cb6000c7948163106e461c1d7411586d204546f54159812246bc1b180da822b00c40018159038a3ca40608959022a47a48f585e5022e0fc494692911146214c20e43f181821e0c51b43bf81821e0c53443699e46000c0ac808d038a3ca427180c112b2014c08a91e923d617944a68783117a14dc53489331e6207dc39991e51145068689d816282e314e40c780c7829a43fc1df400382b21564001808d038a031c0b884191e4105c60ac8559000602340e281a1018f3c9425d80c702e106861c18f290ac23af42af8f330f8a299a0acc1c51e52130c25c84bf1e563c9479181591e42064c73481a10ac20a0475e41a19e5207142618f2b02b23c8425f8f2309723c9432d823f1e1a064c734803325820a040ba8ebd02c601641f84159882a39a40e284b91e4a0da40d081c509723c941d5841502b239a20d0cf290ab215840d044158756228c0c78f2886d30eac4518f29083a071425c8f2506d20eac0acc4c31e56196c25f8f231e5200cc9608f0d00b60ed440d913b02b214cc29b84148343068475e441f83063af220ec18f1cd110661d58f290ab2158420c83699e52157c2b083691e6510667b48ebc882b3cc41988b70838b3ca40e28f2511b63cac20a87451e41105679481c51e4a236c795835b1e46191439c8f3306da023401b8d6f1e1a199c02d834b082a087c5b2884910aa38ba20acf29038a3c9446d8f2b06b63c8c39c8f330abe065429987e92276066c0b744138bfe30fa206c7391e65071694d81c5011a27347978f290cda3cac1cb8f2301921b2c79641c59e520ce43db8f23038a3caa203d22f17e510160cc8f2887f31cf479543f1967a0ed21f7c5370f5a43fc0a6436986d23af21f6c01d1e650fae172839f1e560d3c79143e783e2281a10eca6f043a407c2b29032843b158410e43e58f060302132c265010504a6210812887b715fc25c81fa85730f1415c810087570eac05041bd837e06f427243a187ea218a062c0370535028606288bf014228cc46b43178bfe304c25a80530af50c2e18588d885cf3a840e18e12854700dc23082578bbe1c320d1cf711eb60d6c7a6414387ea0a8a085cfe11fd20d6c7ff40e79fbe236c7ed40c58182068c0d28ec5006200fc0628959022a4b4c8cc40c58182069476280310076068c01f8c9312b202048cc84b91489028606081a30c064a340f283b90142497c2f280e7017e27e2050c0c10c06068c05081e5084e0bf40d180c10c06079421380c5075223ea062c0c503460304946860316ca208c8da80c10c06068c9468b6510461ff40f2842713560ea43be82570286243c359810a83930b9c47f40c58346030430181e5084e30dc94640a18346030430181e5084e4a3417e8317186e03040d1928d0c060794213877d0626485c5b28823018a46d412b90fb01421acc3c98be12015028635981c90142381218bc1a3242e24fc06083130346180c0f28427251a0ad406081a30c060794213928d034a208c03e91b505fa)) (q (ReplayFast.packedGroup 6 0x3360c5818f163d02f606085c307aa16fc2d88b8f1146066c05e818d0e82089c2a880cc844f2ecc0cc8afa817b228c00083d307aa16e42d8874d0b7e02f4096868f054a1e4c6818199164d066e06085b90f06170c1ea85bf114610d41e484b9097e089c0cd8ccb0066005c30689fc833716e42df8bb3175a066c5d2873b0af208045e3422781ee301c066422180c64c0a0c3c6dd033904e6167894a813f132c09c4099830e026404f41878336061a10cc7cd0181079e08d824b04623b620f0c1991311075e06083e501662b0c451893503a707c446b41cd933621945914187813235620c0c7310e8d042e0e6818102163f6a0b0c745020f041c01181611029041e122824f14ad04163a2810703020414127823906ce3e6a082c23706b604120c0c1cd02160e7c6c94161846209246bd404f809e365c4bc8fe6829736547f982e5009e338c7fa4147801a4b8a097c44304620f62091c2e51fd1027e04f8d5c82432c7c0cd8b0e8227067c651409983320eca048c0990122446204ec09d028e050207dc2e50f6e3652075cd991fea21ec7ff40db90f60db419c8dac81a740840ca9012817f02fc0698cef05ca2c62069c87b0f6e2c8205fc41f163902ee92f8096816b096435482d28167497c02340af81a628aa04fc1811b45027610c8f4280ef030492f88a300ee021e0f8893480ef235c01dc03b018101a6422838080bb027c180403b807602fc01d85ed236e00ec85680870246259c51c85ed00ee42a43908eb9015e18340b0805d037245cc28d84fb07860274946806902721d1439f88b0813b180c2e392a500da14c409c8745030d021e01d90ad03a617b403b90a90e423ae405786e9226a0bd40b08b4b00ba180c0dc83ad108e45cc28d84fb0d86171c58d812f0a522564043928d00da073422183890441021e0348227027101de01d90ad0c0617b41dc8bcd03ca01dc05a91b680ef180c1dc81e507ee0ffc0f383c1007642b42f681d30372446c07483c5108e146c1538077081e034c04c8449226a30fc0f789c103c101de01d83f722360ee430181e501d20f145e681e701b6211c28d90ad077a01740e9828f00ee0eb43bc82a91e1604e203bc03b0bda180c856805d07fe0ee40f283f7223603a41e288470a362f341de81e701b60a3c04e81d307c601dc043409d83de270409c408787720fdc30181e5179a044a03bc1a1010e03ec17888e88077074c03b80c10076179404e40778182052c153805d017603ac09083f71d72228c0e9807703ae02ca0a5c2a700ba02ec075812116ea0fdc75c85e503a601dc0eb814b13f21bf42d3846a854f074c15741d7a26a470c37e41618bca0f241e0860d215102ee03b80c1029601740e980bb226a0edc0b04087885e021a0b0c5e505be0f8c0b0874503ad05860b081d78d66075a0b0c3ad06ca1acc3c98a30817701dc060814b00ba17941f188a303a6058405d83ad06ca0bfc5f94161818201743a280ba82971794301814a817701dc23380b2816b179430180b5163613c454480e902c20a9c05d411381823b1407480c11d8a3ae41dc83c5077a180c2f2843d00ba01dc1f1846708b6089c0898aaa88b7030403b8467078a017457b822700ee0304233805d08b60a3c09c446783a60bfa22dc0c100ba01dc0e984cb186e0bfc45189b101664a8c1d6411381823ae41dc86030bca10f4762805d00ee074c08991270a52034c17a81e109964abc5f941e183c2039a1e2c83d0a8a044a113c7450166228a087c4ef0082152485840b388de065c0cd8d96815b211c060405d80ba017c140884f1d890176301928d03ca01741dc8bc480ef03042368ac3044e187c56181d305fa0fec5a590ad0076228c08787cd015a02cc2f290a90c1a0f14301845b0efa0a1c14f8f751a5e085c6c7917712ce01dc23c84670d06132a236c1d3158611ca113c3fb1696089c0e9803b05fa11b4238847385e20722238c1d300761f3430183fb0bca42a422d88a3169611ac237cd8f03323f4a236c10f114511ae0e983ad065a298a22dc3dd0502078a22cc5e12585115e534869d118e237c0f68ab6889b0ee47ab444b9f5e0d9c6c244498132024428644479b46405c1b3901e88873f347e7835b1fa51106220904b1b5e0dcc81e444188820e7c1b39064888336ec1ad8dc6839b07347f344398ada3d9221ac613159d10ae5b585490613187c184801309010c3e39c830e883f33ac13f8cfc82ef107c6e9412b825601b40bb441f92f241c220ec745035d1066838853b1d4d10567648d5f04663b62206d059208a0dcc6db4405880a103446d83771ba510366e082e520e1101e2ff91e706e20c1a202cdd9212a0dcc83c43f98e8a020a1f6c3eb1ba636d41cb8dd887d70fac82b82e520b90fae1cc839f21290efe1df8dc11ba60d6c6da43bf877e415c1b99042877f0e7c1b3907087630e5443d9056875f1ce42bc436990b2399c15d8e62868b421484588db20d10c26310845b09b50b2e0ae82798e5e1e3a093c783024d095613c87910f1107a62778548839b365c1b38fde82170dcc1ad8d9081cf042c073835d072e3f9a0e2c3b924b500a63198029079506864da889e833b0ec444e85630abe3bca0c3c3090e0622c20c2cdb7072e376a0b8c03116c905560aa8e4f1caa0d7472e415582aa39341cb8e5682ab0d6c46d8e5082930eac0188b52822b) (q (ReplayFast.packedGroup 6 0x41bc77b907b00ae0d2429b8163009220e4002910f07950f3e04084b909860eac1e783d5204208c41db8fb087ab12e41d583b704960f521e7c4b909860eac7ad8f37047e3c4c1dbc0cb11e5044e0cb818f03c214a462e8c61076e044c04042ef832e0bbc0f08c5d18250bbe01b83cf0ca60a9417743cf832a175c01b83ab079e3d6c79b83d90102018493843d98bae06541e78f5b097e019404686d71eb90f3e2eb843f07560f3c06983d9097e019480e86d720450f6621f85d70756034c01b808100c20f5611a8f9a879f06542eb803704960f540408061079d0f561258195032e175c03d84bf062e014c0ae8371079f08c47d840b18e0a109405883ce843f1e2c3f3821e84f745fc1a4834b1e09012e0cb85bd04f61a4c025857a852f1ce42bf4285852e1edc1424297852e0db419c9040852f0a5c8264013801e004c04043d387a60d6c1cb8ea487a73a8446d8e9c86df3a441ad8e92867f405c46d9012855740ac1cb9028852f0d6c83342858486236c1cb903c84af14e418541fb9f9e21b46c941bf831e095c05f800f1421069607481bf21d104c629483b680cb0a3c0f0806506de0d941f282ab0106067c0fd8733050a28dc0cf81a5032e00cc1b181e3147a34740984285851e0784032836f0556020c0298197033e15ec03182790606069409080e90d660f942d985b117160a5c142927f07ae0cfc2138225924a24d41128904867f0f941b28a3685bf31947fa42ab87ca014c1b2873923ca28da0a2cc590615019603283ab07ca0d945c18a3680cb06a40d8815702ba01941e983a903c20a3c87e80e91f0a192c1c181210b921a641b283e5064e1ab48ff8691067e0b7c17e82dd080605140d382aa867f0b5c0a2833f05e2069c4ae42ab8556237a1e9c3f903610dbe02090fc819b0dbc1e9836d01990f4e80a835b20390dbe80f902906b2405a121c243209640fc1b790548487090c832835d2105090e1ac838f20dd030612182510345024604880c0817702ec06043cf88b20302059c0b301810f2620380c0818b03140604317862e03021e2d24d01810ef61ed80c0860f0c1c060425784ae0302151c2a301810ede98080c08767104c06042e385c603021aac35501810bde17b80c0874744440604381a5f2030214dc29b01810d9652280c084eb09d406041fb83f603021a0cb7501810cee54c80c085df0bbc060405380a603020fec1fd018107060e080c0866f2b0c0604331971e030218ecb7901810c3e41180c08603202406042918522030217ac55701810b3e37e80c0855f1e6c06042a99ebe0302153d24301810a9694e80c0853f497c060428fa3d20302140ceb90181093e75f80c0848b1ff40604237a51a0302113cec5018107ae7b680c083c347ac06041dd94e603020ecd1d9018107568db80c08337476c0604199a23203020cbc5ff0181063e2ef80c0831b1804060418b8c0603020c2c7810181060e28d80c082ff1854060413f8c26030209dc611018104ce2f280c08243178c06040e98bc20302066c3392025028e0518fdf0732365a051c2e5072e364204ec67f0da60fb417286cb0309026e06085ff061d023e06085e10cd2268485386c480ef03042f0866903b901ce19b80c080d7063c0c58dd2807303042d885c307aa16fc5c7803900d601cc4fc80770f061d3c36382fb226a1364640407787921d4c1e987510e9e1f6c16982d90f3a467a01cc06b03ae03042d8806b2152075401c85c307aa16fc2dc8b8f0166228c00083d30e9a0f9417e829f0d1e01dc5b891c90e9e1b1c26c817e80e703043c180c1013601ac2dc83d50b8616fc2d88435011e02cc8548b8f00021d4c1e987510e9a0bf45cc8073053e2ed43478b708137023c0eb806a811f03042dc83d50b8616fc21a8b8f0e9a1acc3c989b91942092c1248d1309862c9a039c07700d701ac04780c10b720f542e185bf086a0eac1d181750ea61d445cc87410e7603042dc83d50b8616fc21a800100e612c48f3914d182a07341f787cf197901ce2dc85bf0af225640c18073049a1f3c04d899c811f030403585b907aa170c2df85b1086a2e3c3a98751011e2e6404e84b9097e301c2a6819f0e6615ec4ac81330242087204ec7510ea62e6400080a3013a302a051c1af0ea21d4c5cc80010e8e1f14605409d83d619ec380408f818201ac2dc83d50b8616fc21a8b8f00021d4c3a883cf1732023c0d7809d00da45b43a380a3063a477460540a38ea21d4c5cc80010e9a1c5430f8485110a479c605409d836206bc074809f03d6010419d8130811f03042dc83d50b8616fc21a87510ea62e643c1806b00020f2425c84bf019a1d1c051895923fa4a3c203808f013a33fc65e85370615028e09f80a302423262051c0a3011e1f1409d413f9326327409987c5027d03362dc85bf0e6615e44ac80cd030733fc66c855f1a3d03362dc85bf0af225640ba8001019a0a040908ba5193205e464641218146023c125809b81362622066c21d017b092c3df406b818216e41e480bd00d603340ec80330242214c0f2878313f9048600083cf0e220cea066c0c10b720f542e185bf0b6210d403584bf017a00041e78cb306820cc42a68c1a80d7228c0668227031a2c7c090818315fe01ac3a28b2280d703044cd85bf046a01ac583418d914607840cc819719321d141268cfe80d701ac1b2840722a9) (ReplayFast.packedGroup 6 0x19ac0f9825100de021408980e10e7e0f944ac82fd06f628dc0e082c312ad01be0378dc484071bec1a7820284a307cc337866b06e63edc11e8745204d07ce337866b1f8607cc6eb823d0e8a40ca101c74505c107ce3358085075640cc3378fc303e6067c5a9803504623de20f9c0850cd60eac3378fc306fa09ec492417b8cd605ec09c80e9040641dc4bc8dd7010a044c0f9422581c228da101c17b027203a4335833906da21ec8248dc5032a021414881f383aa067607083f082f719ac844906d06e60d6c6e79053032a2b84148895900be06720b7c1b1230505762208979072a40fa0a0c2e91199044e0028469032e03a418780130a5231841e2829100420572009c3e50025030e1e98eae8027004c5ef800508d203fc0a083070afe46642928739035603dc0b780b3005e054402b8937156e23a4061835b022505460a8902d06b640620b7c141000a11a48cc81ab006628dc5b29290828305040ab8a3682a311a41ae833e8283054402f819f06ca089c58d851c80270eac1f280ab01d2065c14784ef00421d9401b86c908ca06540a0815d0356004c00c8f2700c20c9c3ce816f195e02cc17f82b282df0d848e78af905ba0bf42c04113822600ba0aec19714da15c40d24141806e1b240ca8746822702ec49b8ab70df21a7c13b40298052408202bc0b301760e14473402f853e02cc47280bb1221001e7e28e5f0562427a002c3ab05de015c00280070cfe00bc0a08081071e00d4155824b011901260cb817f05960f9403e812103fa01941c0836502260eac1de87330092115c848830a828319fc262847500fa065c1b283ab07ca24d451b85a506c6055c101892505fa2d0c482402f80ae0014017807d032e0d941d583e5146e1694024c36305fa0892017c0070cfe015c00281fd05de01941c0805306ca044c1d58bdf0026020493b8abb07922b9401a83e5061604e474f90152096023417387330a764142003c057000a07f41778065070200bc0249041209a04e40a08f4d032e05fc029815d0aee001a0aec3ab2032065c3c7815d06e208c47d4414180ca41740cb817f024207f41c0836522ae001c0ab83e508ad001e82a855902ea058c41b92551de20eac80c8053032e05fc1b2855902ea0f9413c83c91f520d2418280068093215c0cb8057000a014c1d7402f832e015c0028053009207cc1b283ab005e04765c183f0821b0c9c363402f80ca067c1de802f24520f9417e81c6805f00bc03e8365075607040868859101628da086c1c1032e05fc2d985b106ca0434199832304be0f5c20d8a36805f065c0bf82cb00ca047402983ab0ab205d41e4817b18a205040b7853702e620e488783cb13d600bc7bd416f80a60f240b741418e6605020bdc0530792019408e819702fe0eac2ac81750f1e067c0b782510a7205ea128ce99064a39d20bdc02d0796203c89d817302df40b47b882311f79047631f86391ef5012602b800503fa0bbc032838100a60d941d5817517be004c040927707922b9401a804910ae04e40468c552055012602981970ab215e406687390091015e17781130756017c793806300f601842bf929100ae0a5c0aa8ef7208241bc0ed8a070a6e1ccc83d405780520f3c1cb823f1f4d00a68098397203d00161778113075615640ba800500fa00c401a803317be2e0c02b811d02de00a479a817b1e7504767498e911d2e215c1cb8e98805315640b7867f0052479c08e82351f31047633f817b023905be0b7901310ae40620b7c22702de215c128901e82df089c128902c80af0eac002803303562e0c018822700fa2f7c01a82ef022605d402b91e70aee215c0b783b705ce092c11882511f790b9e125822720c20b9c7d4834b13a10ede125832584623a020b7c227076e05bc7368e75072e39ca0b7c325038605ba1dbcdf51bee0e5c6f743259e223c5c0bc8f1882df30640b7823f1e9905be1cb85391f020d2c4e94057806600c4113807d17be00d4177811300ae091c0b783251eb239bc6f88f130a72070c4e9834b0e723d8a192c07d00662f7c02b8247064a08c473f432587560bbc089807d006200d40198bdf1706015c123816f044e08c47d782518a720f94185416f9e8e08c47d34057806600c403e803505de15640ba8049076e0e5c1258f468093410483781a31d4a385c18a853901be1f0c41c816e800b0bbc1d5855902ea020425c84c3000a067c0148049208241bc7528539005a05cc41c910f0f860f2c31f80570c723d6c3da90790626033c06f8e16809305d42ac83ab05de067c0148a6d02ba065c024824b1e8e08fc1288fa71fb60dc45cd89ab058216f430f897714fd01260ba855907560bbc0cf802902ba012419283cf847e3eba192c19f02ea1564040815d07560bbc0148049037a1f145cd89ab0c3e0c941dbc24b1eb10c960ba855907560bbc0148cd50226398c10b83f504a203fc3a38fe7064a44fa024c17b047e39fc6218ea90d9609441258ea71d0a03e47374029a026407c810817b1d2500161778081098612e41d5855902ea06ac1e78d2f00ae0edc0249013203e408477390250a6e05bc41c8837221e49541e58029000a382c8fb81591c950ede1db808080af015c820863b20f5015e3198631208d01262ac80491f623ed47d78ed71f4e14dc0b18839106e443c92a83cb005200146fd91f702b2390a024c23f2082)))) (q (q (ReplayFast.packedGroup 6 0x7bc1498580817b087405e821a80b3016428e81130066067202cc3e5023228dc019c03303160c3c11b8137056900ce11b818b03ca0ee40198133016627e2019c0ff00b20eac0d5803316ca08da02cc3e5242e0eac0d58237022e062c09b81e5048a0bf44d5816900b215640c7810080b30eac0ba8959077a001439c805882d30f94239405980b20e9440d913b02c6309202cc05b00b23b4a080c9ab07ca0bf41d581690576066c1dc810118563b341438d2f0301066e1b4858082d326ac1f282fd075605a4159418f92b20eac730873907ca0bf410e805d085e07220a3c0e902fd02a6054818f07520f3425e90c9097e05fa0a2c1451faa401c7448e032442009434f89e6828b1b1c46d8feb023f1b2c7f640a9897a047c1d481b0804b00940e180df0ece02a201cc3c1007104b60418147045502de31390d9060501c6120824300e202be39c81eb055209040cb83e50e8a0bf417f90ad025a28dc21380e5015e277405b8c35051a066a096d207086e229c15e81e3028901c6120804584860aa4193802100e2027c1f2920705fa0bfc856824d008a083c51b404585fe42b417e8259032e27f409b8427040602bc4ee8167025a02dc1d688c5008909363a38aed0f762b1c11b89fc84871cfc04f92070e82302c69782e08483044c042422d83fa0e0210fcf3b1e8a157c79b42038d8e0b24167412d864204b20a8c20302a101d68a6807505ca10520b7c24102dd07ce43d81f30f6e158c6af41b1836200dc5a941e198d205fa090cbed123e0e1c48840ad815a048445140ad87ca14440f0893503ee02b445f4219845a24520f0c1bb1146021e46b83e5010d073e1f2893482430c9c28881bb03aa04842e4824507ca24d4178894b12be257449284110d3a0e2c0d341bb8a2204e61f8811986ca0382055c03700a60f9407f81cf114602ac1518bf525c604e408c818f03760d140ea8456839f0f9407481d5051e05de51b80e1114505be43a8d6c821f24d407ec1f7117d039616082ce8133353c6a888db1a9901d66ae8d5b072e357a038c07100ea33f41cf8cba80eb0b941cc8cb680e32c8458e8397162101ae26a84d70c5611ec00c404d8a52063c0cb8c6118ba0202007c2ff14ea0bf2005c00b009a003c4bc83732109003e026800f001641a443d8176809b003c0058dc11b960db40bb400b801e101400783bf0e72379c0058e21009a3ac43a2822700d605ba026cd0300e20132005c07506e6003c07280430016026414889590ac63be4038876b1f661d1411e902281cb01d41b9800f0016026414889590ac63be47ae823304923ecc30c902281330dcc32290b10082026483f8743204608f47a48fb2813310644ab4075801e10143a28da7039e003c1df840500ea379c5938071009a35046a98227230501d600783bf080a2c9c03881b1009b04ec087834e801f001c21f83ed114e10743a280991145001e10c8243240e03f40078fc5009a08e403a8a31177e401c1b08a6b143249ac1538eb31c4611f473d834d12de3d9432a8f071cbe001c005835301ca022c10f400f81fa003c10c825100e2338c8a1800d21620ecc27781e081fb086482e866d0486481c7d586870c8e08cc7a7400f843209441218071001e14741d8904e801f2b2c0cb824d0536003c006848101fa187c22f854704e909466898cc10c8a339a121c2191b6a37643228ce32286003404d8464843308646da8dd30f6e372c59380710486002c2b982510cee3d941268481001a0a6a128c0e909de10e2121cdd30f6e372c33f8071240e090c0cb82cd1461090e4ac8e7b0ac6358210cc24304310936215878c84870b9433f824309062ce2121c2e504fe42140388197059a09347b942198cfe0faa101c2031b8a236c6ef420386e60b9483e41f38f6e21ec6ef417d884209820a5c7b710f605f2027c04f0295048e09181f2836b0fb4367905f073e376a05ad2070169048e0da8373024506d66c988db1b3105ee0bd840d06b606d20f9cfff1b2e0ddc7f341519bae42641bb90768053054401440a381463f847ff839f1b31072e18d831507a106fe6d68db10abe36e20b4c3b90571051e0b48147228505a60b48acb004214a40cb818f017e171c184846316d600340df4169a2d2117c05584610c3e05a4115415d850a090a06dc44101b611040ae8db106b236f20ddc1e115960d420dac3671ba901be037819587ca023617f80b3146d01be3a2873f011a04ec1f282ff04ce0bf4193851d00de19bc313867f0376169421381c1041e07941618b4512b206540da825b01a6157c53d819f124a1c6455c8ae9071609aa069c20f12b2070416184dd01a6066e62c895682f705ec83940d3833e03341bd903f1d4614f483a40cd956203341e880d31e6e286c74940cd87220e2c532408d87ca01bc337866b0c4e014c03989590e7e1d1417e82ff039606ec0c581d5084e07040cd80e903ca2d140ca8139036a033412d808d189a08c42af8fac839719ac0298073044906568588195008206c20bdc40d073e370a037c3e503960bfc05982fd04b201bc334817b0cde04ec3a28021040613bc0f98037032a28545a982dd078e15220f9c1b1146e01040e041cb8cd605ec0378de704a207cc3378669010a2ccc6c683e505fa0bfc10c813f02761d141018dab039613bc1188b5d1af2109c057871321be454a037c17b0a3a) (q (ReplayFast.packedGroup 6 0x1c00980450026008433986250096007c00383e501fe016a009c085009a004a02dd207065e08bc051847300b60de405a825909fa1c1a02dc0a30d5e02740da402180960c9c00f8007240e4a6c24083430c56020c036826900ea01c40518021055a1b1c34a816505a6113420d81db22d5012e193801f000e481c30f847d25360d0c041879d00e2008616b81690145007e003920719c6215c33686870c8e007c0b08643015d007e00388c30459001e6908007003e19cc046805b00d60084074850b24de01b4025896e8043175c01084f5240e06444b7819701d2014c2e3406b8ca60d844bb8ad280b749bc006896f032e175c903805b054a0b34081917914320a9a02dd2f709de49bc006896f0bae481c0c883b308ca0c9c3ce401f800e175c903801f00b645340358f651cf6256402482e5053208d41f48d7880d7481c2eb8191181613ec27c84ef01d2065c3ed82090876003c43183bb142e187c1e083b30b8e119416d8c0b008201ac7c28311075901ae60583f5074e218a02dc01f09de001c00082a50ca6010c6618215086618ac33b805b032e0ecc5fc92ca80b70f941a684fb024a481c17e800f084e02a44fe401f800e007c02d865300cb25dc180405b8bae481c131914d01560096074828e803f175c90380d704c61a6400f914d0f6e21ec591805b004a3d94052402590f6175c3db8b2300b60cac27980e90ada009202dc2eb1cf5009643d87b7164603a40f98959032e019415f814b1145001e2eb920704aa001c34c84f909e6192c00f806b008608541b086a7076619dc02d802500fa39ec4ac81f3011101ae90385d700a9001e0358007038d02ae7b28e7b014b07cc4ac40078bae481c5f38007054a010c8bc8a19054e39ec4ac86d3071206a44514007814a37a427785d7087e001c903825501d206445f982a1185209c405586b505ae065c61f85c708ca15bc09b8f848157113c47140a5a40e175c30f865306862fcc16b816880d701ac3108673064e1b02035d26f001a00544b78197240e175c12a846500d630fc4de80bf1bd21462046c64b055902267dd8239047501f6012805b0f6e094c11d4025804a03aa02dd185004a3ffa02ac26317e6167436e81b6805b131c06d402581f6365c13f8ff28047000c288802303aa03a405640238376000e1d58023017a00940de807b00fa02240808033007202340168fff00aa256402d814f184a092c1ba8003068e1d1c1b583350f69016e01680230756309402a802500fa0f940ba89ab038205da02ac08d075602f41f280a500aa0a7c0904055875602f408e402d817a0224011808d006600941d58101097201f403d8175018a02ac4ac8b83014a01547f08e890a7205cc016883880ab0f944ac819702ea196c0b18837230e0ed402d805501ce064c7c580df1c8d039e0cb83e51cfa38a406fc37102b216b40e88a36818b3fa474281931fb502ae05e808900460234012807d02ea02ac7f08e890a7200b441c814c805b00b488787c3079618b431f86391e56401c10b80cf0626037c70140ab8abe0224046803301563f8c3e2823f1f1502ae046855f017a00cc0c98e8f0f8a08fc73e408d8756008c05e808902ea02347e94089804a12fc25a8fe507563f440118033015602244ac40ab80a60eac7e88023017a02941e482de81133fcc2af8ffd0f8a0b7a012c3ab004602f41f280c509ba044c4ac80e1015649040738037019213ec0128fff1d123f547f48e0306f6158477081c3146e275412281c106be03fc19389d101120e140a240258046044c92080e7019200dc070802507ca28dc0e0810d0da5009601181132482039c27784fb019200dc070895901d20eac05e837b11b631b47e78e8518d63fac700803300be09b409d833101e200640448025023e150c95b411f8756008c3a3402586ae02a40128671023d00966358c6d09ba09747f78319004a03fc34f89ce81570eac01180bd02ea02ac08040c58756008c05e80c50a3a3fcc7fa810111b600dc2318fe50c3e0dfa062c023017a0014062846901cd008e05e83ab004625640898b830df604c409781390986147209cc3e502323fcc7ee82571d0d04be08980ac8047156473080230e720172011c139075602f40d8803f07ca008c51b81390ab239841d58443048a091c7c882450e7240141a58924804704e41bd803f017a0f94011824506161cfc2a94023848e156473083ab0272017c0408035025e008a09cc5591cc2130c09c8ff31fca157c39c8ffc8273130c056811781d2075409c40c7898202aa050c3e5010613140508469017a001408b80c71d063a2411f92af1cf9045e1f28469000a02849578c24818f0f9404180a1017a05d404683e50106028405e8101098a05d408b8fe1005a14e4063814d09c2138c41c90071c06443c06783cb0c7e008a08bc469000a064c11f92af1f1504067f98fdd1fea3f440c98e86817b067c019408d9f9a3f540bc8e8280b30e8417f4049a29a10542b18ddf1f9208cc7c0403380b200cc0248739077a0672024c03307ca01240898224809302f41d58033009219e40fa872f03390126019808d033a016403d8033062e02b4024813f07e20a7c05983e2811b0eac01983e5011a160205ec05901fe0ef41d581ab0e8e34bc4ac80bd020212e495780ad18a1040625a84b903fa0eac03d80e9061e066428282e3090a) (ReplayFast.packedGroup 6 0xb641158987002600aa00dc0030ca625dc007818307ca001400d80110455006e21483c7000600046618705025200840ff8043001e060c1f28175000a1304009802b0ed629b416b895909be0ea462b81fb003600747ec823d1f2d00ae14b895910c20172010c00f08a2000c3828cc30086194c074818303aa0004002919701ba083412c80210456019c01580b101b2439401a9259007e0b44006c683001900fe08c83a9035a01e40688b05262a2c2201ac25901d2142c0a185c5058a2e0446291308057003c0c180030e0a0084002822b00531a0c353402181d2003c0c181d500060f9403d8c5f2272142c06b80118026008a007c003000a003c8a78011013e191c3f58687020a01bc04f401988e6008a007c003001e004666180a906c1003e0018005001e0064008809f0c8e1fac343806f05ad0066002800303d6027c008c035075602f45a9400f87ca0bf423980230215000e1f280030022044c070800f048e091451b400f8022000c1f280e9001e008c239801904b200840c181bd0982075401482d7038a0b4c03b83c310fd00a604890b6804307ac16b82d5084e439a007c011000600140108183001e01bc4e0400f830607ac01483e505fa1ce417f825904ce044c0708959017a0eac33f84dd001e439c5b28171180a03bc39f803f043e012c1bd802b06de27940e18e08809709ac74b9017039604f201fc24507ca0482015c245017a0eac1f2835b06f60332007c18303d60f9417f80bd001e0524104402987ca0bfc27d80c9142a0824007402182ea031c1f282ff045a0a4c0fe83a28037364c2af8d9c80330f940c44011822e000c00281830022107400c895917be056c90f818300e2041200cc00303061ce40028011083a00640df803f0cfe0f943a2873f146e09140a9921f020a29ec17e82ff00de0d6c0e0826704b23114069401980320d9c1b98f4b04921d14223401980323d1c1248233202618647d34019873e3d641248233088e186422540118e8a060c32286870cde01bc0834003800a000c008822b09f6027a008c00307ca03a408980bd01c205240c180108013046c00d800880070014003811301c20064001401b849608fc78b8c171e2500661f2818301d200460ea8a36801300240f382311f7a15847d840099ee23d6c2b08ec88007001400380bd0756044c1f284dd0736006403080810022006c01b81150052057406181a30182144418a800305fa0bfc0048df30582099c21981550116029c3d587b300a21f8c10589db0c5a3bc43158223167d00660028007017a0eac0d880290032092c11f8f1306ba3c4200cc1a304623ef47d8835b1f51001e1158183013e13e400c8007032900661f28123002f0a840c44007800e08ac0c183e50012048c009c2f1126900261f280e505f9001e1158183013e13e400583e5181645340b7837311b635cc69f859d04e6048c17f886307ea0ff4003855f0e760542003c3e50456060c8a6816f06e6236c6b9859d02460bfc05980210322027c277817501d225640cb83b3052a3054015809900820352002c0070306045c003805508a611442eb8005009600240c1801300920134127830f032e1214095812680270f9407f800708f219ec33b867300aa11542eb8005009600240c180e900262db496180190676014c60580210542082417e89fd02be2d341d64013800a03a40f78a7903de001c002804b00aa175c33d802108f2115496584750c4a1144004805b002e14c4009405b9816008422a801913fa114c0c5820501e203b4079874124fa0eb4211806880ab001c002818303fa0662025c4b312ea0662009c205031627f2002c0070306012c004801307ca0014026c04d00a70bfc02a400585fe060c23484b5006209941d58005255e1602025c3e5000e004c00482ff00960136171830e8097215c0b04021839a1f3c3e040138172004c1f2801f831628da009c30f000d00260108705001249ac2818007003e004c661831f143211542298001009600341d383a914aa0c7436389f313f9012e0c18673038d00260108705000e114c0c1804908ea11e4004404981d218ac353927280130084003801f0026330c22a800926064b2c1d4818306021c1450c8a5519860c7c22a8451000213cc024801703fe14c40d2818b01ba19744fe404980320e74074804901e205b40c585c68093060c02980f48043001c00f80130306008423c808307563d82010c00703060054074862b0c9a078200ac0e90029007e0c180e90cda12cc323862b002b135485380cf0745004e1f28007030611a4074801500c612d401a8f61000a07549578221090a187c10a8013014211cc16b809101b10056003818301060024229845517ce25dc07c830080270a3414581d8801b18ac2198214800f0f94009801f000e0124903915717ce020c01082ff051a0a2c620807108fe3d9423e8e7b002a00343a3861f042e2a5469781af0f9627f2024c01322ae007c003920701060084024804b009a01c40108259053a059451b404d8426143c108404b8042000407483a9063e1d8c196804b05fe028c8c281a1061a0422025c9f314aa27f2024c001240e11fc1a6896f08fa1ad40068a710c3e0bfc10b8f7513e629541d489fc808b0014042402185fa11cc0514013803e001c903801324823d9473d895900ea45340248563072e0b946dc4013803e))) (q (ReplayFast.packedGroup 6 0x259c07e4009922a2574004832712bd00261c980011296111444187a107c2102c543843105d203f4482833711dd001607e832703a600144ae840b0a6600044a583e1088a21f4441882f0f4200244928015071a0cdc21882e912090026951834104322562002c0011296174c4b6800905e200044a5869d034e07c4470838d072600144974009885a00ec003400586822472001c20f12090006193895f001600240e78003000200ec00988a3048a0adc0548005124a256408889148007000c0ee80088017073c00c8009010e228c04980e0801300240088017003600741f888a3039e10b41b280ff012e0034017800b11ee23c407b80570512239a00ec1cf085a28dc05988a28037004400b801b039e10b48568a368037073c00d88cb112e07b414f89be8037006405d88a2803310b451b4017839e074c008c011039e002495180ff002642b400ac95712ba249447785d503f1004e07e81ce80230024001830f0002228c007c157000900260e7800911ae10b40f88176801325640e7842d001e004464484d90d8e257c2fc876f111622443cf87a112ae24141bd82e920060bec00482e90a4e17e41ef81f72316228c1c18245000a249409a84008023003c008895f000625642fc8137026a255c009837b0a4e091446889248027073c0fb88a2802300ec45f400f80060c3a006c1130129002e0658bde800f001c20b8409127d001e469840b11c1000e1f281970006038400f4005806606ba001c8a3126a062c0e940018e8a004c000800304550006001801507ca147400080130e8a027c00280130e8a027c00582a50a3a13ec003400b80261d1404f851d09f613bc074845d00160ea45c380068017147400080130e8a027c002c039059e003c4fe40018a3a004c3a2809f09f613e400580010086330c329821504de0b1440e400180261d1404f84fb09f200340038001000a188c314801710c60b0400e83fb13fa05bc4228c7b02a2059c100400d87ca004c3a28003003200443a28013000600341d4809f198600641f882cf0a3a00f4003400d8032006c00683e5059e27f200ec0590759003600987450006003404f851d001f04ec007401b80261d14001801d0a3a027c00680211f0a027c006801b0043062c007401b813e13bc0059197003600842a283308043027c27d911a8037027c27d813310bd004604f851d09f6004400d401d87ca004c3a28003013e00f400580190a3a13e400e802100360b1417f881d10c5006e04f84f904de006a010c00d00160eec1dc91090652006a00ec74500260064001851d013e330c00d82c12299006e04f801700090066001801580261d141f28014802f13e462d401585fa11cc0914013802a005c23e80130a39005e00a8017002611f200bc745025a490400ac017032e02dc00a4017832e051c3a28469008a04b200ac0010a39004e3138000801f06e427d8281044e0fdc0f481b2801b33fc58f837719a9002e006800b11b60ddc58e400d99fa2c841b98cd68017334c1728b1480070eac04240018002228c1f28935000607dc45f82af03a5000e1f280010006043c451400585fe0624091400387ca0044007800d00060014005809f09de13ec27c83e502460bdc0c4400f801a000c002800b013e13bc27d84f907ca03a4008845d024a048c5c380168017003401d83e50006000400280e90e7207ac007809b12b20044005866f002611cc02e810b02da1a6c27d84ef0c2e2e1c0b0401385ae0bb4009805c801f0f9400790ad05fd003e001800d000a003c005c1eb0d0e2704322800b02f61b3c085400f8cde041433782a502c100361f28003000a00b411586450e721a1c00a90b109fe010452a82ff03de003400740158006001411583e50136003c008c2fd03ae0bfa007c003000a0f94009804e801b0a4403991c51345002685688be800700240008003000a003465980850022131422880e902fe0bd400790ad06aa0be428181c6801f267c451400d800600040068011011e003c074817f031a32cc0b588a309b21d14114400f832e0004007400380020044074828f00060026000801101d20752001c0011866000400180850022002400680150032142401482fe803303a495981e0802b00040068003010a0044179841b03fa06641c08031185e1904013853525820fcc538827d030a07ba004c005000600540008cb302d6004404284c518124b04229895900122e2c0324015800610ec17f8001002203a40ea8001000610ec85689fc8007005401b80050002000c0088085258201fc41d845305ae017c4c3802512b2006400d805c80330b5c4ac8019003705f45bd4019830e086a00ac0050002000c00884c500020212001c011001a000a008c18301090036260808480070034001801105ae091c337842101c500461ee83a30b6e003e1878084801b190428483dd109e018416b868503d5000e4c3807680030014001800f03060004262801517310006007818300060014329804319861c141fa802103fe0034024801b045602f403d81bd14ee0cf43828cc307ea006400090d107ca0044163913f0cf900661f282fd0031006e00186530e0a003c00681830d060122006c00f063a006c0078183000a000c329897707ca11cc011822b00861b1c006401b80061c14141865312ee0084661800f030600041f280050252006c6238bfd1896) (q (ReplayFast.packedGroup 2 0x81c4ac4003864e00044a5844511061e8443b90b3000a228c0038245124a24544af854b03be25641748002800f00144518019053e011c05d88ee800b07dc004800503e222ba002c00512ba0f84000894b088a220c3d0800907ce10b40f8832712ce233c0038393150e10c446581d70281002600289570012) (ReplayFast.packedGroup 1 0x7ca24d407f895d0002252c2228877216600144518007048a000c19383a9001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36958 : (runProg 6 (evenMask 217) (s36958,get4 s36958 0) p36958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h72 h80 h84 h103 h108 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have u56 := (R (R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103) u120 120)
  have good : Claims4 f s36958 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z7668 u108 108),(R u1 Z3 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z5271,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1552,Z6352,Z1552,Z1552⟩,⟨(R u109 Z2411 109),Z6973,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3878,Z7789,(R (R Z190 u72 72) u84 84)⟩,⟨Z1125,(R (R Z5625 u39 39) u103 103),Z1125,Z1125⟩,⟨(R (R Z1814 u97 97) u103 103),Z6480,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7221,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z478,(R (R Z4816 u8 8) u72 72),Z478,Z478⟩,⟨Z1254,Z5974,Z1254,Z1254⟩,⟨Z1968,(R Z6634 u108 108),Z1968,Z1968⟩,⟨(R u124 Z2975 124),(R Z7377 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4983 u39 39) u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1412,Z6140,Z1412,Z1412⟩,⟨(R Z2240 u108 108),Z6809,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 Z3306 128),Z7555,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,Z7699,(R u1 Z38 1)⟩,⟨Z979,Z5452,Z979,Z979⟩,⟨(R u93 Z1590 93),(R Z6376 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R Z7017 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,(R (R Z4742 u8 8) u72 72),Z7835,Z267⟩,⟨Z1144,Z5688,Z1144,Z1144⟩,⟨Z1831,Z6516,Z1831,Z1831⟩,⟨(R u56 Z2750 56),Z7251,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z502,(R (R Z4839 u8 8) u72 72),Z502,Z502⟩,⟨Z1336,Z6006,Z1336,Z1336⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6674,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z3024 u60 60),Z7501,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z594,(R (R Z5029 u39 39) u103 103),Z594,Z594⟩,⟨(R u124 Z1446 124),Z6188,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2268 u60 60),Z6830,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3339,Z7582,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,Z7735,(R u65 Z70 65)⟩,⟨(R u20 Z999 20),(R (R Z5524 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1723,Z6412,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z7093,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4761 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1180,Z5737,Z1180,Z1180⟩,⟨Z1860,Z6552,Z1860,Z1860⟩,⟨(R (R Z2834 u103 103) u120 120),Z7310,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z531,(R (R Z4859 u8 8) u72 72),Z531,Z531⟩,⟨Z1358,Z6050,Z1358,Z1358⟩,⟨Z2161,Z6726,Z2161,Z2161⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7518,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z671,Z5096,Z671,Z671⟩,⟨(R u93 Z1488 93),Z6222,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6851,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3403,(R Z7614 u108 108),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,Z7757,(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z5587,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1760 u97 97),Z6444,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2587 49),Z7165,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4783 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1203,Z5802,Z1203,Z1203⟩,⟨Z1936,Z6588,Z1936,Z1936⟩,⟨(R (R u56 Z2866 56) u64 64),Z7337,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4884 u8 8) u72 72),Z551,Z551⟩,⟨Z1391,Z6086,Z1391,Z1391⟩,⟨Z2198,Z6774,Z2198,Z2198⟩,⟨(R u128 Z3195 128),Z7536,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z771 u80 80),Z5160,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1504 29),Z6262,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z6876,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,Z7646,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,Z7674,(R u1 Z12 1)⟩,⟨(R u20 Z894 20),(R (R Z5286 u39 39) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1556 29),Z6360,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),Z6982,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z194,Z3882,(R Z7801 u108 108),Z194⟩,⟨Z1132,Z5636,Z1132,Z1132⟩,⟨Z1819,Z6488,Z1819,Z1819⟩,⟨Z2681,Z7232,Z2681,Z2681⟩⟩,⟨⟨Z485,(R (R Z4821 u8 8) u72 72),Z485,Z485⟩,⟨(R u93 Z1287 93),Z5982,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,(R Z6642 u108 108),Z1973,Z1973⟩,⟨(R u124 Z2984 124),Z7386,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z575,Z4996,Z575,Z575⟩,⟨Z1416,Z6148,Z1416,Z1416⟩,⟨Z2246,Z6813,Z2246,Z2246⟩,⟨Z3318,Z7567,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R Z7705 u108 108),(R u1 Z42 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z5463,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1594 93),Z6384,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z7041,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z272,(R (R Z4746 u8 8) u72 72),Z272,Z272⟩,⟨Z1148,(R (R Z5717 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1835,Z6524,Z1835,Z1835⟩,⟨Z2778,Z7261,Z2778,Z2778⟩⟩,⟨⟨Z506,(R (R Z4843 u8 8) u72 72),Z506,Z506⟩,⟨Z1344,Z6014,Z1344,Z1344⟩,⟨(R u109 Z2110 109),Z6681,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3031 124),(R Z7505 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5035 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1455 124),Z6196,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2312 45),Z6836,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3359,Z7591,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7739,(R u1 Z89 1)⟩,⟨(R u20 Z1003 20),(R (R Z5534 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1734 u33 33),Z6420,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2553 113),Z7113,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4767 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1184,Z5754,Z1184,Z1184⟩,⟨Z1867,Z6560,Z1867,Z1867⟩,⟨(R (R Z2838 u103 103) u120 120),Z7314,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z536,(R (R Z4867 u8 8) u72 72),Z536,Z536⟩,⟨Z1368,Z6058,Z1368,Z1368⟩,⟨Z2180,Z6748,Z2180,Z2180⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7523,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z696,(R (R Z5119 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1492 93),Z6238,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z6857,Z2329,Z2329⟩,⟨Z3422,Z7621,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,Z7771,(R u65 Z127 65)⟩,⟨Z1098,Z5593,Z1098,Z1098⟩,⟨Z1765,Z6456,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z7203,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4802 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1210 56),(R (R Z5822 u39 39) u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1947,Z6596,Z1947,Z1947⟩,⟨(R u113 Z2927 113),(R Z7346 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z559,(R (R Z4896 u8 8) u72 72),Z559,Z559⟩,⟨Z1396,Z6102,Z1396,Z1396⟩,⟨Z2212,Z6795,Z2212,Z2212⟩,⟨(R Z3232 u64 64),Z7541,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z776,(R (R Z5171 u39 39) u103 103),Z776,Z776⟩,⟨(R u29 Z1508 29),Z6272,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2361 109),Z6946,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3503,Z7654,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7685,(R u65 Z21 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z5431,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1566 29),Z6366,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u128 Z2469 128),(R Z6994 u108 108),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,Z7809,(R u65 Z221 65)⟩,⟨Z1136,(R (R Z5655 u39 39) u103 103),Z1136,Z1136⟩,⟨Z1823,Z6500,Z1823,Z1823⟩,⟨(R u113 Z2714 113),Z7238,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z491,(R (R Z4827 u8 8) u72 72),Z491,Z491⟩,⟨(R Z1304 u81 81),Z5990,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2030,Z6654,Z2030,Z2030⟩,⟨(R u124 Z2988 124),Z7491,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z579,Z5006,Z579,Z579⟩,⟨(R u20 Z1424 20),Z6158,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2253,Z6819,Z2253,Z2253⟩,⟨Z3323,(R Z7571 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z7715 u108 108),(R u65 Z62 65)⟩,⟨(R u20 Z991 20),Z5474,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1628 u64 64),Z6392,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2524 49),Z7084,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,(R (R Z4753 u8 8) u72 72),Z283,Z283⟩,⟨Z1167,(R (R Z5725 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1845,Z6536,Z1845,Z1845⟩,⟨(R Z2783 u120 120),(R Z7273 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z510,(R (R Z4849 u8 8) u72 72),Z510,Z510⟩,⟨Z1349,Z6022,Z1349,Z1349⟩,⟨(R Z2133 u97 97),Z6690,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3051,Z7509,Z3051,Z3051⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5065 u39 39) u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),(R Z6206 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),(R Z6841 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3376,Z7599,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,Z7745,(R u1 Z99 1)⟩,⟨(R u20 Z1007 20),(R (R Z5543 u39 39) u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1749,Z6428,Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z7131,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4772 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1194,Z5768,Z1194,Z1194⟩,⟨(R u45 Z1879 45),Z6572,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2846 56),Z7318,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z542,(R (R Z4871 u8 8) u72 72),Z542,Z542⟩,⟨Z1377,Z6068,Z1377,Z1377⟩,⟨(R Z2185 u108 108),Z6758,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7527,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5130 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),Z6246,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R Z6863 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,Z7635,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R Z7777 u108 108),Z139⟩,⟨Z1111,Z5602,Z1111,Z1111⟩,⟨(R Z1789 u33 33),Z6464,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2612 113),Z7207,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4806 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R (R Z5831 u39 39) u103 103),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z1954,Z6608,Z1954,Z1954⟩,⟨(R u113 Z2939 113),Z7356,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z563,(R (R Z4913 u39 39) u103 103),Z563,Z563⟩,⟨Z1403,Z6120,Z1403,Z1403⟩,⟨Z2231,(R Z6799 u108 108),Z2231,Z2231⟩,⟨Z3237,(R Z7546 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z783 16),Z5226,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1528 93),Z6280,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z6950,Z2382,Z2382⟩,⟨Z3531,Z7658,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3645,Z7691,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z934 u81 81),Z5436,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1580 93),Z6370,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z7011,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4737 u8 8) u72 72),(R Z7821 u108 108),(R u65 Z233 65)⟩,⟨Z1140,Z5666,Z1140,Z1140⟩,⟨Z1827,(R Z6508 u108 108),Z1827,Z1827⟩,⟨Z2734,Z7242,Z2734,Z2734⟩⟩,⟨⟨Z498,(R (R Z4833 u8 8) u72 72),Z498,Z498⟩,⟨Z1323,Z5998,Z1323,Z1323⟩,⟨(R (R Z2052 u8 8) u39 39),Z6662,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3018,Z7495,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z583 16),Z5014,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1440,Z6180,Z1440,Z1440⟩,⟨Z2264,Z6823,Z2264,Z2264⟩,⟨Z3327,Z7578,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,Z7724,(R u65 Z66 65)⟩,⟨(R u20 Z995 20),Z5488,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u128 Z1647 128),Z6404,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u49 Z2528 49),(R Z7088 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,(R (R Z4757 u8 8) u72 72),Z293,Z293⟩,⟨Z1173,(R (R Z5731 u39 39) u103 103),Z1173,Z1173⟩,⟨Z1851,(R Z6544 u108 108),Z1851,Z1851⟩,⟨Z2787,Z7285,Z2787,Z2787⟩⟩,⟨⟨Z519,(R (R Z4853 u8 8) u72 72),Z519,Z519⟩,⟨Z1354,Z6045,Z1354,Z1354⟩,⟨Z2151,Z6702,Z2151,Z2151⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7514,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5089,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),Z6214,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6846,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3384,(R Z7605 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R Z7750 u108 108),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z6436,Z1753,Z1753⟩,⟨(R u49 Z2577 49),(R Z7145 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4777 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1198,(R (R Z5794 u39 39) u103 103),Z1198,Z1198⟩,⟨(R u109 Z1917 109),Z6580,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2853 56),Z7326,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z546,(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),Z546,Z546⟩,⟨Z1383,Z6078,Z1383,Z1383⟩,⟨Z2189,Z6768,Z2189,Z2189⟩,⟨(R Z3180 u64 64),(R Z7532 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z724,Z5148,Z724,Z724⟩,⟨Z1500,Z6254,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6869,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3465,Z7641,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3874,Z7782,(R Z163 u8 8)⟩,⟨Z1119,Z5610,Z1119,Z1119⟩,⟨Z1801,Z6472,Z1801,Z1801⟩,⟨(R u113 Z2616 113),Z7212,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z466,(R (R Z4812 u8 8) u72 72),Z466,Z466⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5962,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1962,Z6620,Z1962,Z1962⟩,⟨Z2965,Z7365,Z2965,Z2965⟩⟩,⟨⟨Z567,Z4957,Z567,Z567⟩,⟨Z1408,Z6128,Z1408,Z1408⟩,⟨(R Z2236 u108 108),Z6804,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7550 u108 108),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u16 Z790 16),Z5252,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1533 93),Z6288,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),Z6955,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3575,Z7663,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R Z7669 u108 108),(R u1 Z4 1)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z5277 u39 39) u103 103),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1553,Z6354,Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6976,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3879,(R Z7797 u108 108),(R Z191 u84 84)⟩,⟨Z1127,(R (R Z5626 u39 39) u103 103),Z1127,Z1127⟩,⟨(R Z1815 u97 97),Z6482,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u124 Z2662 124),Z7227,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z481,(R (R Z4817 u8 8) u72 72),Z481,Z481⟩,⟨(R u29 Z1255 29),Z5976,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R Z6636 u108 108),Z1969,Z1969⟩,⟨(R u124 Z2976 124),(R Z7379 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4991,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1413,(R Z6142 u108 108),Z1413,Z1413⟩,⟨Z2241,Z6810,Z2241,Z2241⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7558,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,Z7700,(R u1 Z39 1)⟩,⟨Z980,(R (R Z5456 u39 39) u103 103),Z980,Z980⟩,⟨(R u93 Z1591 93),Z6378,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z7022,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z268 u8 8),(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103),Z7844,(R Z268 u8 8)⟩,⟨Z1145,Z5701,Z1145,Z1145⟩,⟨Z1832,Z6518,Z1832,Z1832⟩,⟨Z2754,(R Z7258 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z503,(R (R Z4840 u8 8) u72 72),Z503,Z503⟩,⟨Z1341,Z6008,Z1341,Z1341⟩,⟨(R (R Z2082 u72 72) u120 120),Z6676,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3026 124),Z7502,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z599,(R (R Z5030 u39 39) u103 103),Z599,Z599⟩,⟨(R u124 Z1449 124),Z6190,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2298 45),(R Z6832 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,Z7583,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7736,(R u65 Z71 65)⟩,⟨(R u20 Z1000 20),Z5525,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1729,Z6414,Z1729,Z1729⟩,⟨(R u113 Z2550 113),Z7098,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z298,(R (R Z4762 u8 8) u72 72),Z298,Z298⟩,⟨Z1181,Z5738,Z1181,Z1181⟩,⟨Z1863,Z6554,Z1863,Z1863⟩,⟨(R Z2835 u120 120),Z7311,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z533,(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),Z533,Z533⟩,⟨Z1359,Z6052,Z1359,Z1359⟩,⟨Z2170,Z6734,Z2170,Z2170⟩,⟨(R u124 Z3093 124),Z7519,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z682 16),Z5100,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1489 93),Z6224,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6852,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3413,(R Z7616 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,Z7761,(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z5588,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1761 u97 97),Z6450,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2589 49),Z7174,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z406,(R (R Z4799 u8 8) u72 72),Z406,Z406⟩,⟨(R u56 Z1205 56),Z5816,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1937,Z6590,Z1937,Z1937⟩,⟨Z2893,Z7338,Z2893,Z2893⟩⟩,⟨⟨Z555,(R (R Z4887 u8 8) u72 72),Z555,Z555⟩,⟨Z1392,Z6088,Z1392,Z1392⟩,⟨Z2199,Z6775,Z2199,Z2199⟩,⟨Z3201,Z7537,Z3201,Z3201⟩⟩,⟨⟨(R Z772 u80 80),Z5163,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),Z6264,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z6887,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3495,Z7650,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3633,Z7678,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z908 u17 17),(R (R Z5291 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1557 29),Z6362,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z6983,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3883,Z7803,(R u1 Z195 1)⟩,⟨Z1133,Z5637,Z1133,Z1133⟩,⟨Z1820,Z6494,Z1820,Z1820⟩,⟨(R u49 Z2682 49),Z7233,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z486,(R (R Z4824 u8 8) u72 72),Z486,Z486⟩,⟨(R u93 Z1292 93),Z5984,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R Z6644 u108 108),Z1974,Z1974⟩,⟨(R u124 Z2985 124),Z7390,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z576 16),Z5003,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u20 Z1418 20),Z6150,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2247,Z6815,Z2247,Z2247⟩,⟨Z3319,Z7568,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,Z7706,(R u1 Z43 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z5464,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u93 Z1595 93),Z6386,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7054,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4749 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1154,Z5718,Z1154,Z1154⟩,⟨Z1836,Z6526,Z1836,Z1836⟩,⟨Z2779,Z7268,Z2779,Z2779⟩⟩,⟨⟨Z507,(R (R Z4844 u8 8) u72 72),Z507,Z507⟩,⟨Z1345,Z6016,Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z6682,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3033 124),Z7506,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5036,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1458 124),Z6198,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),Z6837,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,Z7592,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R Z7741 u108 108),(R u1 Z90 1)⟩,⟨(R u20 Z1004 20),Z5535,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1735 u33 33),(R Z6422 u108 108),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2554 113),Z7119,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4769 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1186,(R (R Z5762 u39 39) u103 103),Z1186,Z1186⟩,⟨(R Z1868 u108 108),Z6562,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2841 56),Z7315,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z537,(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),Z537,Z537⟩,⟨Z1369,Z6060,Z1369,Z1369⟩,⟨Z2182,Z6753,Z2182,Z2182⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7524 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z714,Z5120,Z714,Z714⟩,⟨(R u93 Z1493 93),Z6240,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z6858,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3424,Z7625,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,Z7773,(R u65 Z128 65)⟩,⟨Z1107,Z5598,Z1107,Z1107⟩,⟨(R (R Z1786 u33 33) u39 39),Z6458,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2603 113),Z7204,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4803 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1212 20),(R (R Z5823 u39 39) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1948,(R Z6602 u108 108),Z1948,Z1948⟩,⟨(R u113 Z2928 113),Z7347,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z560,(R (R Z4897 u8 8) u72 72),Z560,Z560⟩,⟨Z1400,Z6106,Z1400,Z1400⟩,⟨Z2215,Z6796,Z2215,Z2215⟩,⟨(R Z3233 u64 64),Z7542,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z778 16),Z5172,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1509 29),Z6274,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2362 109),Z6947,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3505,Z7655,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,Z7688,(R u65 Z24 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z5432,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1567 29),Z6367,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u128 Z2475 128),Z6995,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4733 u8 8) u72 72),Z7810,(R u65 Z226 65)⟩,⟨Z1137,Z5656,Z1137,Z1137⟩,⟨Z1824,Z6502,Z1824,Z1824⟩,⟨(R u113 Z2719 113),Z7239,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z492,(R (R Z4829 u8 8) u72 72),Z492,Z492⟩,⟨Z1307,Z5992,Z1307,Z1307⟩,⟨(R u56 Z2042 56),Z6656,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2990,Z7492,Z2990,Z2990⟩⟩,⟨⟨Z580,Z5007,Z580,Z580⟩,⟨Z1425,Z6162,Z1425,Z1425⟩,⟨Z2255,Z6820,Z2255,Z2255⟩,⟨Z3324,Z7572,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R Z7716 u108 108),(R u65 Z63 65)⟩,⟨(R u20 Z992 20),Z5475,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1637,Z6394,Z1637,Z1637⟩,⟨(R u49 Z2525 49),Z7085,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,(R (R Z4754 u8 8) u72 72),Z290,Z290⟩,⟨Z1170,(R (R Z5726 u39 39) u103 103),Z1170,Z1170⟩,⟨Z1847,Z6538,Z1847,Z1847⟩,⟨(R Z2784 u120 120),Z7278,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z511,(R (R Z4850 u8 8) u72 72),Z511,Z511⟩,⟨Z1350,Z6024,Z1350,Z1350⟩,⟨Z2136,Z6692,Z2136,Z2136⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7510,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5071,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),(R Z6208 u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6842,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3378,Z7600,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,Z7746,(R u1 Z100 1)⟩,⟨(R u20 Z1008 20),Z5544,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1750,Z6430,Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z7137,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,(R (R Z4773 u8 8) u72 72),Z340,Z340⟩,⟨Z1195,Z5772,Z1195,Z1195⟩,⟨(R u45 Z1880 45),(R Z6574 u108 108),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2847 56),Z7320,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z543,(R (R Z4874 u8 8) u72 72),Z543,Z543⟩,⟨Z1380,Z6070,Z1380,Z1380⟩,⟨(R Z2186 u108 108),Z6759,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7528,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),Z5131,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),Z6248,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z6864 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,(R Z7636 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R Z7778 u108 108),Z141⟩,⟨Z1114,Z5606,Z1114,Z1114⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6466 u108 108),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2613 113),(R Z7208 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4807 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1229,Z5954,Z1229,Z1229⟩,⟨Z1956,Z6610,Z1956,Z1956⟩,⟨Z2942,Z7362,Z2942,Z2942⟩⟩,⟨⟨Z564,Z4926,Z564,Z564⟩,⟨Z1404,Z6122,Z1404,Z1404⟩,⟨Z2232,Z6800,Z2232,Z2232⟩,⟨(R u128 Z3242 128),(R Z7547 u108 108),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z5227 u39 39) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1529 93),Z6282,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),Z6951,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3540,(R Z7660 u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3647,Z7694,Z35⟩,⟨Z936,Z5437,Z936,Z936⟩,⟨(R u93 Z1581 93),Z6371,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z7012,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z244,(R (R Z4738 u8 8) u72 72),(R Z7823 u108 108),Z244⟩,⟨Z1141,(R (R Z5680 u39 39) u103 103),Z1141,Z1141⟩,⟨Z1828,Z6510,Z1828,Z1828⟩,⟨(R u56 Z2736 56),Z7243,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z499,(R (R Z4836 u8 8) u72 72),Z499,Z499⟩,⟨Z1327,Z6000,Z1327,Z1327⟩,⟨Z2067,Z6664,Z2067,Z2067⟩,⟨Z3019,Z7496,Z3019,Z3019⟩⟩,⟨⟨(R u16 Z584 16),Z5015,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1442,Z6182,Z1442,Z1442⟩,⟨(R Z2265 u60 60),Z6824,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3328,Z7579,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3727,Z7725,(R u65 Z67 65)⟩,⟨(R u20 Z996 20),Z5508,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u128 Z1650 128),Z6406,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2530 49),Z7089,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4758 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1175,Z5732,Z1175,Z1175⟩,⟨Z1854,Z6546,Z1854,Z1854⟩,⟨(R u56 Z2796 56),Z7307,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z522,(R (R Z4854 u8 8) u72 72),Z522,Z522⟩,⟨Z1355,Z6046,Z1355,Z1355⟩,⟨Z2152,Z6704,Z2152,Z2152⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7515 u108 108),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5091,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),Z6216,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6848,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,Z7606,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R Z7752 u108 108),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,Z6438,Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z7146,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4778 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1199,(R (R Z5795 u39 39) u103 103),Z1199,Z1199⟩,⟨(R (R Z1920 u97 97) u103 103),Z6582,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u56 Z2856 56),Z7334,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z547,(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),Z547,Z547⟩,⟨Z1386,Z6080,Z1386,Z1386⟩,⟨Z2193,Z6769,Z2193,Z2193⟩,⟨(R Z3181 u64 64),Z7533,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z5152,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1501 29),Z6256,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6870,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3469,Z7643,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z176,Z3875,Z7784,Z176⟩,⟨Z1121,Z5612,Z1121,Z1121⟩,⟨Z1811,Z6474,Z1811,Z1811⟩,⟨(R u113 Z2617 113),Z7213,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,(R (R Z4813 u8 8) u72 72),Z471,Z471⟩,⟨(R (R Z1251 u72 72) u120 120),Z5964,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1963,Z6624,Z1963,Z1963⟩,⟨(R Z2967 u60 60),(R Z7370 u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z568,Z4960,Z568,Z568⟩,⟨Z1409,Z6130,Z1409,Z1409⟩,⟨(R Z2237 u108 108),Z6806,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7552,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u16 Z793 16),Z5257,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1534 93),Z6349,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),Z6962,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3595,Z7664,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7671 u108 108),(R u1 Z5 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z5280,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1554 29),Z6356,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6977,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3880,(R Z7798 u108 108),(R (R Z192 u72 72) u84 84)⟩,⟨Z1128,Z5632,Z1128,Z1128⟩,⟨(R (R Z1817 u97 97) u103 103),Z6484,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u124 Z2668 124),Z7229,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z482,(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),Z482,Z482⟩,⟨(R u93 Z1281 93),Z5978,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,(R Z6638 u108 108),Z1971,Z1971⟩,⟨Z2979,(R Z7381 u108 108),Z2979,Z2979⟩⟩,⟨⟨Z573,(R (R Z4994 u39 39) u103 103),Z573,Z573⟩,⟨Z1414,(R Z6144 u108 108),Z1414,Z1414⟩,⟨Z2243,(R Z6811 u108 108),Z2243,Z2243⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7559,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,Z7702,(R u1 Z40 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5457,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1592 93),Z6380,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z7029,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4744 u8 8) u72 72),Z7846,(R Z269 u8 8)⟩,⟨Z1146,(R (R Z5709 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1833,Z6520,Z1833,Z1833⟩,⟨Z2769,Z7259,Z2769,Z2769⟩⟩,⟨⟨Z504,(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),Z504,Z504⟩,⟨Z1342,Z6010,Z1342,Z1342⟩,⟨Z2083,Z6678,Z2083,Z2083⟩,⟨(R u124 Z3028 124),Z7503,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z605,(R (R Z5031 u39 39) u103 103),Z605,Z605⟩,⟨Z1451,Z6192,Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z6833,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,Z7585,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3738,Z7737,Z87⟩,⟨(R u20 Z1001 20),Z5526,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1730,Z6416,Z1730,Z1730⟩,⟨(R u113 Z2551 113),Z7101,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4763 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1182,Z5752,Z1182,Z1182⟩,⟨(R Z1865 u108 108),Z6556,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7312,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z534,(R (R Z4862 u8 8) u72 72),Z534,Z534⟩,⟨Z1360,Z6054,Z1360,Z1360⟩,⟨Z2171,Z6735,Z2171,Z2171⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7520,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z5107 u39 39) u103 103),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1490 93),Z6226,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6854,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,Z7618,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3848,(R Z7769 u108 108),(R u65 Z125 65)⟩,⟨(R Z1091 u81 81),Z5591,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1762 u97 97),Z6452,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2590 49),(R Z7181 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4800 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1206 20),(R (R Z5817 u39 39) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1940,Z6592,Z1940,Z1940⟩,⟨(R u49 Z2895 49),Z7341,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,(R (R Z4888 u8 8) u72 72),Z556,Z556⟩,⟨Z1394,Z6090,Z1394,Z1394⟩,⟨Z2209,Z6793,Z2209,Z2209⟩,⟨Z3209,(R Z7539 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5165 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1506 29),(R Z6266 u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),Z6903,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3496,Z7652,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7679,(R u65 Z19 65)⟩,⟨Z926,Z5292,Z926,Z926⟩,⟨(R u29 Z1564 29),Z6364,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2453 16),Z6987,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u1 Z206 1),Z3884,Z7804,(R u1 Z206 1)⟩,⟨Z1134,Z5653,Z1134,Z1134⟩,⟨Z1821,Z6496,Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z7234,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,(R (R Z4825 u8 8) u72 72),Z488,Z488⟩,⟨(R u93 Z1293 93),Z5986,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R Z6646 u108 108),Z1975,Z1975⟩,⟨(R u124 Z2986 124),Z7489,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z5004 u39 39) u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1419,Z6154,Z1419,Z1419⟩,⟨Z2249,Z6816,Z2249,Z2249⟩,⟨Z3320,Z7569,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R Z7712 u108 108),(R u1 Z44 1)⟩,⟨(R Z988 u81 81),Z5466,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1606,Z6388,Z1606,Z1606⟩,⟨Z2522,Z7082,Z2522,Z2522⟩⟩,⟨⟨Z281,(R (R Z4750 u8 8) u72 72),Z281,Z281⟩,⟨Z1155,Z5723,Z1155,Z1155⟩,⟨Z1837,Z6528,Z1837,Z1837⟩,⟨(R Z2781 u120 120),Z7269,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z508,(R (R Z4847 u8 8) u72 72),Z508,Z508⟩,⟨Z1347,Z6018,Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z6683,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3034 124),Z7507,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z615 u108 108),Z5037,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1460 u84 84),Z6200,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2314 109),Z6839,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,Z7597,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,Z7742,(R u1 Z91 1)⟩,⟨(R u20 Z1005 20),Z5537,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1736 u33 33),(R Z6424 u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2555 113),Z7128,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4770 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1190,(R (R Z5763 u39 39) u103 103),Z1190,Z1190⟩,⟨(R Z1869 u108 108),Z6564,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2843 56),Z7316,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z539,(R (R Z4869 u8 8) u72 72),Z539,Z539⟩,⟨Z1370,Z6062,Z1370,Z1370⟩,⟨(R Z2183 u108 108),Z6755,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7525,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z716,Z5122,Z716,Z716⟩,⟨(R u93 Z1494 93),Z6242,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z6860,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,Z7633,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3856,Z7774,(R u65 Z129 65)⟩,⟨Z1108,Z5599,Z1108,Z1108⟩,⟨(R (R Z1787 u33 33) u39 39),Z6460,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2604 113),Z7205,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4804 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R (R Z5827 u39 39) u103 103),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z1950,(R Z6604 u108 108),Z1950,Z1950⟩,⟨(R u113 Z2933 113),Z7349,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z561,(R (R Z4903 u8 8) u72 72),Z561,Z561⟩,⟨Z1401,Z6114,Z1401,Z1401⟩,⟨Z2229,Z6797,Z2229,Z2229⟩,⟨(R Z3234 u64 64),Z7543,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z780 16),Z5208,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1510 29),Z6276,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z6948,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3506,Z7656,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z7689,(R u65 Z25 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z5433,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u29 Z1568 29),Z6368,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7002 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4734 u8 8) u72 72),(R Z7818 u108 108),(R u65 Z227 65)⟩,⟨Z1138,Z5657,Z1138,Z1138⟩,⟨Z1825,Z6504,Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z7240,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z496,(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),Z496,Z496⟩,⟨Z1321,Z5994,Z1321,Z1321⟩,⟨(R u56 Z2044 56),Z6658,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2997,Z7493,Z2997,Z2997⟩⟩,⟨⟨Z581,Z5011,Z581,Z581⟩,⟨(R u20 Z1427 20),Z6170,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2257,Z6821,Z2257,Z2257⟩,⟨Z3325,Z7573,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,Z7718,(R u65 Z64 65)⟩,⟨(R u20 Z993 20),Z5480,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u128 Z1641 128),Z6396,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2526 49),Z7086,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z291,(R (R Z4755 u8 8) u72 72),Z291,Z291⟩,⟨Z1171,(R (R Z5727 u39 39) u103 103),Z1171,Z1171⟩,⟨Z1848,Z6540,Z1848,Z1848⟩,⟨Z2785,Z7281,Z2785,Z2785⟩⟩,⟨⟨Z512,(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),Z512,Z512⟩,⟨Z1351,Z6034,Z1351,Z1351⟩,⟨Z2138,Z6694,Z2138,Z2138⟩,⟨(R u124 Z3080 124),Z7512,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5072,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z6210,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z6843,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3380,Z7602,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R Z7748 u108 108),(R u1 Z101 1)⟩,⟨(R u20 Z1009 20),Z5552,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1751,Z6432,Z1751,Z1751⟩,⟨Z2575,(R Z7138 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z343,(R (R Z4775 u8 8) u72 72),Z343,Z343⟩,⟨Z1196,(R (R Z5790 u39 39) u103 103),Z1196,Z1196⟩,⟨(R u109 Z1905 109),(R Z6576 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2850 56),Z7321,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z544,(R (R Z4875 u8 8) u72 72),Z544,Z544⟩,⟨Z1381,Z6072,Z1381,Z1381⟩,⟨Z2187,Z6765,Z2187,Z2187⟩,⟨Z3158,Z7529,Z3158,Z3158⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5140 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),Z6250,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R Z6865 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,Z7637,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3868,(R Z7779 u108 108),(R u20 Z157 20)⟩,⟨Z1116,Z5607,Z1116,Z1116⟩,⟨Z1799,(R Z6468 u108 108),Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z7209,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,(R (R Z4808 u8 8) u72 72),Z455,Z455⟩,⟨(R (R Z1248 u72 72) u84 84),Z5956,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1957,Z6612,Z1957,Z1957⟩,⟨Z2946,(R Z7363 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z565,(R (R Z4929 u39 39) u103 103),Z565,Z565⟩,⟨Z1406,Z6124,Z1406,Z1406⟩,⟨Z2233,Z6801,Z2233,Z2233⟩,⟨Z3263,(R Z7548 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z787 16),Z5233,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1531 93),Z6284,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),(R Z6952 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3566,Z7661,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3649,Z7697,(R u1 Z36 1)⟩,⟨(R u20 Z941 20),Z5441,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1582 93),Z6372,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7013,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z247,(R (R Z4739 u8 8) u72 72),(R Z7825 u108 108),Z247⟩,⟨Z1142,(R (R Z5681 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1829,Z6512,Z1829,Z1829⟩,⟨(R u56 Z2748 56),Z7248,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z500,(R (R Z4837 u8 8) u72 72),Z500,Z500⟩,⟨Z1330,(R Z6002 u108 108),Z1330,Z1330⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6666,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z3022 u60 60),Z7498,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z585,Z5022,Z585,Z585⟩,⟨(R u124 Z1443 124),Z6184,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2266 u60 60),Z6827,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3331,Z7580,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,Z7733,(R u65 Z68 65)⟩,⟨(R u20 Z997 20),Z5514,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1653 u80 80),Z6408,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2531 49),Z7091,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4759 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1177,Z5733,Z1177,Z1177⟩,⟨Z1856,Z6548,Z1856,Z1856⟩,⟨Z2828,Z7308,Z2828,Z2828⟩⟩,⟨⟨Z524,(R (R Z4857 u8 8) u72 72),Z524,Z524⟩,⟨Z1356,Z6047,Z1356,Z1356⟩,⟨Z2156,Z6718,Z2156,Z2156⟩,⟨(R u124 Z3087 124),Z7516,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5093,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),Z6218,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z6849 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3386,(R Z7612 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,Z7754,(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z5566,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,Z6440,Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z7152 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4779 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1200,Z5797,Z1200,Z1200⟩,⟨Z1924,Z6584,Z1924,Z1924⟩,⟨(R u56 Z2859 56),Z7335,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z548,(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),Z548,Z548⟩,⟨Z1388,Z6082,Z1388,Z1388⟩,⟨Z2196,(R Z6772 u108 108),Z2196,Z2196⟩,⟨(R Z3182 u64 64),Z7534,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z750,(R (R Z5157 u39 39) u103 103),Z750,Z750⟩,⟨(R u29 Z1502 29),Z6258,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z6871,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3471,Z7644,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z182,Z3876,Z7785,Z182⟩,⟨Z1122,Z5618,Z1122,Z1122⟩,⟨(R (R Z1812 u97 97) u103 103),Z6476,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2626,Z7215,Z2626,Z2626⟩⟩,⟨⟨Z472,(R (R Z4814 u8 8) u72 72),Z472,Z472⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5966,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1966,(R Z6630 u108 108),Z1966,Z1966⟩,⟨(R Z2970 u60 60),Z7371,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z569,(R (R Z4971 u39 39) u103 103),Z569,Z569⟩,⟨Z1410,Z6134,Z1410,Z1410⟩,⟨(R Z2238 u108 108),Z6807,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7553,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5260 u39 39) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1535 93),Z6350,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),Z6965,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3596,Z7665,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z7673,(R u1 Z9 1)⟩,⟨Z883,(R (R Z5285 u39 39) u103 103),Z883,Z883⟩,⟨(R u29 Z1555 29),Z6358,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6978,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3881,(R Z7800 u108 108),(R (R Z193 u72 72) u84 84)⟩,⟨Z1131,Z5633,Z1131,Z1131⟩,⟨Z1818,Z6486,Z1818,Z1818⟩,⟨(R (R Z2677 u84 84) u120 120),Z7230,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z483,(R (R Z4819 u8 8) u72 72),Z483,Z483⟩,⟨(R u93 Z1286 93),Z5980,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,(R Z6640 u108 108),Z1972,Z1972⟩,⟨(R u124 Z2983 124),Z7383,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z574,Z4995,Z574,Z574⟩,⟨(R u20 Z1415 20),Z6146,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2244,Z6812,Z2244,Z2244⟩,⟨Z3317,Z7562,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,Z7703,(R u1 Z41 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z5462,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1593 93),Z6382,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z7039,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4745 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1147,Z5715,Z1147,Z1147⟩,⟨Z1834,Z6522,Z1834,Z1834⟩,⟨Z2770,Z7260,Z2770,Z2770⟩⟩,⟨⟨Z505,(R (R Z4842 u8 8) u72 72),Z505,Z505⟩,⟨Z1343,Z6012,Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z6680,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3029 124),Z7504,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5034 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1452 124),Z6194,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2303 45),Z6834,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3355,Z7588,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z7738,Z88⟩,⟨(R u20 Z1002 20),Z5531,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1733 u33 33),Z6418,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2552 113),Z7108,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,(R (R Z4766 u8 8) u72 72),Z300,Z300⟩,⟨Z1183,(R (R Z5753 u39 39) u103 103),Z1183,Z1183⟩,⟨(R Z1866 u108 108),Z6558,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7313 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z535,(R (R Z4866 u8 8) u72 72),Z535,Z535⟩,⟨Z1363,Z6056,Z1363,Z1363⟩,⟨Z2179,Z6742,Z2179,Z2179⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7522,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u16 Z684 16),Z5116,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1491 93),Z6228,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z6856 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3420,Z7620,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,Z7770,(R u65 Z126 65)⟩,⟨Z1095,Z5592,Z1095,Z1095⟩,⟨(R Z1763 u97 97),Z6454,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2591 49),Z7202,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z429,(R (R Z4801 u8 8) u72 72),Z429,Z429⟩,⟨(R u56 (R u20 Z1208 20) 56),(R (R Z5818 u39 39) u103 103),(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z1943,Z6594,Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z7344,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,(R (R Z4889 u8 8) u72 72),Z557,Z557⟩,⟨Z1395,Z6094,Z1395,Z1395⟩,⟨Z2211,Z6794,Z2211,Z2211⟩,⟨Z3211,Z7540,Z3211,Z3211⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5170 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1507 29),Z6270,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),Z6918,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3500,(R Z7653 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7680,(R u65 Z20 65)⟩,⟨Z927,(R (R Z5423 u39 39) u103 103),Z927,Z927⟩,⟨(R u29 Z1565 29),Z6365,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2456 u64 64),Z6992,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3885,Z7808,(R u1 Z207 1)⟩,⟨Z1135,Z5654,Z1135,Z1135⟩,⟨Z1822,Z6498,Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z7236,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,(R (R Z4826 u8 8) u72 72),Z489,Z489⟩,⟨(R u93 Z1299 93),Z5988,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1976,(R Z6648 u108 108),Z1976,Z1976⟩,⟨(R u124 Z2987 124),Z7490,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z578 16),Z5005,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u20 Z1421 20),Z6156,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2251,Z6818,Z2251,Z2251⟩,⟨Z3321,Z7570,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R Z7714 u108 108),(R u1 Z45 1)⟩,⟨(R u20 Z990 20),(R (R Z5473 u39 39) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u16 Z1623 16),Z6390,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2523 49),Z7083,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,(R (R Z4751 u8 8) u72 72),Z282,Z282⟩,⟨Z1158,Z5724,Z1158,Z1158⟩,⟨Z1838,Z6534,Z1838,Z1838⟩,⟨(R Z2782 u120 120),(R Z7272 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z509,(R (R Z4848 u8 8) u72 72),Z509,Z509⟩,⟨Z1348,Z6020,Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6684,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3035 124),Z7508,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5046,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),Z6204,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6840,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,(R Z7598 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,Z7743,(R u1 Z92 1)⟩,⟨(R u20 Z1006 20),Z5541,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1737 u33 33),Z6426,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2556 113),(R Z7130 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4771 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1193,(R (R Z5767 u39 39) u103 103),Z1193,Z1193⟩,⟨(R Z1870 u108 108),Z6570,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2844 56),Z7317,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z541,(R (R Z4870 u8 8) u72 72),Z541,Z541⟩,⟨Z1374,Z6066,Z1374,Z1374⟩,⟨(R Z2184 u108 108),(R Z6757 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7526,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z5125,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1495 93),Z6244,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z6861,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3430,Z7634,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3857,(R Z7776 u108 108),(R u65 Z130 65)⟩,⟨Z1109,Z5601,Z1109,Z1109⟩,⟨(R (R Z1788 u33 33) u39 39),Z6462,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),Z7206,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 Z1216 56),(R (R Z5830 u39 39) u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1951,Z6606,Z1951,Z1951⟩,⟨(R u113 Z2934 113),Z7351,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,Z4911,Z562,Z562⟩,⟨Z1402,Z6118,Z1402,Z1402⟩,⟨Z2230,Z6798,Z2230,Z2230⟩,⟨(R Z3235 u64 64),Z7544,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z781 16),Z5223,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1527 93),Z6278,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),Z6949,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3528,Z7657,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7690 u108 108),(R u65 Z28 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z5434,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u29 Z1569 29),Z6369,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z7003,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4736 u8 8) u72 72),(R Z7819 u108 108),(R u65 Z232 65)⟩,⟨Z1139,Z5662,Z1139,Z1139⟩,⟨Z1826,(R Z6506 u108 108),Z1826,Z1826⟩,⟨Z2731,(R Z7241 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z497,(R (R Z4831 u8 8) u72 72),Z497,Z497⟩,⟨Z1322,Z5996,Z1322,Z1322⟩,⟨(R u56 Z2047 56),Z6660,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,(R Z7494 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z5013 u39 39) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u20 Z1430 20),Z6178,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2263 u60 60),(R Z6822 u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3326,Z7576,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,Z7720,(R u65 Z65 65)⟩,⟨(R u20 Z994 20),(R (R Z5482 u39 39) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1643,Z6402,Z1643,Z1643⟩,⟨(R u49 Z2527 49),Z7087,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z292,(R (R Z4756 u8 8) u72 72),Z292,Z292⟩,⟨Z1172,(R (R Z5730 u39 39) u103 103),Z1172,Z1172⟩,⟨Z1850,(R Z6542 u108 108),Z1850,Z1850⟩,⟨(R Z2786 u120 120),Z7284,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z513,(R (R Z4852 u8 8) u72 72),Z513,Z513⟩,⟨Z1353,Z6038,Z1353,Z1353⟩,⟨Z2150,Z6696,Z2150,Z2150⟩,⟨(R u124 Z3082 124),Z7513,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5088,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1483 29),Z6212,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z6844,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,Z7603,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R Z7749 u108 108),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1752,Z6434,Z1752,Z1752⟩,⟨(R u49 Z2576 49),Z7139,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1197,(R (R Z5791 u39 39) u103 103),Z1197,Z1197⟩,⟨(R u109 Z1906 109),Z6578,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2852 56),Z7323,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z545,(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),Z545,Z545⟩,⟨Z1382,(R Z6074 u108 108),Z1382,Z1382⟩,⟨(R Z2188 u108 108),Z6766,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3179 u64 64),Z7531,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z722,Z5146,Z722,Z722⟩,⟨(R u93 Z1499 93),Z6252,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R Z6867 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,Z7638,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3873,(R Z7780 u108 108),(R u20 Z161 20)⟩,⟨Z1118,Z5608,Z1118,Z1118⟩,⟨Z1800,Z6470,Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z7210,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,(R (R Z4811 u8 8) u72 72),Z459,Z459⟩,⟨(R (R Z1249 u84 84) u120 120),Z5958,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1961,Z6616,Z1961,Z1961⟩,⟨Z2952,Z7364,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z566 16),Z4931,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1407,Z6126,Z1407,Z1407⟩,⟨Z2235,Z6803,Z2235,Z2235⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7549 u108 108),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u16 Z789 16),Z5234,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1532 93),Z6286,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z6953,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3572,Z7662,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3651,(R Z7698 u108 108),(R u1 Z37 1)⟩,⟨(R Z962 u17 17),Z5442,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1583 93),(R Z6374 u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),(R Z7016 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z255,(R (R Z4740 u8 8) u72 72),Z7833,Z255⟩,⟨Z1143,(R (R Z5686 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1830,Z6514,Z1830,Z1830⟩,⟨(R u56 Z2749 56),Z7249,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z501,(R (R Z4838 u8 8) u72 72),Z501,Z501⟩,⟨Z1335,(R Z6004 u108 108),Z1335,Z1335⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6668,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3023 u60 60),Z7499,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z593,Z5024,Z593,Z593⟩,⟨Z1445,Z6186,Z1445,Z1445⟩,⟨(R Z2267 u60 60),Z6829,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3333,(R Z7581 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3730,(R Z7734 u108 108),(R u65 Z69 65)⟩,⟨(R u20 Z998 20),Z5521,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z7092,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1179,Z5736,Z1179,Z1179⟩,⟨Z1857,Z6550,Z1857,Z1857⟩,⟨Z2831,Z7309,Z2831,Z2831⟩⟩,⟨⟨Z525,(R (R Z4858 u8 8) u72 72),Z525,Z525⟩,⟨Z1357,Z6048,Z1357,Z1357⟩,⟨Z2159,Z6725,Z2159,Z2159⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7517,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5094 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z6220,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z6850,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3390,(R Z7613 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,Z7755,(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z5571,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u97 97),Z6442,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2586 49),Z7158,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4782 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1201,Z5800,Z1201,Z1201⟩,⟨Z1925,Z6586,Z1925,Z1925⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7336 u108 108),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z550,(R (R (R (R Z4882 u8 8) u39 39) u72 72) u103 103),Z550,Z550⟩,⟨Z1389,Z6084,Z1389,Z1389⟩,⟨Z2197,Z6773,Z2197,Z2197⟩,⟨Z3183,Z7535,Z3183,Z3183⟩⟩,⟨⟨Z768,Z5158,Z768,Z768⟩,⟨(R u29 Z1503 29),Z6260,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z6872,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3472,(R Z7645 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3877,Z7788,(R (R Z188 u72 72) u84 84)⟩,⟨Z1124,Z5623,Z1124,Z1124⟩,⟨(R (R Z1813 u97 97) u103 103),Z6478,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2628,Z7218,Z2628,Z2628⟩⟩,⟨⟨Z475,(R (R Z4815 u8 8) u72 72),Z475,Z475⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5968,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1967,(R Z6632 u108 108),Z1967,Z1967⟩,⟨(R u124 Z2973 124),Z7375,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4980,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1411,Z6136,Z1411,Z1411⟩,⟨(R Z2239 u108 108),Z6808,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7554,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z5269 u39 39) u103 103),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1536 93),Z6351,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z6971,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3613,(R Z7667 u108 108),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36958 ok36958)
