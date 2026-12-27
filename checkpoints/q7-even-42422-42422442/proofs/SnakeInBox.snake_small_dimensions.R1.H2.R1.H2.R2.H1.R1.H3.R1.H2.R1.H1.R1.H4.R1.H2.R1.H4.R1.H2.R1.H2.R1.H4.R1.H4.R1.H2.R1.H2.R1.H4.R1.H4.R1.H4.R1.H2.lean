import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s33994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 9002902928456405270596) (lf 57349)) (node (lf 57727112241161) (lf 1117009263874179139) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 9150395803058917769260) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 1044943975603830854) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 7895990169053459496976) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707800064226900869260) (lf 7379562419573154644020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 860209) (lf 135247849521160) (lf 860209) (lf 860209))) (node (node (lf 97316511015053) (lf 783713199668355102) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638579221) (lf 7084333436405832597532) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577650899) (lf 9150548943038434689100) (lf 16577650899) (lf 16577650899)) (node (lf 8121147497) (lf 8560081961807954444302) (lf 8121147497) (lf 8121147497))) (node (node (lf 1843345) (lf 1116988373153112110) (lf 1843345) (lf 1843345)) (node (lf 1466523) (lf 8264961087021922041886) (lf 1466523) (lf 1466523)) (node (lf 1843409) (lf 107762541953044) (lf 1843409) (lf 1843409)) (node (lf 3408145) (lf 8707655926492527198244) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597575) (lf 3342663) (lf 9076861042636729712710) (lf 1597575)) (node (lf 128104984289445) (lf 1135043458626453624) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486466154191170060422) (lf 8265096202707324796972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 1108015261108060268) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 878301992559493136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 9297978747454954586128) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 9298276004821570879540) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 1062977062656868360) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801122323) (lf 1134996726899245086) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098981675319574692) (lf 7379562406379015110684) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843401) (lf 85221680726024) (lf 1843401) (lf 1843401)) (node (lf 114852565098911132447113276) (lf 1062946276330831892) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88253503491431971867082756) (lf 878307492667850806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559197) (lf 9298122870339612098590) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 792723704772952100) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 792724797640802342) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 6641539514444890226704) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 7527091332868290822190) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127590605) (lf 91262015422472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7527046286980976582788) (lf 1116971880478695440) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 26941055115281) (lf 9298077826646756917264) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724066449) (lf 9150593966940080570422) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641074869) (lf 8707655913298387664908) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 253979) (lf 1116985077504344104) (lf 253979) (lf 253979)) (node (lf 1107989974220161190) (lf 9298113862040845713436) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728667) (lf 85221546557452) (lf 1728667) (lf 1728667)) (node (lf 1024097) (lf 891809487940616214) (lf 1024097) (lf 1024097))) (node (node (lf 8412526037914533249156) (lf 1008911880586788928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 9150368779262130241576) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 936839992360697894) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 9076861025044543668262) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 6420241635954756255760) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 8265060175009817395246) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 891803990382395400) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745353871) (lf 900827138327379996) (lf 11745353871) (lf 11745353871)) (node (lf 106114751766673) (lf 7895918118056491204636) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200348022960848916) (lf 8265105220901695832128) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13798705064517816729654) (lf 936826793187524622) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 10551960982613777399830) (lf 1116987273641484332) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11511308765289750364200) (lf 7895981169550786134046) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980386013) (lf 738675560569667598) (lf 16980386013) (lf 16980386013)) (node (lf 3449251) (lf 1107994367903711254) (lf 3449251) (lf 3449251))) (node (node (lf 127005875298439) (lf 1135017070347386952) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 8265096200508301541416) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1107982275759226928) (lf 7047274535) (lf 7047274535)) (node (lf 3391797) (lf 1044942872669356088) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286727) (lf 3547567) (lf 9002947964452679057476) (lf 286727)) (node (lf 31338833158153) (lf 1008923977362178134) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 7379562415175108132908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 1107994370387132486) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 24740152582155) (lf 734172510832263184) (lf 24740152582155) (lf 24740152582155)) (node (lf 34637770711055) (lf 6715425569931664982032) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415751) (lf 9298023803242437673012) (lf 14027415751) (lf 14027415751)) (node (lf 1990771) (lf 1062957271447273480) (lf 1990771) (lf 1990771))) (node (node (lf 114910844559503) (lf 864777994370547742) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864357) (lf 9150368772665060474908) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101255893) (lf 9150593983432754987092) (lf 15101255893) (lf 15101255893)) (node (lf 66528306077753) (lf 1098956382189060110) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 7896071241543333707806) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 129752774836244) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 1044925280483213348) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3457357) (lf 9003074071839315427408) (lf 1597587)) (node (lf 127554691580068) (lf 6641530507245635469328) (lf 127554691580068) (lf 127554691580068)) (node (lf 40136939708425) (lf 9298122878036193493036) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1062926485121237000) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 900809545336029200) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715651726) (lf 8265006115321614434320) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223437) (lf 9150449851752004452406) (lf 6510223437) (lf 6510223437)) (node (lf 112434676557187077582258228) (lf 1099008059235991560) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10182836931262867980292) (lf 783718705078321192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772796951) (lf 8265006121918684200988) (lf 31339772796951) (lf 31339772796951)) (node (lf 778333) (lf 91269867290632) (lf 778333) (lf 778333)) (node (lf 139104597409980) (lf 1044943972181000212) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 88255274414894044026257412) (lf 1008906378532118582) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 6420241649148895789096) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 936838887815544859) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 8781442903887011250214) (lf 3440927) (lf 3440927)))) (node (node (node (lf 107763146522757) (lf 3375457) (lf 107763146522757) (lf 107763146522757)) (node (lf 59926403915789) (lf 7822131135164449013776) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 9150404811357684154414) (lf 15638012101) (lf 15638012101)) (node (lf 1135037413930598604) (lf 114354578178056) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 25840603766799) (lf 734173611149213724) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288702993) (lf 8265105194513416765456) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 7822320312737077985344) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040563618513108) (lf 7674728317161321299980) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269899) (lf 810742501865848876) (lf 1269899) (lf 1269899)) (node (lf 1107989974220161190) (lf 9150593952646429409308) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321749) (lf 792718755963994124) (lf 6510321749) (lf 6510321749)) (node (lf 991297) (lf 107756703383574) (lf 991297) (lf 991297))) (node (node (lf 30239724199943) (lf 1116998268757762112) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292319) (lf 8264952085320225423400) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 1107976778201088038) (lf 15638241477) (lf 15638241477)) (node (lf 3375401) (lf 1062946276330897456) (lf 3375401) (lf 3375401)))) (node (node (node (lf 22541129293831) (lf 3277173) (lf 22541129293831) (lf 22541129293831)) (node (lf 103915460010125) (lf 7379472327789397770256) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 9150539919346505515054) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976881) (lf 1098969576328445960) (lf 7449976881) (lf 7449976881))) (node (node (lf 26939175854093) (lf 963856087936163868) (lf 26939175854093) (lf 26939175854093)) (node (lf 797232803100295312) (lf 6346436651858344083484) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443416787) (lf 9298167925027583557696) (lf 16443416787) (lf 16443416787)) (node (lf 136905775538359) (lf 1107963581577740302) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1302673) (lf 878301994572759086) (lf 1302673) (lf 1302673)) (node (lf 499755) (lf 6641611579735509680158) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 85221681070094) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 1098992666072973334) (lf 3178761) (lf 3178761))) (node (node (lf 8486322021408760414342) (lf 1008918473160097859) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 9298167911833444024360) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 127553751547960) (lf 7986798663) (lf 7986798663)) (node (lf 3408183) (lf 1044943972181000248) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 9076861041537218084932) (lf 1106053)) (node (lf 57728186064937) (lf 1117015863829921888) (lf 57728186064937) (lf 57728186064937)) (node (lf 12027664485213765386246) (lf 9298023798844391161900) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835670185) (lf 1098992668690514000) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 15944059559941) (lf 756694357259911184) (lf 15944059559941) (lf 15944059559941)) (node (lf 91277957880799342247591950) (lf 7822230214356251344912) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040681671) (lf 9150485879449511854132) (lf 16040681671) (lf 16040681671)) (node (lf 16443662547) (lf 1044943972181000200) (lf 16443662547) (lf 16443662547))) (node (node (lf 14027202705) (lf 954870333990141982) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 7896017197248293535772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843415) (lf 9298167937122211463254) (lf 1843415) (lf 1843415)) (node (lf 16712130805) (lf 9076861011850404134926) (lf 16712130805) (lf 16712130805))) (node (node (lf 1351843) (lf 963877534721294388) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 9150485867354883948574) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 96767425511446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162391) (lf 8560181053094384680996) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 9076870070726705397868) (lf 1409359877)) (node (lf 3154485291) (lf 7526974222785304559632) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 6715425586424339398702) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389501029) (lf 792711602964119560) (lf 8389501029) (lf 8389501029))) (node (node (lf 112710479093893) (lf 918841536031588368) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189365777) (lf 7822320286348798918672) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750363153) (lf 9150485880549023481910) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641320629) (lf 76967290503180) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47830836371475) (lf 819747494782369827) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508503) (lf 8265042150715703230492) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 108862053597192) (lf 778315) (lf 778315)) (node (lf 16577847487) (lf 1108015258624950292) (lf 16577847487) (lf 16577847487))) (node (node (lf 99517145063557) (lf 900825483422752832) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 7527046293573482151976) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1062939682415673380) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1044926379994841126) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 6346436645261274316816) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679563) (lf 7896071250339426730030) (lf 1679563) (lf 1679563)) (node (lf 9298226494919463764140) (lf 90163711868936) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961448974183116652550) (lf 774708756574732316) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362477585) (lf 9298167898639304491024) (lf 4362477585) (lf 4362477585)) (node (lf 14295916691) (lf 9298059838636526469184) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 9076861010750892507148) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478020865789331144716) (lf 918828892922937388) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558569) (lf 6420223629252828135454) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 891797947766325260) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 891820483057057814) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564831) (lf 8264961092519480180776) (lf 1564831) (lf 1564831)) (node (lf 15906676901) (lf 882802294390292528) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 7674728336952530599984) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205138888510980100) (lf 3309943) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486564) (lf 8264916043329066860560) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 9298122879135705120814) (lf 121510062301381) (lf 121510062301381)) (node (lf 909393) (lf 1071953475719790600) (lf 909393) (lf 909393))) (node (node (lf 26939175837705) (lf 1008892084880957468) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 9297915703657241051164) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 9150539933640156676168) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 8560027918612425900046) (lf 16577880279) (lf 16577880279))) (node (node (lf 15101075615) (lf 900815593925050414) (lf 15101075615) (lf 15101075615)) (node (lf 1564861) (lf 8264925058224903012382) (lf 1564861) (lf 1564861)) (node (lf 9298167940976408625308) (lf 1044920335231418382) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3293449) (lf 747687701855387684) (lf 3293449) (lf 3293449))) (node (node (lf 31338833174565) (lf 1135019267223158860) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 7822203208151649861676) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 891820488761327684) (lf 16577798375) (lf 16577798375)) (node (lf 3211577) (lf 1098992666072973368) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 9076734941847163109446) (lf 1597573)) (node (lf 89464347790445215167578120) (lf 1135030259721961539) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 14430052551) (lf 7896125292435443646508) (lf 14430052551) (lf 14430052551)) (node (lf 9150634525732254580904) (lf 1099005862830047336) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42334217707533) (lf 783715955024183312) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524477583) (lf 7379517363785671557136) (lf 97318524477583) (lf 97318524477583)) (node (lf 130855844004038) (lf 8265096207105371308084) (lf 130855844004038) (lf 130855844004038)) (node (lf 1108019665060905138) (lf 1044949469739221000) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 5570224147) (lf 1008893184392585246) (lf 5570224147) (lf 5570224147)) (node (lf 103366241173668) (lf 7896026204447548293148) (lf 103366241173668) (lf 103366241173668)) (node (lf 16711950549) (lf 10402881556) (lf 16711950549) (lf 16711950549)) (node (lf 1024123) (lf 90163711868948) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 1116991671687995444) (lf 1351717) (lf 1351717)) (node (lf 8389107757) (lf 8265096195010743402526) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 127553751547926) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 9002947946860493013028) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 9150287701274697891856) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 9150395804158429397038) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792233005) (lf 108856348934152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7526974222789667537028) (lf 1008895936393117712) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719401) (lf 7822338300747308433424) (lf 3288719401) (lf 3288719401)) (node (lf 15101206733) (lf 8265096208204882935862) (lf 15101206733) (lf 15101206733)) (node (lf 139104933028053) (lf 7674584201973245181964) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10256632915856606773254) (lf 918826693899681832) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93696104730989123407855654) (lf 8265060165114212745244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 130852286480392) (lf 1810643) (lf 1810643)) (node (lf 1949886) (lf 891803990382395414) (lf 1949886) (lf 1949886))) (node (node (lf 125905692565637) (lf 918841539252813888) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228309039) (lf 7084333443002902364200) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 91263223513115) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 8560226090190170095654) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3260777) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577771) (lf 7527028265980833103888) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 7896107279136445759534) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648378493627318318) (lf 1062939679260966920) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 96217938911371) (lf 819744752848519196) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524526737) (lf 6641539521041959993372) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 9298077853035035983936) (lf 1744981) (lf 1744981)) (node (lf 65428660084791) (lf 792711602964185102) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 990895282651873420) (lf 1008900885470511148) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 66524816023605) (lf 6641602572536254922782) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241755165) (lf 1071941932861472780) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 936857579513495574) (lf 3293443) (lf 3293443))) (node (node (lf 100616656707719) (lf 963880284506996808) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575601) (lf 9298023796645367906344) (lf 12953575601) (lf 12953575601)) (node (lf 1892455) (lf 1044931878828441648) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 9002947953457562779696) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205152083120300036) (lf 3187075) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8707709976289488437388) (lf 7084333429808762830864) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 7379517383576880857140) (lf 130306960629957) (lf 130306960629957)) (node (lf 893009) (lf 114354578456584) (lf 893009) (lf 893009))) (node (node (lf 10035244958226898321416) (lf 1134996726765027356) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16308936883) (lf 7895981168451274506268) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672326) (lf 9298276015816687157320) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577650871) (lf 8560036925811680657422) (lf 16577650871) (lf 16577650871))) (node (node (lf 12953297041) (lf 1008901980485435427) (lf 12953297041) (lf 12953297041)) (node (lf 1564851) (lf 7896017198347805163550) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 90170355646484) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 9002758795676143108132) (lf 3162383) (lf 3162383))) (node (node (lf 26940786663433) (lf 963886881576763476) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115941660810297348) (lf 9297942734051098345516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1071964473856475204) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 1108015258624950328) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 9076689904751377694788) (lf 90117)) (node (lf 31339370061861) (lf 1135023662652096579) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747289221) (lf 9297969755648862617644) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1062958374113345606) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 8264925050528321617936) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 7527136372163099492404) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047094321) (lf 891820483057057800) (lf 7047094321) (lf 7047094321))) (node (node (lf 114908697059469) (lf 878300893987373086) (lf 114908697059469) (lf 114908697059469)) (node (lf 29140480991253) (lf 7822203199355556839452) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650887) (lf 9150593979034708475980) (lf 16577650887) (lf 16577650887)) (node (lf 8121147449) (lf 9076590795872761413646) (lf 8121147449) (lf 8121147449))) (node (node (lf 1843393) (lf 1116999921649516590) (lf 1843393) (lf 1843393)) (node (lf 1400987) (lf 9150404802561591132190) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 108862053597204) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 9002803831672416895012) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1204363) (lf 3342667) (lf 8707908152260916215888) (lf 1204363)) (node (lf 96768366002340) (lf 5829873768000938803216) (lf 96768366002340) (lf 96768366002340)) (node (lf 1646665) (lf 9298113870836938735660) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1099009161364930670) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 864780748316999696) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 7379562399781945344016) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 7379562420672666271798) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528305913909) (lf 1099005860212703240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004465157) (lf 1134993975838007326) (lf 29139004465157) (lf 29139004465157)) (node (lf 134153036538020) (lf 7527136358968959959068) (lf 134153036538020) (lf 134153036538020)) (node (lf 2040033) (lf 10402037768) (lf 2040033) (lf 2040033)) (node (lf 139104664527069) (lf 114354578456596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274414894044227608610) (lf 900827140072210486) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980123837) (lf 9150593953745941037086) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 90170355810340) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 7674638259462424887334) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 7084261372214724771856) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 7822239238048180518958) (lf 15638012103) (lf 15638012103)) (node (lf 139104127590573) (lf 3758276616) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 1116999919636250640) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 8265096187314162008080) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556881) (lf 9298167919530025418806) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664461525) (lf 936825693676175372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286299) (lf 1116999921246863400) (lf 1286299) (lf 1286299)) (node (lf 135252682399922) (lf 8265105201110486532124) (lf 135252682399922) (lf 135252682399922)) (node (lf 1663131) (lf 85221546573836) (lf 1663131) (lf 1663131)) (node (lf 1024065) (lf 936845484885409814) (lf 1024065) (lf 1024065))) (node (node (lf 8412526040113556504708) (lf 1008911876090257472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 7379508369780556333096) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 1044926383417786406) (lf 6778560549) (lf 6778560549)) (node (lf 3260711) (lf 882802288551723056) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511117) (lf 6641602564839673528336) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 9150503890549486485550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958063) (lf 936839987327189000) (lf 1958063) (lf 1958063))) (node (node (lf 6420178585566483398790) (lf 918823944650850332) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751733905) (lf 8264852999531353325596) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308438262509879316) (lf 9150548936441364922432) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13798700558169410289718) (lf 1044913185855029262) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551960982613777399822) (lf 1116999921515298860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11511308769138242404392) (lf 8264916051025648255006) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101304989) (lf 738668412469018638) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 1044949469739221014) (lf 3482023) (lf 3482023))) (node (node (lf 6715398561535624495238) (lf 954875276826345539) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 9298113868637915480104) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 107762541953080) (lf 7986864231) (lf 7986864231)) (node (lf 3424565) (lf 1062957271447273528) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3178821) (lf 9076734940747651481668) (lf 548871)) (node (lf 57728185999397) (lf 1117010363385823299) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 7896071249239915102252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915945) (lf 1044949473161969744) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42332338626571) (lf 711647908310794256) (lf 42332338626571) (lf 42332338626571)) (node (lf 61026049777679) (lf 7084360451406527102992) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730823) (lf 7527172400960118521908) (lf 16040730823) (lf 16040730823)) (node (lf 7986913395) (lf 1098986069003108360) (lf 7986913395) (lf 7986913395))) (node (node (lf 11879456909) (lf 878307491057238046) (lf 11879456909) (lf 11879456909)) (node (lf 64325255864341) (lf 9297942725255005323292) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711868629) (lf 9298167936022699835476) (lf 16711868629) (lf 16711868629)) (node (lf 8121032761) (lf 8560226076996030562318) (lf 8121032761) (lf 8121032761))) (node (node (lf 319523) (lf 864790088998453300) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 8265006123018195828766) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 130852286480404) (lf 843843) (lf 843843)) (node (lf 3195157) (lf 1062939679261130788) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 9076861048134287851600) (lf 7158066364012550996100)) (node (lf 127555161366694) (lf 6715317483540607893520) (lf 127555161366694) (lf 127555161366694)) (node (lf 57729796874311) (lf 9150593961442522431532) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071986469458493610) (lf 78066802081800) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112710479126669) (lf 900827137522073616) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959233624260750) (lf 9150449830861283524624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 9298023804341949300790) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187076642734132) (lf 1108015258624950280) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10182981059645083369476) (lf 878297596123529256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424767508531) (lf 9150449837458353291292) (lf 65424767508531) (lf 65424767508531)) (node (lf 761939) (lf 96767425511432) (lf 761939) (lf 761939)) (node (lf 139104597278908) (lf 1044949469739221012) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 99517413531813) (lf 1008913531129298998) (lf 99517413531813) (lf 99517413531813)) (node (lf 12684992669) (lf 6641602578033813061672) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 936838892849070116) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 9002803832771928522790) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 8264852992934283558928) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638077641) (lf 9297978763947629002798) (lf 15638077641) (lf 15638077641)) (node (lf 1135037413930598572) (lf 127550328324104) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737416572945) (lf 9150548910053085855760) (lf 35737416572945) (lf 35737416572945)) (node (lf 7718232147) (lf 7896107289032050409536) (lf 7718232147) (lf 7718232147)) (node (lf 9298276040563618513076) (lf 8560181039900245147660) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1286173) (lf 864785697394393132) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 9298167905236374257692) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 792710508485935116) (lf 6510321741) (lf 6510321741)) (node (lf 8120967233) (lf 108856349229078) (lf 8120967233) (lf 8120967233))) (node (node (lf 56628540203047) (lf 1116999922857476160) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564855) (lf 9297969753449839362088) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 96760781733915) (lf 15638241445) (lf 15638241445)) (node (lf 3424553) (lf 1071953475719856176) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133315338247) (lf 3309941) (lf 40133315338247) (lf 40133315338247)) (node (lf 130304812884133) (lf 7527046280379342618640) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 9298113871936450363438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909417) (lf 96760781733896) (lf 909417) (lf 909417))) (node (node (lf 44531361898509) (lf 963877533110681628) (lf 44531361898509) (lf 44531361898509)) (node (lf 864788446912544912) (lf 7527028272577902870556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16443482325) (lf 9298276011418640646208) (lf 16443482325) (lf 16443482325)) (node (lf 16712130791) (lf 6125057700878335901710) (lf 16712130791) (lf 16712130791))) (node (node (lf 1581215) (lf 864786796906020910) (lf 1581215) (lf 1581215)) (node (lf 516139) (lf 7084333437505344225310) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 882790748645785614) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 1108013059601661974) (lf 3211529) (lf 3211529))) (node (node (lf 8486322024707295297670) (lf 1008918479804039244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 9298275998224501112872) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 127551604064312) (lf 7986798631) (lf 7986798631)) (node (lf 3424567) (lf 1098987168514752568) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 8560226107782356140102) (lf 1138821)) (node (lf 57727649128457) (lf 1117015860944044099) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027736542807803314182) (lf 7527172396562072010796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117020816129425608) (lf 1107999867945271376) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42332338626565) (lf 756683906732064784) (lf 42332338626565) (lf 42332338626565)) (node (lf 91277957943850287122169870) (lf 8264952072126085890064) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13624729743) (lf 7896125296833490157620) (lf 13624729743) (lf 13624729743)) (node (lf 16443662515) (lf 1062958370958917640) (lf 16443662515) (lf 16443662515))) (node (node (lf 936845489248256140) (lf 963857187447791646) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025196665124454420) (lf 8264952078723155656732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761481) (lf 9298276023513268551766) (lf 1761481) (lf 1761481)) (node (lf 16712130793) (lf 3758276628) (lf 16712130793) (lf 16712130793))) (node (node (lf 1368227) (lf 1008905283517022260) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 7896125284738862252062) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 107762541953046) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 8560226089090658467876) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 9076897092324469669996) (lf 2483101701)) (node (lf 3154468875) (lf 7822122127965194256400) (lf 3154468875) (lf 3154468875)) (node (lf 44535120437257) (lf 7084360467899201519662) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501005) (lf 78069083783176) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835717) (lf 954852740864573456) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719405) (lf 7896107262643771342864) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 9298059833138968330294) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 792710503452540940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832446984211) (lf 864783498371137576) (lf 47832446984211) (lf 47832446984211)) (node (lf 30239992635415) (lf 9150485866255372320796) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007711) (lf 114359611817992) (lf 1007711) (lf 1007711)) (node (lf 2015470) (lf 891802890870751254) (lf 2015470) (lf 2015470))) (node (node (lf 125906229469349) (lf 900827140743299136) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 8264916056523206393896) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1071946881670430756) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 1062940778772758566) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307602444) (lf 6420223621556246741008) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772262603) (lf 8265006131814288850990) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 891802890870751240) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9731956875) (lf 783712100156727324) (lf 9731956875) (lf 9731956875)) (node (lf 91880723694654925561987088) (lf 9298275985030361579536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16309215443) (lf 7896125303430559924288) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040562678857908) (lf 936826793187508238) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10478164998020038606868) (lf 918841537910636588) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 66524816023607) (lf 7379454321087469649950) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369941) (lf 936833944040112140) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 936856480001851414) (lf 3219847) (lf 3219847))) (node (node (lf 100617059377319) (lf 918844280247222307) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581121) (lf 9150404808059149271080) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 891809493645049904) (lf 16443547845) (lf 16443547845)) (node (lf 3506477) (lf 7674737344151785357360) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79791760605864921497911300) (lf 3342711) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 9150359758868735950864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 9150593962542034059310) (lf 130306155323589) (lf 130306155323589)) (node (lf 909361) (lf 1098975073886666760) (lf 909361) (lf 909361))) (node (node (lf 44531361882121) (lf 1008913529384468508) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691421747) (lf 6420241642551826022428) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 9150548940839411433544) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880247) (lf 6494001589552452780046) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286289) (lf 900815587818102830) (lf 1286289) (lf 1286289)) (node (lf 1548467) (lf 9150368773764572102686) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1062934733740933134) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 7674593222366639472676) (lf 3326217) (lf 3326217))) (node (node (lf 22542605918217) (lf 1135019264605519939) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 7895990184446622285868) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 936856485035114564) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 1062977062656868408) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 8707908146763358076998) (lf 1138823)) (node (lf 97318121824421) (lf 1135030264486920288) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 8265060173910305767468) (lf 13490512007) (lf 13490512007)) (node (lf 1117020816129196200) (lf 1108013062084804712) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 42333143932933) (lf 810737552788455440) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403519221927) (lf 7527091316375616405520) (lf 131403519221927) (lf 131403519221927)) (node (lf 114362766901390) (lf 8265105214304626065460) (lf 114362766901390) (lf 114362766901390)) (node (lf 2007157) (lf 1062963868517138440) (lf 2007157) (lf 2007157))) (node (node (lf 115460667555987) (lf 1008913529518686238) (lf 115460667555987) (lf 115460667555987)) (node (lf 1098981675319574692) (lf 8264961085922410414108) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843413) (lf 129752774959212) (lf 1843413) (lf 1843413)) (node (lf 1007731) (lf 936838887815544852) (lf 1007731) (lf 1007731))) (node (node (lf 29140078370853) (lf 1135006070465912884) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107741) (lf 9150539910550412492830) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 129752774836246) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 9076734923155465437220) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 9297861653864642740240) (lf 15772000427) (lf 15772000427)) (node (lf 13490512069) (lf 9297969756748374245422) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639757) (lf 114354578161672) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7527046280383705464964) (lf 1008885487811190800) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622097) (lf 7896125277042280857616) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027432081) (lf 9150539923744552026166) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 8707601870102859120652) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10256777044238822162438) (lf 954855490918711336) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730989123407855638) (lf 9150503880653881835548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 134150821412872) (lf 1810635) (lf 1810635)) (node (lf 16510730430) (lf 936839987327189014) (lf 16510730430) (lf 16510730430))) (node (node (lf 6641602578041397330052) (lf 954868679756505152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 7379481348182792060968) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 91269867438118) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 8707800042780114944038) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125925) (lf 8264898028930557345808) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 8265042160611307880494) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958123) (lf 1098968476816801800) (lf 1958123) (lf 1958123))) (node (node (lf 10671480971) (lf 819740898585133084) (lf 10671480971) (lf 10671480971)) (node (lf 106114751783081) (lf 7084261378811794538524) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995510293) (lf 8265096213702441074752) (lf 51132995510293) (lf 51132995510293)) (node (lf 13798705064518622167094) (lf 78069083848718) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 1302559) (lf 1008900880973979692) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 7084324430306089467934) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369885) (lf 1098963530625744908) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 1044943972181000214) (lf 3318163) (lf 3318163))) (node (node (lf 127004935774343) (lf 1008916280780783688) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559217) (lf 9150485872852442087464) (lf 12953559217) (lf 12953559217)) (node (lf 7449944167) (lf 1062946279485440048) (lf 7449944167) (lf 7449944167)) (node (lf 3506479) (lf 8781695110963702595632) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 7379481334988652527632) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 8264961099116549947444) (lf 130305886822541) (lf 130305886822541)) (node (lf 892977) (lf 127550328602632) (lf 892977) (lf 892977))) (node (node (lf 10035389090457605750796) (lf 756694358199435294) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929043885775664726162) (lf 8264916049926136627228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12617996332616565440534) (lf 8265096220299510841420) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9150697582724241866934) (lf 8707610878401625505806) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15100780689) (lf 1008901984982138926) (lf 15100780689) (lf 15100780689)) (node (lf 1564843) (lf 8264952079822667284510) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 96767425511444) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211535) (lf 792723698129174564) (lf 3211535) (lf 3211535))) (node (node (lf 57727649128487) (lf 1008922875703066708) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 7084360466799689891884) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 1098986071620747332) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 7674737355146901635140) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 8560226106682844512324) (lf 155653)) (node (lf 26940786647049) (lf 1008923975214694486) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 7084369473998944649260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121032745) (lf 1071965573368102982) (lf 8121032745) (lf 8121032745))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 9150368766067990708240) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 8265006135112823734324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 663601) (lf 936856480001851400) (lf 663601) (lf 663601))) (node (node (lf 11879456911) (lf 878301993499017246) (lf 11879456911) (lf 11879456911)) (node (lf 64324987412517) (lf 7895990175650529263644) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 9298167931624653324364) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 936826793187803150) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15101075601) (lf 1135002774548742190) (lf 15101075601) (lf 15101075601)) (node (lf 855787295240175770) (lf 7379562407478526738462) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 942181) (lf 114359611818004) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 882795691481956388) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3391821) (lf 9003056057440805912656) (lf 1335435)) (node (lf 1044931881915957412) (lf 6346382602065745772560) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 1108016360619688046) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049483) (lf 864770297789153296) (lf 95118293049483) (lf 95118293049483)) (node (lf 7010555477762724118670) (lf 7527136352371890192400) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448841) (lf 7527136373262611120182) (lf 5436448841) (lf 5436448841)) (node (lf 68727329300533) (lf 1108013059601661960) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46732801187861) (lf 1135014319085289502) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 7822284264148849655836) (lf 1499191) (lf 1499191)) (node (lf 2040009) (lf 10402054152) (lf 2040009) (lf 2040009)) (node (lf 139104127525053) (lf 127550328602644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274378863047984037892) (lf 918834384642531382) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 9298167906335885885470) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 882795697320525860) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 8560081975002093977638) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 7379409277394614468624) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399365) (lf 7896026214343152943150) (lf 14027399365) (lf 14027399365)) (node (lf 130307497500845) (lf 107756703105032) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 17043571204107) (lf 1134996725959720976) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416605713) (lf 9150539902853831098384) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229187940496) (lf 9298276005921082507318) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664461493) (lf 1044912086343680012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302683) (lf 1134999476013858856) (lf 1302683) (lf 1302683)) (node (lf 135252212596902) (lf 9150548916650155622428) (lf 135252212596902) (lf 135252212596902)) (node (lf 120960373571738) (lf 738675560435449868) (lf 120960373571738) (lf 120960373571738)) (node (lf 8389402689) (lf 1062946276330831894) (lf 8389402689) (lf 8389402689))) (node (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 7527082322370501181480) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 1062940781927301158) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 936845484885475376) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 6715389541134645952528) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344237589254090412032012) (lf 7896161322331974303790) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909421) (lf 1044926379994693640) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 918841536836894748) (lf 1187857) (lf 1187857)) (node (lf 7084346957107568115856) (lf 9150296715071022415900) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 102762974726246480931749908) (lf 9298122889031309770816) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130803) (lf 1071934784021905422) (lf 16712130803) (lf 16712130803))) (node (node (lf 104464276209806) (lf 1135001675037114412) (lf 104464276209806) (lf 104464276209806)) (node (lf 11511308769138242388008) (lf 9150359766565317345310) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14832804045) (lf 747682759824424974) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 1062963868517138454) (lf 3514795) (lf 3514795))) (node (node (lf 8486322024707362447522) (lf 963882476215304259) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 8265105207707556298792) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 108862053597240) (lf 7449927751) (lf 7449927751)) (node (lf 3522869) (lf 1098986069003108408) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 8707908145663846449220) (lf 286739)) (node (lf 57727112224777) (lf 1135024762163740739) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 8265006130714777223212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899561) (lf 1062963871671484496) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 24740957888523) (lf 734173610343907344) (lf 24740957888523) (lf 24740957888523)) (node (lf 91276186993368266130636814) (lf 7379508356586416799760) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027382927) (lf 7822320306140008218676) (lf 14027382927) (lf 14027382927)) (node (lf 111830139851395719213236274) (lf 1107993268392067080) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14026940557) (lf 900827138461597726) (lf 14026940557) (lf 14026940557)) (node (lf 64324987297813) (lf 7084360458003596869660) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761493) (lf 9298276022413756923988) (lf 1761493) (lf 1761493)) (node (lf 13872496543863466164280) (lf 8707800029585975410702) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 352291) (lf 900827139937992756) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 9150449838557864919070) (lf 4362575901) (lf 4362575901)) (node (lf 843811) (lf 90170355646486) (lf 843811) (lf 843811)) (node (lf 3277077) (lf 7674728330355460833316) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3375445) (lf 9076897076931306881104) (lf 1089541)) (node (lf 127555161366692) (lf 7084252365015470014480) (lf 127555161366692) (lf 127555161366692)) (node (lf 44535120453641) (lf 9298167914032467279916) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 738668406630367240) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 918813493921341456) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 9298023783451228373008) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 7896107283534492270646) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028083) (lf 6124958620587021942796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981059645553156100) (lf 810740295393411107) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 31339772698647) (lf 9298023790048298139676) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 10402332680) (lf 761931) (lf 761931)) (node (lf 139104060407996) (lf 1062963868517138452) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 95119098552453) (lf 1116992771199623222) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091053) (lf 7084324435803647606824) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 936838890701586468) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 9076590809066900946982) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 9150296708473952649232) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747652) (lf 7379562416274619760686) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1067481769849749676) (lf 747687700647411720) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81604190059559036492267526) (lf 878288799225069596) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362477609) (lf 9298122862643030704144) (lf 4362477609) (lf 4362477609)) (node (lf 14430150867) (lf 8265042170506912530496) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618382004) (lf 8560226075896518934540) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 33537050976269) (lf 864785690951942188) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339772813353) (lf 9298275991627431346204) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402717) (lf 85221546852364) (lf 8389402717) (lf 8389402717)) (node (lf 794689) (lf 114354578456598) (lf 794689) (lf 794689))) (node (node (lf 88858040197222780681601030) (lf 1135012670153392192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819226783) (lf 7379517376979811090472) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 96767425577008) (lf 16443613413) (lf 16443613413)) (node (lf 3375405) (lf 1098975073886732336) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40134926016521) (lf 3211639) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 7822194185559232315408) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 8265105211006091182126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449944145) (lf 936845484885409800) (lf 7449944145) (lf 7449944145))) (node (node (lf 26939175854089) (lf 1008892084880695324) (lf 26939175854089) (lf 26939175854089)) (node (lf 864788446912512144) (lf 8264898035527627112476) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16443416773) (lf 8265060189303468556360) (lf 16443416773) (lf 16443416773)) (node (lf 16712130775) (lf 738668407972724750) (lf 16712130775) (lf 16712130775))) (node (node (lf 1843359) (lf 864786790463569966) (lf 1843359) (lf 1843359)) (node (lf 417835) (lf 7379481342685233922078) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 891797947900542990) (lf 14832738461) (lf 14832738461)) (node (lf 3227913) (lf 1108015258624950294) (lf 3227913) (lf 3227913))) (node (node (lf 1384489) (lf 1117004865827602499) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 6715398563727063498796) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 129752774836280) (lf 6912794663) (lf 6912794663)) (node (lf 3473719) (lf 1044949469739221048) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 8707800060372300988486) (lf 1204357)) (node (lf 57728185999369) (lf 1117015865977405536) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 9150485875051465343020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425576) (lf 1062977065811017832) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 24740957921293) (lf 774708755769425936) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 9150395787665754980368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040681615) (lf 8265060178308352278580) (lf 16040681615) (lf 16040681615)) (node (lf 16577880275) (lf 1098987168514752520) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 963877533244899358) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 9150395794262824747036) (lf 134702322573477) (lf 134702322573477)) (node (lf 2040023) (lf 9298276029010826690656) (lf 2040023) (lf 2040023)) (node (lf 16712114409) (lf 114354578178068) (lf 16712114409) (lf 16712114409))) (node (node (lf 1400995) (lf 1008905279020490804) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 8265060166213724373022) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 108862053597206) (lf 1925349) (lf 1925349)) (node (lf 3293463) (lf 8707800041680603316260) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 7181033515) (lf 7895909104260166680592) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 7896017207143898185774) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389500973) (lf 1044913185854963720) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552966797) (lf 963859940119330832) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622121) (lf 8265042144118633463824) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510223377) (lf 7896125297933001785398) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576181) (lf 6125057699778824273932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447049751) (lf 900812295390167080) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 7822338307344378200092) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 127553751547912) (lf 680011) (lf 680011)) (node (lf 16510730430) (lf 936838887815544854) (lf 16510730430) (lf 16510730430))) (node (node (lf 99517413499013) (lf 918839888039215168) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 6641611585233067819048) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1107975678689460260) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 1098969576328593446) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3178857) (lf 1543626759) (lf 1543626759)) (node (lf 97318390292645) (lf 7084306408210998558736) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 9150449847353957941294) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 936838887815544840) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 783715955829489692) (lf 9731956871) (lf 9731956871)) (node (lf 97318524526761) (lf 6346391615862070296604) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 8265060184905422045248) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 738668406630432782) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606860) (lf 963864884029186092) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 66524279136297) (lf 8264898036627138740254) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241820701) (lf 1044920335097200652) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 1044942872669356054) (lf 3227907) (lf 3227907))) (node (node (lf 96218610196615) (lf 918844288233209928) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362543153) (lf 7379562412976084877352) (lf 4362543153) (lf 4362543153)) (node (lf 16443547813) (lf 936845489918836784) (lf 16443547813) (lf 16443547813)) (node (lf 3359023) (lf 8560226095687728234544) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152082650513412) (lf 3424633) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709976289488486540) (lf 6641611572038928285712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 9298167915131978907694) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449747505) (lf 107756703383560) (lf 7449747505) (lf 7449747505))) (node (node (lf 44533509398541) (lf 1116978477548462108) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282405043) (lf 6641602571436743295004) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907479) (lf 9150593976835685220424) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577781975) (lf 747675607227482126) (lf 16577781975) (lf 16577781975))) (node (node (lf 1581213) (lf 963865983540813870) (lf 1581213) (lf 1581213)) (node (lf 1548459) (lf 6715425577628246376478) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1071941932995690510) (lf 6510338079) (lf 6510338079)) (node (lf 3195149) (lf 8560036937906308562980) (lf 3195149) (lf 3195149))) (node (node (lf 57727112241189) (lf 1135019269370642508) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 1044942876092203076) (lf 15638257831) (lf 15638257831)) (node (lf 3309881) (lf 1071984262045827128) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 9003056051943247773766) (lf 1204359)) (node (lf 128104447402149) (lf 1135043456478969976) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 9150503889449974857772) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020815994978472) (lf 1071986464089030764) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 42334217805837) (lf 819734300642795536) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221903) (lf 8264961079325340647440) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855844003982) (lf 9150593965840568942644) (lf 130855844003982) (lf 130855844003982)) (node (lf 68727329415221) (lf 1098992666072973320) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465171) (lf 1116979577060089886) (lf 29139004465171) (lf 29139004465171)) (node (lf 134153036538034) (lf 9150404801462079504412) (lf 134153036538034) (lf 134153036538034)) (node (lf 1745097) (lf 130852286586990) (lf 1745097) (lf 1745097)) (node (lf 2072701) (lf 91263223513108) (lf 2072701) (lf 2072701))) (node (node (lf 29140078338053) (lf 864791194952532022) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559221) (lf 9298113863140357341214) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 130852286480406) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 8707908128071660404772) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 6346391609265000529936) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 7084369475098456277038) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 127550328307720) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046286980976582794) (lf 1008913528579162128) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477615) (lf 8265060158517142978576) (lf 4362477615) (lf 4362477615)) (node (lf 14027399313) (lf 9298113876334496874550) (lf 14027399313) (lf 14027399313)) (node (lf 136905641205973) (lf 6494001588452941152268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269787) (lf 1008898686447255592) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 9298077833243826683932) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810587) (lf 135250333057032) (lf 1810587) (lf 1810587)) (node (lf 1024121) (lf 96760781733910) (lf 1024121) (lf 1024121))) (node (node (lf 8412526040113757855906) (lf 963875879145463872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 7895990182247599030312) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 882796796832153638) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 9002947947960004640806) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3342697) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511141) (lf 9150341744470226436112) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 9150485876150976970798) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 792724797103849480) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911367) (lf 864780749122306076) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751766697) (lf 7526983236581629083676) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327135043605) (lf 9150539929242110165056) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798705064518622036022) (lf 882783596853772302) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 34636696838159) (lf 1008913530458210348) (lf 34636696838159) (lf 34636696838159)) (node (lf 66524816023593) (lf 7379472335485979164702) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305045) (lf 85221680775182) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 1062958370958917654) (lf 3326211) (lf 3326211))) (node (node (lf 100617059360903) (lf 1117002666804314179) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304816) (lf 8265060171711282511912) (lf 106115624304816) (lf 106115624304816)) (node (lf 7986815079) (lf 1071953478740197424) (lf 7986815079) (lf 7986815079)) (node (lf 3244337) (lf 9076861030542101807152) (lf 3244337) (lf 3244337)))) (node (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (node (lf 26941189316623) (lf 7527055287578597376016) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 9150404814656219037748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315529777) (lf 129749620293640) (lf 7315529777) (lf 7315529777))) (node (node (lf 10035389090457605750792) (lf 774708756708950046) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1482805) (lf 9150359765465805717532) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 9150539935839179931724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 792711603501269006) (lf 2039929) (lf 2039929))) (node (node (lf 15101075613) (lf 1008901980485607470) (lf 15101075613) (lf 15101075613)) (node (lf 1564827) (lf 9150395795362336374814) (lf 1564827) (lf 1564827)) (node (lf 1843421) (lf 96765278027796) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 7674638258362913259556) (lf 3244303) (lf 3244303))) (node (node (lf 31338833174537) (lf 1008922871206674499) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 7527082324569524437036) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 1107993270875504708) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 8560181070686570725444) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 8707800059272789360708) (lf 90119)) (node (lf 57727649128485) (lf 1008923970718318659) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 8264961094718503436332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047028777) (lf 1098987171132375110) (lf 7047028777) (lf 7047028777))) (node (node (lf 15944059559947) (lf 123158389325859) (lf 15944059559947) (lf 15944059559947)) (node (lf 61026049810447) (lf 9297942718657935556624) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898083468) (lf 9150449850652492824628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577299093589848621104) (lf 1044942872669356040) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 14026940559) (lf 864780749256523806) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 8264925057125391384604) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254360342726) (lf 9298276018015710412876) (lf 135254360342726) (lf 135254360342726)) (node (lf 8121131065) (lf 1044913185855307790) (lf 8121131065) (lf 8121131065))) (node (node (lf 1008911880251736208) (lf 819754099167117364) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1548349) (lf 7527136360068471586846) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 127553751547924) (lf 827427) (lf 827427)) (node (lf 3490065) (lf 936838887815708708) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3440973) (lf 9076843033735778336848) (lf 1597579)) (node (lf 1044931881915957412) (lf 6420169578360718196752) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729259987013) (lf 9150548925446248644652) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 792710503452475400) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 900799095143424016) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715651750) (lf 7896071233846752313360) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 8265006136212335362102) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 1071986461069115400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801122309) (lf 774711505823563816) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339772796967) (lf 7896071240443822080028) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867253227720) (lf 90170355646472) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 139104597410012) (lf 936857579513495572) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 88255274414891845003001860) (lf 1008906383028650038) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058205) (lf 9298275992726942973982) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 891802896575283236) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 8707655927592038826022) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 7526983229984559317008) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 8264961095818015064110) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127393965) (lf 108856348950536) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 17043571204103) (lf 1134986279256612880) (lf 17043571204103) (lf 17043571204103)) (node (lf 4362477613) (lf 9298113855443775946768) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 7527172407557188288576) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 1062926485121597452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269907) (lf 783720904101576748) (lf 1269907) (lf 1269907)) (node (lf 135252682399910) (lf 9298122869240100470812) (lf 135252682399910) (lf 135252682399910)) (node (lf 1810525) (lf 747682759690207244) (lf 1810525) (lf 1810525)) (node (lf 991329) (lf 1107982273275625494) (lf 991329) (lf 991329))) (node (node (lf 30239724216359) (lf 1116998271643877440) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 7822230227550390878248) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 1071947981182058534) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 1044931877552980016) (lf 3326247) (lf 3326247)))) (node (node (node (lf 108862792384647) (lf 3506547) (lf 108862792384647) (lf 108862792384647)) (node (lf 130304007577741) (lf 7084324422609508073488) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 8265096203806836424750) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976913) (lf 1062940778772611080) (lf 7449976913) (lf 7449976913))) (node (node (lf 9346855575561) (lf 954870333855924252) (lf 9346855575561) (lf 9346855575561)) (node (lf 864788446912544936) (lf 9297870667660967264284) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916741) (lf 9150593972437638709312) (lf 14295916741) (lf 14295916741)) (node (lf 136905775538391) (lf 1098956382188781582) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1302685) (lf 1135014320024813612) (lf 1302685) (lf 1302685)) (node (lf 499763) (lf 9297933719155262193694) (lf 499763) (lf 499763)) (node (lf 16980353237) (lf 792718756098211854) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 1071971067906097174) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 1008918477656555596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 9150593959243499175976) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 114359611818040) (lf 7449927719) (lf 7449927719)) (node (lf 3359031) (lf 936857579513495608) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 9076843027138708570180) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 1135024766928781398) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 9150449846254446313516) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 1071971070926241872) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42333143932939) (lf 878288798419763216) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943850287122169894) (lf 7527082309176361648144) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730767) (lf 7896107282434980642868) (lf 16040730767) (lf 16040730767)) (node (lf 16577896691) (lf 936857579513495560) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559501) (lf 918821190502998046) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337380) (lf 7527082315773431414812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950551) (lf 9150593984532266614870) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554793) (lf 9002947934765865107470) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 417827) (lf 963869282075697204) (lf 417827) (lf 417827)) (node (lf 8389140541) (lf 9298023791147809767454) (lf 8389140541) (lf 8389140541)) (node (lf 942187) (lf 91269867290646) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 7674737337554715590692) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3391829) (lf 9076861061328427384936) (lf 872488965)) (node (lf 1400875) (lf 7379400270195359711248) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 9298276000423524368428) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478765) (lf 747675606019325960) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049477) (lf 918813493921603600) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 7527172381168909221904) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223433) (lf 8265042165009354391606) (lf 6510223433) (lf 6510223433)) (node (lf 136905641320661) (lf 8559928838321111941132) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 30238650327059) (lf 810740302842593320) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 7527172387765978988572) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007709) (lf 107762541953032) (lf 1007709) (lf 1007709)) (node (lf 1139544861982818492) (lf 1098992666072973332) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 125905692598437) (lf 1135007169977540662) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091037) (lf 7379472340983537303592) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 1044925283906158628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 936839987327336486) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 90673421184014633310388236) (lf 9297870661063897497616) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12175328511995280900106) (lf 7527136368864564609070) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1135037413930401964) (lf 792723697592205320) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9961376916589078724614) (lf 756694358065217564) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3288670225) (lf 9150593946049359642640) (lf 3288670225) (lf 3288670225)) (node (lf 16309199059) (lf 9150485886046581620800) (lf 16309199059) (lf 16309199059)) (node (lf 9150688575524852891828) (lf 8707800028486463782924) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 51129237020685) (lf 900827139401121836) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524279136309) (lf 6346436652957855711262) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321693) (lf 882790748511567884) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 134148203675670) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 1135012667535679552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564847) (lf 7822239234749645635624) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 96765278093360) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 1107982273275691056) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6936768500368374268044) (lf 7895981161854204739600) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 9150548926545760272430) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944113) (lf 1044931877552914440) (lf 7449944113) (lf 7449944113))) (node (node (lf 44531361898505) (lf 1008895937198424092) (lf 44531361898505) (lf 44531361898505)) (node (lf 864788446778294416) (lf 9150341751067296202780) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1098999269653364932) (lf 9150503904843137646664) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130743) (lf 7674584203072756809742) (lf 16712130743) (lf 16712130743))) (node (node (lf 12953313425) (lf 900815587817930787) (lf 12953313425) (lf 12953313425)) (node (lf 94905178124558540946620442) (lf 7895990176750040891422) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 936833944174329870) (lf 16980353181) (lf 16980353181)) (node (lf 3260681) (lf 6494001601647080685604) (lf 3260681) (lf 3260681))) (node (node (lf 26940786663461) (lf 1117004870861127756) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 7084333445201925619756) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 130852286480440) (lf 16040927463) (lf 16040927463)) (node (lf 3178809) (lf 1062963868517138488) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 9002947965552190685254) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 1135030262339436640) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12027736550504384708614) (lf 7822338316140471222316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1049465172316979368) (lf 1071984265065775208) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143965709) (lf 774698305241579536) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155303) (lf 9297969740255699828752) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040648847) (lf 9150503893848021368884) (lf 16040648847) (lf 16040648847)) (node (lf 16577880243) (lf 1107994367903711240) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 1008895937332641822) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 7084369465202851627036) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101239497) (lf 10402881544) (lf 15101239497) (lf 15101239497)) (node (lf 136905708437736) (lf 792723697592205332) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1466531) (lf 1008913530995081268) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 9150503881753393463326) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 114359611818006) (lf 1990885) (lf 1990885)) (node (lf 3326231) (lf 8781587017975575740452) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 8264843985735028801552) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 8264952088618760306734) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315497005) (lf 1062927584632881160) (lf 7315497005) (lf 7315497005))) (node (node (lf 6346382602072256233604) (lf 963849490866397200) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189333009) (lf 9150485859658302554128) (lf 26941189333009) (lf 26941189333009)) (node (lf 14027432137) (lf 8265060179407863906358) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028069) (lf 6493992581253686394892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 47832446984199) (lf 900827139132686376) (lf 47832446984199) (lf 47832446984199)) (node (lf 93694038668630720082395158) (lf 7896125283639350624284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608356753915930) (lf 129752774836232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2015422) (lf 792724797103849494) (lf 2015422) (lf 2015422))) (node (node (lf 125906229502117) (lf 918839882200670272) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 6715398561528040243240) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 792724804284579878) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 1107976775717552166) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292621) (lf 7379454313390888255504) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 9298023799943902789678) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 1044925280483049480) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745239183) (lf 810737553593761820) (lf 11745239183) (lf 11745239183)) (node (lf 106114751783085) (lf 6420178592157042720796) (lf 106114751783085) (lf 106114751783085)) (node (lf 8929188018558074372242) (lf 9150503900445091135552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440148023) (lf 747675606019391502) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663780156267462668) (lf 1008900880973791267) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953542185) (lf 6420241643651337650206) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 1062934733606715404) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 1107993268392067094) (lf 3285391) (lf 3285391))) (node (node (lf 127005338443943) (lf 954873085252239432) (lf 127005338443943) (lf 127005338443943)) (node (lf 11806208975238779568176) (lf 8265006128515753967656) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 1044931880975925296) (lf 15369543845) (lf 15369543845)) (node (lf 3408175) (lf 8707800048277673082928) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205152083120300038) (lf 3449251) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8707709974640019669132) (lf 6715398548333900709904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 9298276001523035996206) (lf 130306155323533) (lf 130306155323533)) (node (lf 893033) (lf 108856349229064) (lf 893033) (lf 893033))) (node (node (lf 44533509398537) (lf 1116999920441557020) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170899) (lf 7527046286976412385308) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 9298167929425630068808) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 7674593210272011567118) (lf 16577781943) (lf 16577781943))) (node (node (lf 1843357) (lf 963877534318641198) (lf 1843357) (lf 1843357)) (node (lf 1548443) (lf 7084360459103108497438) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 1098963530759962638) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 8707610890496253411364) (lf 3244301) (lf 3244301))) (node (node (lf 31339370061863) (lf 963886874261880899) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681079912863791333380) (lf 9150368781461153497132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1062957274601717828) (lf 16577847527) (lf 16577847527)) (node (lf 3359035) (lf 1108013059601662008) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 9076843028238220197958) (lf 1335431)) (node (lf 128104984289447) (lf 1135043453861691459) (lf 128104984289447) (lf 128104984289447)) (node (lf 14430036103) (lf 7896161321232462676012) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 1099008061853302892) (lf 7449976939) (lf 7449976939))) (node (node (lf 80999653353768227677749252) (lf 819744752043212816) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 9150404794865009737744) (lf 131403384971431) (lf 131403384971431)) (node (lf 130855441318030) (lf 9298167918430513791028) (lf 130855441318030) (lf 130855441318030)) (node (lf 68727597867093) (lf 1107999865461932040) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190509587) (lf 1116999920575774750) (lf 46731190509587) (lf 46731190509587)) (node (lf 134152566751396) (lf 9297978754052024352796) (lf 134152566751396) (lf 134152566751396)) (node (lf 2040021) (lf 85221546491912) (lf 2040021) (lf 2040021)) (node (lf 8389566573) (lf 96760781733908) (lf 8389566573) (lf 8389566573))) (node (node (lf 55528894341157) (lf 864791188510081078) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559213) (lf 9150548917749667250206) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 747687708499165220) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 9076861023945032040484) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 6420178585559972954128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399367) (lf 7379517380278345973806) (lf 14027399367) (lf 14027399367)) (node (lf 130307900154029) (lf 129749619998728) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046286980775231620) (lf 1116982327450206224) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719377) (lf 9150503874056812068880) (lf 3288719377) (lf 3288719377)) (node (lf 15101206673) (lf 8265105215404137693238) (lf 15101206673) (lf 15101206673)) (node (lf 136905641205941) (lf 792710503989641228) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 237595) (lf 1008913530189774888) (lf 237595) (lf 237595)) (node (lf 104465887019174) (lf 8265096193911231774748) (lf 104465887019174) (lf 104465887019174)) (node (lf 1728715) (lf 698136016963354636) (lf 1728715) (lf 1728715)) (node (lf 8389599297) (lf 882802288551657494) (lf 8389599297) (lf 8389599297))) (node (node (lf 8412490009117514285188) (lf 963877535526600768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 8264925063722461151272) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 891803996086911014) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 8707908129171172032550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 9297915697060171284496) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 7896125293534955274286) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958119) (lf 91263223513096) (lf 1958119) (lf 1958119))) (node (node (lf 10671480967) (lf 864776894858919964) (lf 10671480967) (lf 10671480967)) (node (lf 97318390276241) (lf 7822131141761518780444) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308438262509879364) (lf 9298113881832055013440) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 113038991888536552793096246) (lf 891790796242731022) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10551816850382935736334) (lf 1116987276527599660) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11511056563710617616424) (lf 7822194193255813709854) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101305037) (lf 85221680791566) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1071965570347876374) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 1117002671837872200) (lf 127005875364007) (lf 127005875364007)) (node (lf 1597507) (lf 9150503887250951602216) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 1098975076504469552) (lf 7047274567) (lf 7047274567)) (node (lf 3309873) (lf 936856480001851448) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 7822203192758487072784) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117504253868195217548) (lf 9297978767246163886132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 860241) (lf 134148203675656) (lf 860241) (lf 860241))) (node (node (lf 9731956877) (lf 878296495940796446) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 6715398554930970476572) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134471) (lf 8265105227498765598796) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393785) (lf 7674638246268285353998) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1581201) (lf 1008913530592428078) (lf 1581201) (lf 1581201)) (node (lf 1466539) (lf 9297969747952281223198) (lf 1466539) (lf 1466539)) (node (lf 15101305041) (lf 10402332692) (lf 15101305041) (lf 15101305041)) (node (lf 3375377) (lf 8560081973902582349860) (lf 3375377) (lf 3375377))) (node (node (lf 57728185999399) (lf 1008922877850550356) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 8264952087519248678956) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 936857584546742342) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 8707755023276515573828) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50c05c50f7899e1a6287ad0ed21ba01da86fc05321bd43ce19781d0a1e3007c2d750ef8bda43b61f1841290d3217c43450eb86ee0e0c13750e9832617ec2d750e783a243968228768a1c701cc3d9c7b321c321ec3b547dd90de1f7286fc3e3082601cc86ec81710f21da2418c8771061436e071849aa1b316bc34a8544a1af112430948758bde18523b0c76110e943561f083f6a1a721e440b50d18a7a150c23f50cf83120692866c3e10b6a10c41fb50cb84b20e12348c6910a89431e18385b7007a069a3f7c3610f7a21e43f750ab8d8e1caa060c3d10e7102f605e80130181428e25580faa13715941fd847e9ecf1be439b4f5f878a215a296c6c30d6616ba236c3c50e6e17dc1d185610e5a1884770446788ce14b42364f43878a1ce27a0c4fd1e7741dc3d44f338e7a2d2278ac56b0e593b9622a865b0e720dec3154ee18e561cb434785cd0b5d21663b58753801e1d4c3a848578dca1cda3abc3cf0e7512262e4840488e3172c10e8616801716dc0d2400981e6013c029804d00163d6476f8009091e3d7a004c04f0016014c02580511e7203c47a0804d1dbe0a648618f5b00121c2c7a54009809e002c029804b00a23ce40788f41009a3b7c14c90c31eb6176c32a81930012079c0f185ff00d70f2c39a4009809e002c029804b00a23ce40788f41009a3b7c14c90c31eb61224034806b01ca0024000821b1e6611c47a5400b81e203cc034806b009e0144026804b00163d0c7708f3b2146064c30090c303ce3d8c10d8f351e9a1c2c3ab84971ecd1d5e7b185db0b6e3d3400480010c12215c3a987b3034e0c1c78a400b809e014402690ab0016013c026848d09163b92005c601009e0134025909b0016430c3ab848d218d1d5e84d804b0326180400581e70436430c244806900d60394027804d001200042468ee31daa3b6c2ed84718b6e182442b88590ea61d5c3d987f3034a0d8c12083d305d5002e84d8601009e0134025829900161bf423881d32192431e77190c71db54326220861aa18f0fac3828ee9087e3b9e281842088e31bf4300819303d2087c7718ee71db5002e84d82990c0201a4035804b0016074c1f5843f084214545ed400ba13618040c980f100d201ac072804f009a012c23881e9043e086c771800b1da9426e078909aa18b15e40c350c3832617d410f81e6a1831b7c2c28608a17f159424150bd87d611042f98420a1770bd41a050b3a1521fc284ec30b1f313d7612082ea9ea340e459d809915f93b7642f87f289130c9407880f300d201ac027805100a601340258009000242742448f591dbe3d447a08f390532064c0f581e30b2616742ec85ff0bea086c7b08f5b1e663d2c2db87050c12215c3a987b3034a090412490b31eb91226192804f00a2013402584891e863cec851908889130c94072804f00a20134855847187d6013c026804b0c02422476e8439084212242468d5f08e23cfe27f85449dbb3b7479f50b987d20644023802aa16f13342a250b5862a0c5c1c250b388e61932858c5cf08f21012857c5cf08f21032856c5650a8921ae43d878a8eb71d6c435457f9aea1512238c57f08e21312853c5d7008e102284ed09d064a03cc027805100a6012c8538f5921123cea853d09d064a03c4034806b009e0144029804b215a3d0479c819303d6078c2ff85fb0bea086c7b08f5f1eb63ccc8538f4aa15b0c9484e804f00a2013402590892157123476b50a990f61eca853c7050015429634786faa13b0c94079806900d6013c0288053009a012c84e90a3214a12342458ed71dca064c30081e9043e086c7718ed51db6002c37e8ee78e0a1c247748ee70d1e1eee28186fa8017176c2da80090002002c304809910ba06943afc75f0f75427607880f3009e014c026909ca14b3b7c14c8f38a1473b8414c8f3aa13f0a6410d821f1de142662af8451097211fa847c48d21311e9684787a4a137013c026909b213d42861e09086a13f013c0298f40a13b3d0c7a0909b891a3b6284cc48b05513b7614c8edca12f07ac2fd85ff0e7542560c981eaa1270e7c16e83dca1231a5c2d7508f910a2122846cdd5091a374a845c6630e7142260c9860103d5421e1cf83dca10b1c2c343480f901e1dde43787768017176c005478d8f1a04aa841c85f0f191f9634786c88ecf1d9c3f250818ac20ea4396507f90f6203283ec60103d141ee4248837910a20da83cc78710951f3e44087cea0ef1d8441d507585b60f72409c813108e1ee2839c56b090941c63f188770f39002e00580010b6a0fdc304880d10f6215a837c2d1057a29ea836c60503363dfa835c6210c95218e11b82a68c3b17c4309461b8c36164c30e47638ec6218a834c195032e0e12833c23704e941961d686470e5d412e1d9904aa0c71d8c3c280fa8f37200c3c3c8810f351d963b28786a0c306ac1d2826e8fc322043f0505f87da0fbc2a248a9915622a4015505d8992138a82dc4c909f9416631a8250a0af0bd482ac237074a0e12829c13f0ab6054a828c2c705a229a2827c3a504ee09d4826c1ab05d9412e179833aa093174c20550478f62411643c87bc8fb321943ec47d5910a1f5243fc88110fd410e4009041910a1e923d6c84f0f5940fe3b287a0a07b04fc04a8155207703ec3cd88810f0140e681c8c1d012e29ca81cc095013a2afa81bc45308f940d631583830a89) (ReplayFast.packedGroup 6 0x11ec20441eba2a645247c380ed1dde163c02980750326014c1f185f10ee61ffc410916103d60a8c7cb85e5082545863b888470fea1dac43d880d07c60c948b09170a2af17248bb458f8b1e3b9a8aac32d1e69163e2c791499ee601448a48daaa283450487750b189ba3e622c7c58f1dcf3e3c334c3eb0be2110c773458f83263e542f880530b1e079c3348daba2a601d2334c0530ee61ffc41088611efa03b477782a30cd23e5a430d1471f2e1f7e2f290ec8b1f039410f8f7d01da03c47778eb922a617c42c7477d87461ca22c7c1930b1e07ac1e782a30e71163e029832503a63cd4882815b00ea1da443c879122ae04e203bcf930b1e1f7c03b8f8703fa3dcc2fa91850efa3e3a3efc71300ee21bc03b81ed0b62161e2fa861480ef161c2c1918f1f3601dc2fa91551f2a21843ef8f8f07d636ac221871508423e6427f850b0b7e3e3424490b108de15128c7c71310c145ee37285aea2ab21842dc87151f3101de7b9805100ee1dc442387c503a20cbc7c348618b6245544305159843e18528aac5f30886184a87ac58321bd21867c780530b0643d23efc58322b1163e7c987df22aa45ec2c78f868cb310f430b458f8e263e6c37e85c503da07f41078f731efa064c2fa81e903ce451c192827b05323e5c30b8eef0bc601343be8f8f087a3e3401a80710ee61ffc43088730db6163c32c518d8ffe21ca8bdd15522f6462a371c5e907c644bc27b881f0dc6211c438518b8b8a07b430a5189841e3e1a8c3c19303d146162f9819303da079c1078f7d228e1d5a8c1c5f307d6110c8c0c515084145fe3b58070a2fb17cc21e85c90c3145ee2fa886f9ee607f47c3477d80a60f8c0f681fd041e3dcc7be819303ce451c13d82991f2e3bbc2f28413102e206c43c886f0ed21df40389179800603428aacf9522aa3e1a8afc81921dd45560fe820f1ee63df48a386651f2d1f7e7c9915522be1f7a879c5eb21e501e6310864c800301dc0008078a2ef10f4309516387aa0d928afc5f307d6110c21085150b8a184a3efc7df1ee63e1c7c785ed00a6439c79a47df9f261f7c7c791530e26457a3efcf871f2617d40c991551f1e014c1f185c522a601cc3b5877110f6211c40687df22c60c940f481eb043e3df486b8f8d07ee115c13d83cf0e720f5431082d322eb090432651639f1e014c8a980730ee2211c3fa876b10f620348b183e322e2457a8b9c3cf0e7145c68a985c506c20bf48ad916f9f320c2c78d515b8d1e456a8b1cf8f22c63e1a8b3c5ed21bd458e029915300e61dcc3ff882122c6014c8a980730ee2211c3ef87f50ed621ec40686fd07c617140c985f522c20c941a981e903d6087c13d8f7d05a6090486b8f8d07ee115c32686210ce63e5a8b0d1610b8a1bf42fa8615043e3df48a983e322cd45567c9916f22a943863c387a68dc3115431546dda1c220322c4c6e10b121b728b7cf35009e01dc8b6c76910f21e442f983eb088610842818f9b1e6a45ac1988f86a2d717cc1f5844308423cd402784f122d304ec8abc1171e3545567ca8f8f1f0e3e4c029915300e61dc442387c522ae0c948b28f7322aa1fd43b987ff10421dac43d880d07c63cd48978f9b22b217947cb91471efa459e37e870707aa3e641af85c70d1e0bf48adc6cf09b213b48ad5165831617b40e8515780a6454c03987730ffe20848ab9163a1de3dca8b0c7031f35457e7cd915d8bd2437a8adc3f91f1945568aa8f7300a6454c0398771108e1fd48ab83251f0e0d8c8ac85e51f2e451c1ea8f7ca2b3454c86f51578bea064c0f4821f0cf63df28aac05322a64524039515380623c6a873c18b065a439c03b515184fa073a8a7c3e3031617b40e88415064a13c437d514d903e44e40e7514b80a601dc8a4c7730ffe208487751478536430a88fc32d0e120c2c3f7911ea28b004401085d309da102a8a1d13500e9450640b8879227f1da403a513d84c6095c1c2513ba0fe206289cc8470f89215630490ed21a6215289bc27f039d44d63b987ff104243b2894c30b0255427e1f184108f2b3cd47cd833109e23954027819307d636ac89a802d008a3c6c75c811709fe1454286813b0f261e5c3ca885f0ffe211c3b788730fea44dc2e9840508a215142b5865322520bf418c8371068641f40f6806f06c2039c0788705213e3df289bcf990d161bfc36e513587d6143420585c90b9e3e4c899c6771f2944c634785d30b5d2076897881d027541261f49048800b013c09d800500e94466211843b0c1216d47c6481da2322072897c5e909ee105288ad11500a6216c896c075068f211c3b84345868a0de41a3512b8b8e1c5430c50c78312431a894c6c905f2194a88fc18b223d449e3e0912590de1df2891c18b03fa073c890d0e500e9447e2f0805b03a144760c58117065a074488dc13b0f86446642f8792864706c418fc32306e60c7a83ec06520f9422e1e7908aa22f111c2e486128da70f2c39b406b8dde01aa0ddc191008606ea366c4510935194e36985970d99193e32985950c9d1f4643287d0a22b177c304511384620a4a888c5d70385443e03f80b6a21b0f1c19f510b8b5a00aa884c0991671441e43c881721d906960c4803904920692882c07f01c502ee03f80baa20741a41c2869705f5440634786cea1ff064c2ff81eaa1fb0fa42ae855f08191fae43b87eaa1f701fc05c50f98292)) (q (ReplayFast.packedGroup 6 0x45147b9911f1f3101f672a85e308163c6c7c38f3500620034109804f00ea1dcc3ff885d00fa3e6c382861f17b501f6018800d0426013c03a876910f21e443bc876b10f6203408b840f1b5a36a436a85fd08261fcc7b98eef032641f4380806503ce03b4192843b04f604ec09c8f8d0aee0f842da83f901a2132426d807d09f214dc41d88771085187e00682130c3d104e00685e10ee2211c3e287f3082521462f090b0902f1c2c00647f3801a125c3dec66f1f2d104e8588eee88173e3c72a8053001a10bc2ef83e30816104a380c00d0e162f6a30fc00d0bba1c0488c45e3855a0034301822c8823198c3ab440b801a10bc1098c8f102d0d8e3de8879022b1da40374087a2f201ba034c0ed00dd00360068f731f0e3e4c72a8069022a3e6c0288715010e3e6208acf930e2601a60348114810f1fbc78d40699f2617147ca85c71f323e1c79a87070e3e104478d400d801a021c7c985f300d2108c1f580652301003672a8f9300d2108c0068f7d043e186a006cf93010e019479a804f1f0e19a47cd83310be601a421183eb0842454c278820f022a16c42e485c70b8a3e347cc8f9507c21a2c37f800d1f2e125c77780ed06c500362f1800c86c70f54037861f06c5045603484231f26021c2f98612810f39540438115002200847c7806908463e4c2148f8d0b92147c20547ef86161bfc3f7478b88a2151208ac0870dfa3e3c7c987130e2a39547cc8f9b1f0e01a42118f9300a610a48a98f8d0b923c6c18581151efa1fbc3c58f728fdf07f419787ef21e51e2e7c99147052f430c14b8734822b0f5410783650fe21fcc43d885f0f161f0c3b790f300de3dcc07680f103263bbc08a8eb88f1f03443adc8790ef11d460298117066a13dc88d9164810f021c72a44118b623244208830b0f1e1d6c355411587d2011403f840b005613642768115213a04aa043cf8f21ae3dcc79a8f9300d210a47c685c907d23e1c0fe91530bda017c0c583e30846149c3df87bd10f621e43a8878b0ed24484037840b008a3c6c75c911d022e13c427b800f1f36021c2f89161213a04a2208c5c71f3217247c68c91007e10423fbc8850fee0dba30fd1290fe5003630f86df10da21cc43d87ff10a21e5c2c8800d02751e4e3c9912990be1dba86bcf930bea01a472a84291f1a172486b512189b213b478d8f990823045c89440699f2601a420880651ee639540258f87224207f48a9871300ea3e6c3b8913921e544867b98f871e6a44842f5916b1f35455e2f99156a2d73e1c2f984430a06184c2cb85c70b8a1bec7cc8f9507960cfc1b987070e3e1ca467c512183fa0cb40c5912103a145a60c580ed04fa000487281cc882301a42088f92a2a3167430a50b1831607e48a84c918b92171c8588f8c903b21843ef478d8b8a01e2208ce551f1e3cd42088f870096454c22485250a2614747c68c9122a63e1c1f1804b0bea3c6c08b878d1f3613dc198881c8f1b3c6c7c3916922c220447cc885f061613743c651699e3645847cc85bf09ba0fe28b0c5c70d1e1b3c36486fb05ea0ea418c4c8f90f21da46d544119e6a39547c784111f0e012c8a98c8f19233dcc0fe807521ca149a647cf870bea44ac7cc8f1b063e0c2c64887130a2a3e6c27b8c8e99231c1c648441183da3cd472a8f870096454c03a8771108e1f142938f7300c2087c7778f7d01da1042293c32d22c910460258f3507c607b472a915300ea1dcc3ff8821225e3e6c3898771108e1f143b5887b0f163e1c78d811722c204ac26c841103da012c278852702da06045228135153245940ec8f72a2c31c4c2f8830b1f32171c309406980d239528afc19320f9455689380d0a2930e7c137487187d2102a437d0ed10c30344892881a8b7317c430a41eb901a21ec02f915e80ef21e43c840699f2601dc7c38069230607aa034c0690b7207aa36dc32d03a116e68a985f307d616c42218669084218647cd8f3509e207b4027833100ea1da443c879122d107ae0f58f8f00d216c48a987151f323e1c2dc85bf1f2a3e34224881f1d72464c7b981fd0db5207e1f4804522c107ae0f5886f03d646248c546db80a601a42c1914283d73e3c03480530b06454c8a141e988a21272034d1491f0e083c7be81fd1ee607ac0f6806903d2460c7c741e98bea064c0f48325228e3e5c43085e5103e211c43886fd0e261c547cd8f990d161b6a8a4d19522aa45247c3515580a201348c88f72a293454c0f580750ee2211c3e287131f3643cc8a48f72a1e7062c8795149a2923e3c8a980750ed221e43c885f322aa064c0f4832522d545260f587131f3645248bb8f72a2934654029914910c145568ca81eb043e3dcc0c5805122aa454c03a8771108e1f140e885eb0e263e6a890d153224145de028832f22ee45928cac1eb0e263e6c7c38f7d0dfa3cd4027833122a601d43b888470fea0b441b151778f8e1ffc410917683d707ac8ca886ea32f045c09d519583d646548c5cf7d228e3e5c2fa918b0cca3e528cad18903d707ac8b6c04f1e6907ae8a9807503d645b47c7519381e2039c7be91919dde463e14c90c2a30b16842d1802aa2ef014c877515987c60cd489791650b1f44e440f41eb83d63e6c029858f2293205c43c87691dcf454c02980748b1f17a487641eb9dce07ac2f8858f0b8a45648a441eb9efa07ac773517187d61714022843d22c3) (ReplayFast.packedGroup 6 0x3e7c89dc2091ff1446e7558423085a10a488d5131809a44c289ccff9226f07b4755820f042a3f74817913384be4472898c7df21bb4374038512f88ae43b489d90d4a0af415c7e051298e1640ba893c0390486433a01fc03f060e069a891c05b065a0742890c5d50381447e17a83c70685419e1d29066a23b172c0df51118d0619bc888902aa23740ac80885c90fe944662fa85cb230e079c0e087a1037d003e3bb800ea22b175c0df5111891640c2877d0830f6d439e38586088a7711d426244878bc208040e74481890214ec24350d78bda017c13f8eb8a18f0a8c2fd909492830a8c4a04139822e04e2860c6ad0b5d18963d181548103189404050b1877e0f72430c0590fbe0a0443050af85ea0c62853c23d0b5d42762a1849a90ab177c2da88548103020411f452783ee149a407c5bb00f600ec12380a1101e435284bc5ef0b8a1852844c45108f941f61e58384a0cb1584393505982621d4a82bd0d310bd412e2af847ca07b18844204ee780763b9a7cdc5bf07f13e6613e81ce9f0f3e1c0684f97a2aa07327cac32d0b1d2ace54c81351565046e17b811a9f270dfc19f4f8f953a04d45644bd397a63e247b881fb1ef53e362c190d49f0f44940074f7d88a211fa7b9c5cf0d153d9e6d3854496eb2dd41aa834d16f92dd65c1835b16e93cd622e90d49e371d3c4054eef80ae09f42f081ce90db17e4210458f90be163c4364ee788ba43326d4c0591b513ae6647885e9cab18346d6c7130e2a36ae34c85ae9b53217c2f6827d191d32460689127039d323e4108705039d2f4e5e98f7f03ee3dd25e9c1ff04223dba5e7c29b128317ec0f348858c021082440c5f30841032e065875290f714ec24d487980be453a43bc1f922d121ce028912290cf10bc88a486583fa439a429c39720790fde1f083f68f2317943c846e380ba1b8a428c193212d211e1cc90588feb0fa43fa4845809a2142421c051216121061f49130907f017c8ac480987c644ba293c05f0a4d002e0c4800a88db11b47a14153827e054a0afc14102bd058e0a081628e431c6439041a38312068a0d4c189035106860c481a0834f06240d34155827e05520abc13f02ad054609f815087eb0f841fa47ff8696412a0b0c14102c107360c581cc882b0f8c20a41cf8316073a20bc3e3082d1ebe40487ae8f4720243d1475d8ffe1d723b9c7ff0ee51d66423875890532194414478590ca1e123f1c8770fc51f2e43b87ca8ff722043fd475591021d52412c88110491ff644287fc8fcf22143f3477590f61dd23a7c8790e9d1a36433868c8b23214c2c84537908a14da411c8430a6d1ff641f85368ff7210429b444f9046113a1b7c7fd06dd1fe63fd836e8eab1fe41b7400f8eaa003a3a7c74f001d1d663ac800e8ebb1d7400747df80b21f7a436c05f22c916f60c89110834b16f40d2485f80be43ba42ec20b218d213e1f490ae89130fa424444718bea11c208dc147023508fe0ca823e83cf064c0f341e5832607920acc14302b1070e0c881c2838306440e041bd832206f20dfc191037d078e0c981e2880f0fa4203440d87d21032210c3eb08410bee0cb82fa89af0fbc26b4165828a0592204c3e9081110161f48404907701848c7482f87963d9a40fc0652111205e1f490a6901b15ac83247f588ea102213cc02b0b42079a139c27306ea09e23f7c07b01a11f1e2e7881e8f430f1c82b47978f420dbc42787fc8e0b1ffc3e346db83fe1b6a1fbc03b01320fda345c451090513d634584f7066a13d236fc5f70c4216ba2c4c1ff223d13d609d86df231a1e5a209c53f0a0d00360068e55082608547c344f384f6034226dc4510931104e72a916d1f0e395478d80050846003421a8f8d085e3e3c3828f35022e104c27885031f360cc409d87970ffe21cc2c44413800a108c0068e55085e3e3c7c38f1b086a3e3479a841307d2180c21085d90bfa18047cd83451ee608a419887ef223a136c27984f50a46147c5e88bcf0a9215ec26f884b0fe72204417470587d2003438487051f323e6c8a285030bfa10823cdc10501c51c0601a80748bc7056c0c3407d8f360f5a002ce55001a1c0403e84f10a063e6c79a8f870e0a0cc400285dd0bc51ef60c5828b039d1dc626e83f987c20fe203ec07d22da395203ecf8700fa36ac72a407d9caa45b403e41d18316074203ec771108e1f143b987ff10ba1c041f5800d1e6a205c36d8f7300ca180403e84211f36177488c46db8316178436d407d8e0217f472a88170ee2211c3fa87730ffe21743b5887b07d601f47be800d00ca108421d91191f1a160c2c585db006a3e5c14d9089064a0d8437782fd101a45bc006915b0b9a44ca3cac3a907091e460c587df05164532380cf8f1caa014c38087ff0ee63b9a3bcc0e700e51c06410800d0c3f177c87645e390ba21cc86040058ffe1dcc3cb80048817062c89b407d80fa145403e840b1caa3c6c29280311f0e0fac00682131e6a013c2f184351f1a104c21085f90f79178e1f5800d042601d43b888470f8a19bc2f18f970bf210822f1c00d00ca018c7b988511ddd01f672a800d00fa10d47c684230816178c1098f870c3e140c7cd8f350e0a0cc44a08bd3068a0194300879503cd187e72a800d00fa10d47c684230816178c1098f1b09b73e1c1f5800d1e6a104c21085fd0c023e6c1a2870506622f4a209c00d00ca))) (q (q (ReplayFast.packedGroup 6 0x462c04385fb1c4216d41fc84dd20660c5c18a838506860a7c0f2492da0fe3aac01787710eea06f40e08241008e027c80883e10b6a0fe4092811f125a1d4a3b8c5b10bae17543b89010a3173aac217918b2041464641c84f8a2234644810870122223f728ccc045080d465607690dea32703b487751919d5610bc2ef8f11009a1c047ee80ed226a07b40008eaaa317021c8c58eaaa31f16dc89351818bae011c2065161860e3cc289bc02f21bd1c067888701010e0a6c2fd81ed03ce01940088eab22c240841f18f6d03da3aac026913b1ff208247cf91371da200bc03d80e720b301c43b5876921a61d6c876909f019e163482c47018e024604817518d8a4a21d28c0c0870bf60a6c10f86d303c944ee7558423085244ec30b4701810e3c4475591810e0210dc217902b2313122c81047019d5601343bc8ed10e023e7c01980748e033aac10d825f008606fc2eb870120214606043829b0bf63aac788804d0ed2434c8c48f9f043646028c5c437091640aa8c4c76b21523fe442e8f30a30716942ca86cea303079c0329021085e187a084c29902111de6017804d0ef100260048000a2fb13b4438517989da45de0238870a06343b4810412b8256069a043c087205e19ac818516f88ae43528b5c43922d502ee2e190d5219e115c12080baa20f441c3d8516d8b92111c8b5c0450fe943be01a90de8f13124c2a2440b8bce102a315c0311e6113ce184862a810f021c7ee867320610fde0378eaa810f13cc81880871da20fdc110821f1f3e3fe47e085e71d5600bc8778f310f1245b40374789860e45ac755802f0f121ec40d08095025245a608b8f6ca29b170c86a50c38bce00bc07390c28c5717040d343f787ee18ac7cf8eab010e3b4401784f30c361c547fc9033061217040d387b71dba45328adc5e522ab10a4876514d9ff23e7c81983090dfa0c7c1b285230e9a2f228a1c77300e90fde3158f9f22860fdc815514388463aac0438ed1005e43bc279903101e601cc3b5907f1e6a45348084f358b863cd21fbc4230c563e7c75580871da200bc87784f32062111c22090112042170c2f2915b220e1ec440583f7219d18ae75580871da200bc279862b22aa17642f9902121de450c75551558b96185c8aa902b0c563aac0438ed1005e43bc2799031088240842f29142a2b740c42f28eab010e3b4401784f321bd45563389030a29b10f4810911b8bca446a899c4470c2d446e01780f321bd18ae2e584232236404402388710a3e186a229c4530c55446e2118eab085245a2864c2f506853d7622e810514b1042608482e8810f3aac88d8087005a00cc8998f9e810f3fe4043911b021e43bc27990311d5643247e085e7229a1da403a8423223240842f9848d0c2e3c442e5828b1f3e3d740e7514da062179c04390ef09e6411486981cf05163c442469021223243b2864cff9010e446c87784f320623aac2fa883b1e22453403a87690ede434c76e87df20421104864915f08e2185c37e83251f3e171c1b08309206545362fa84232232186c238861720421bf47cf85b10b8e457c81983250612069c859d0b306c143be7558051009a3f0441d8f10825743bc095511ba062087c7e085e71d5601441108f9f00663fe4043810f09e63d740e7828b1e221234810911922813d7675580330f7e1f14854834700ea108c7ae51199d56446c214804520213d762c084c508ea40442e1803f1e61021e27990311d5640ac0438221043e3e7c7fc8fc10066179c7ae84230866404402285c910e23cc426c8f6d022e0c1c891812b21061f0a7aed031010e087c7e085e71d5601441108f9f00663fe4279916e852f3d740d04087a0563aac0438fc110763c4407791191d5620ec788804d0bea13cc818914d202200d4039876921a61f7c8108065052d453602285c9089221c428f8618a2333aac2118433085a404481080450b9221c48be80652299021e27990311d5601442f391191e2203bc14581cf0f821f148928347010d446681885e71d5601447fc84f3223245548ad9021087a404401a916f80ea45b63b4916ba08a448c7b6515b89e63e547b65155838a3fe47b68345065a2f3288cceab084610cc2169011204201142e488712232018c8a6c50b110144ee2e49010a273179c02880ef21870a2c03990e5039d13ce75584f3227240bc89d90c31da2010c8a6513b802200540099155227640428aaceab2172453289dc42303da3aac21490210be6185c7fc85cb04123e7a861ceab21863f741078ff8a18744e4817802d00223aac8aa8eab1076430c788827b009a01ec07380710f1f1e3c3b45139a2b63aaa3b8c771206513ce8188eab22723b44279916122763e7c2118eab1ff207f42388fc0a2d340848a7c5f30c2d44ee89d8eaaa2333aac8be90c9202210cc81544f39d5600bc8a7902122323c4402680e700e21dac3b487750eb6458475580e700f601348b48f9f03e608147e08fdd00ca13cc86151698be63aac01781ed0b9606fc12080a108ae4594808845d2056110430b5165887a102288cceab22ca4464817516580c607b4755820104263f047ee829922b318040f3514f9d56453c788915922c340bc8adc2151ff145667559119a2323f7441d91559f82454e0fe8ff8a23307b47558e2103f208147e08f9f00c244628a7c02f01ce44c286ed0dd21d944e67559139229b) (ReplayFast.packedGroup 6 0x21ce04f80871d5621cc36dc0530db521ce04f80870db63aac3158eab205e10bc2ef913510e5224e03090c690e70d9403a8eaa8e1316dc019876b0ed242a4822800b034e121c1c882310e111f7601980f121c6463a004c00900e91c262f08051090e1c240e847718fae0a4a29dc09f010e125c29d470985e60ee4304c2930fb21fe229dc7091d5618247cf8033010e027c1fb8fc100a20d9489f90210a761c2604f80871d56125c810842f205e021c2f7913a8c13027c0438eab0c12108c24b9021085e40bc2f785cb0c2d1826043809f0c121b6e24b90208c133aac7988031010e027c1fb8fc100a20d948a045b389ba3e6a29dc087013e0fdc82b40838026020c85a81c086cb027c04381ed07ee0d947e043f780c225021b2d1531d550c5e196835e85a701ec0e680cd054304bc3a942898b6e00cc2f0804d0ed61da485490450016069c422848703a20bcc1c8828305120a5e3fb87cd04a104e62458482813f0a847e08eab1e22013479880311ff207f404f80e50271027e7888eab009a0a847e08f3100623fe40fe809f205603bc09cc06f1eda032e3b48077208a1dac0c59123065a045c2c581cd019604e2096c43b10e1027e04f82971e623aac7fc82a11f8207f40188f11009a462c7ee82d301ce3b44096807507ee40bc21a853a85a7462c7ee8f31013e0a5c1e98eab1ff20a847e081fd0062062c788804d00de1da43b78edd025a3b4403d82d31f3e0c5c80883e122d21d3a18bc5d7008e16f40df82fd04420d948178709206611148be42d38ede3b743b590a91d5600c4043830710ba069c1b2902f0b861bf42f79117202104b63b590a91d5600c40968f9f060e21740d3902f0b8645b4808412d8ed621ac755803100860b4c80885d708ea16f405e840d05fa052c26c812c85a71dac854907f1d5600c416985b10b960c5c21a902e85a7010c3b78edd07a6070c0df82fd044244a41b2409f852e0f4c7988eab1ff20a847e081fd0062062c788804d04820b4c815918b1fba0b742d9806f11261dac3b4876f0eea42a476e81a11f3e097c768807b0306027c3a78a5b023a1d1c1b245b384820f4c755803101ce3b4412f8f9f060e06843db87b91dba0d1c1b283f722510b4e120829707a63cc47558ff905423f040fe80311e220134077806f0eda1f742d98fdd04fa0b4a2d9cf311d5600c47fc82a11f8207f41208f11009a03bc037876b215216ca14bcf311d563fe41508fc103fa00c4788804d0c12160c14b902b01de01bc3b58769215241147cc81cf1fba09ec17582410b6716cc0d08f9e8b673aac798803105423f047fc81fd1e220134077806f0ed2434c3b587750482097c768807b0142115c22e9011102e108c42f843b20410a5e30485831e623aac7fc82a11f8207f40188f11009a462c7ee829700ea21cc3b5827b0eea42a417682eb048206847cf822104be40bc76885b500f6039c80880a108ae111440b41a1860e068214bd18b1fba3cc430485b11d563fe41508fc103fa00c47888087084616cc81785ef07ee185c3b58769044242a48228f9f22ee0c1c13d82968b67108c2d885b50b6e16cc8088f9f22f240ca304cf311d563fe41508fc103fa00c4788804d0c1240ac3b8902f0db601bc03a80e7086a3b4429dd0110b0214ea36dc2a11f821dc48178eab1ff23c440268769208a1b6c7b647718c1240ac8c58fdd1e623aac7fc82a11f8207f40188f1107ee1dac3b490a9208a1dc413d917687ef3aac026808707ee01d40738ed1223246228bbc2a11f823aac0fe8f11009a021c8bb81cea3173cc47558ff905423f040fe80311e22013404380ed00de1da48228f9922ef17b48c446099d563cc401882a11f823fe40fe8f11009a03bc0378769208a18247ee827d22ed1826304902f1d563cc401882a11f823fe40fe8f11009a03bc0378769208a1dac854877104f645de0e6832d1ed91dc617682eb044209048678f9e8c133aac798803105423f047fc81fd1e220134077806f068e216c3b490450ed642a42f0885d0ee210dc24381d11f3e3f74304827b05da0bac1a7835303562a2a29dc4450a7544462eb91768ee30a847e08eab040200c4788804d01da0d8c7774701840a1704186806f0f66069a150c2a1205e3c443808fdd010e17ec88890111ff21dc47cf844908e11dc68b08770a2230a848178eab1e221c047ee80ed009a44448198ff91d5600d4043820f07ee1dac85484f31f3e172c238821d23194446150902f1e221c047ee80870bf63fe4888821d1f3e1dc4150902f222208747cf91611ff1444604385fb0b8e21d42928616a0cf08740e050318e2a184a496c69305f51dc6755820f006603b4026806f0ed642a427990330b8e1dbc76e876921a6069c2c185c320221dc430986fd22c51dc6755804d087a108c81842a19e221c0488882a0862f1dc401f8f9e8543462c7558fdd042603b4000876b20fe021c2fd8e2105423cc401883171f3e010c3b881c1037e419c032892d0bbe4082833c1e70f42461a496d18b1d56019486f9020862f3aac8c5821301da00043b590a910ba3fe2150ceab1fba03b40268ed100f63cc47ee8eab0426462c000876b21523b448c78f9f005e41fc04385fb0ee224b418b837106f60a8413a81e7002206fa18bd18b1d563b440178771010e17ec18b9011008e06fc1d2906704ea07941bf8342862f)) (q (ReplayFast.packedGroup 6 0x375c6db85f5182e304c86a88150ee6110c2258dd31baa014c0798070982f108c8954af79af6050c57b91e7024a304c60b8435085214346eb88811ba5478e6bd83f10a7a15046ef84ef23c547c61f880490271177633d85dd1a6d1e3e061909c8bbb19ec1bb838304ea04e48f88df71aae00b4078878f1c2a17748f98e03092e19bc70e51f3886a084c8e745dd8cf60ddc1c18275027247c46fb802d1aae1e3c70a8435042603c46b987790ed61da483f90451dce3bbc7068dc50cde38742ee848b21be380a2eec5dd0bbe38847018503087e22123c7cdf701e247dc8f984290866380c706848b091a38746b98d9b00f60a04026878f23e947de1078deca3e737dc8f98db10b9636248fb876b0ed21dbc83f904521a63b742d98e1f23f247ec701885f1b8a08742fa81bd230e0bf46f691fd864a0f541af51fb8b9617cc38a84430cd21864043821d1b8a43cc6f651f9809e366a8fbc0f123ed47ce102862b0f720d1c0048069085210cc8f951f19aae00b402391c91b6234dc6c4820501e247c48fbcd9b23eb013c03751f39ae6380c2468e0ca3e308143b590a9034237b28f7c07b01d2028233ec67d1a6540c62e39030a3db10dc24b8e00a3d71ee41a38008a3d3112c30951e782862bdc092851d182d479636e8072a3c7137460b480f88c2203a101c2031a59477e6a7842923bd47862468e0ea3bf353c6a88433091a354a8eecda50852369a8edc503068504e609c91d386fa1ce28e4d1d32392355a8e9c243048e36c28e6d1cd050209f46e351cd8a8614f42a08d6504fe15fa8e5c149028a12ec071413986ee0e0c13a8543028e14f40a491cb1bb635248e68da10492474c241848507d200ac0c9859b1b6e476c0f68139034a374c3d885ed00be41140e7814511fa123c25d8d67019222528edc1931b6e168c2cd892703ea44cc6eb51d39b4209240a3814923a6117c2308dd51ba20fa401581930b3636dc20484471a56089c0f98926a39b35246ed8377070609d42a18147028614f40a481912172475401584851ba207b41f584610b7600ec6e9895311ca02548ec90d5102a34ac3b991cca3b310a469551cb8cf6472a8eac147029247528ebd0e500e547560df81910b3200aa8e9c147029225444a9802aa3970ddc1c182752396051c0a48d571b8a474c01581910b3636c412181ef124e47546fb81391c0617b46ab81911b62090c0a188d10072166c8eb89510812025c21190df1a6d475e6ab81911b62090c2a1853d090612ec247889501d235ca09cc5430a7a475c09c8408a3af10f411351d586ee0e0c13a8dc5032236c40f78d570486150c29e83f10c5612143d88951208a117470691d50916380a8eac5ed00be47528e9c377070609d48e58dc51aae150c29e83e907d612146fb8e03007617b402f91d31b62090c2e181ef12a6433c22e87b11c1a41148eacf99091e35ca8e9cdc507d6380c2f683e91bee00ec2cc81bf03da34dc07891d18852437a8e5c1470292064c01583e907d6166433d8d571bee380c01d91cb1b6206fc0f6821d1a6e38540788435239f177c86f51cba396081469b51cb87d237dc2e1803b07d6380c69b8429239547360298072a397014c76851c9848a35128e3c07500d2014c69f848d1aa142ae2b383a92155471604e8154900b1fac40246278c4e15128e1c6b50d8a16ba8e0c59f0b261b3a129c54f237d02c62e9887101620562127c25306d2093a209c413093d46fe1cb809502a946f62288484a00b401474c8429202546ee1d7872aa2a715bc8a951b387160abc8d94f9d9cb23e741008f76a373076411151b78dda1cda8dac6ed082146ce1188250a363074c1a251af8df20d0a8d6c5610e5946ae2ff81e4a3531a9c18851a787461cb20f1c06103c5469615982310c6e027412851a385fe1fda187c7e3061d46862e881bea0db0b0c836519f8d2a135a8cec7f70f9a09328cdc6bb063546368be8292a31717440de51898dde1cda8bec7ad0fb545e61b6830ea2ef06f42ea85d10e5d45a611882b304a1458631c85570e41454e1d7872ca2771aec39551298eb21642893c6051feb0c940e383551f6240cc7fa5123846e0b6406b8663079e0aa288cc1ab0631445e0d58222a18f0bd418e50b58d7242d241ac5cf10e11d9e1888767106942d61d690a38ac21caa82dc577026a1b5c82d50578fd61ea2819c5fb03c940be0f98fa4a0571e8c41a4339838e0ce2810c37906394046030802a9ff30a543ec87ec9fbb0bcc0e38fc18ff21f641474f9f8a6211a27cdc83109bd3c4604e8f109edb13a42a24f1187e6055c78884669e733c4423241578722154404e812502ad3c46414879e9d5717540de4e618daa0d0a720c1d3054921ce2e581bc8db7026406482b102c6428c32cc7850f55017632c86db00be017472046db8cb2398402d8e468cb3013c02880531e7118ae2e191268a77172432c436589e60c248594069809a01a204fc03f0f660002043ceab0c5614ec043809f092e4084755848f205610b436d83651e2114ee043809f092e4084755848f205610b436d88730a760d943b587692152434c42f90ed1f82160c10e8f9f1ff200cc8b081a69e2301cc78880f71fb93cc62f681ce8f2b1b3c36482f50f293c46439809f10763f0436d8365010e3aac24b914120413b4689380f121c525062c181ce8db7021c04f86db1d55) (q (ReplayFast.packedGroup 6 0x14c9055203885248226fecd350c4217446fe920300a60134905ce01240b125c6b852038ba201e422b920717fa37d4039876b20fe43542c1848b21be38025e2c0070c423724024838306ee09bc2e88dfd178a480c9028d54a413122c70052058292051c85c8df5091638041f09205240f083c6f4520581e200bc02980730ed21d6c869876b091e35c486f909f00f6033c2c6875302623662901c0070bde3954389845e9cab0df439b4e09889611c25e2c0491b92001c3108377070609bc2e88dfd1a6a17bc2e881910c420df41c0854108be112c389861708e234f469683411caa2f146944dfd8292051c85c819106ee0df41c085410846122c6fe8d350bde185c30984710e2639546948d2d06820f749018d3c9bfb108c0c8837706fa0e042a08dfd085238042f786170c2611c43898e551b7e37941a083dd240638226fec42303220ddc1be83810a8237d42f786170c2611c43898e551b7a378c1a083dd1bfa480e19783d51341480624591ff086a10bc60b51ff9a62109c69751fba3f610d421b8df2a3f734cc2188d2e97570c345d5518f81e200bc10985430a7a15047b3918f0f720d1c8fa8d94a3f3027453051f38cde38128f8c6f10e6d47ae6a78bfd8b9e2ff28f4c4ed0809479e3418d52a3b303dc0788d52a3a303b40788d3ea38f0ddc0a1837d028a041c2c0918587ba061a885c5430931439e03d80e910c1389624b81129b931a040244059891e215402c8d20982f122c6f84bfd88e601e2004d1c70002002407b8d5295ef2bdc2fd85f71b912bde71285ff1b8d24d631090e890b737446ea84c18b9e305a09cc6210e71012609c8dd7009224d469540498272375c26089b9009200b46a4800710b6108c6958435086e10bc6e88dd51ba6011c2398da1080a2ff40d387b9068e2bda42dc1391bae13040168d491a56002442d8dcc937316d42db8dd1008e368242dc34710b61dac854907f137237442da8ee71baa439c2ed85df1bba122c6e949b9808e368442e8d7a8093130400385cf0ba20122260c9b90272001c0a481470982442c0154935842a3732260c007137236b46e881391bae35241c18377032209bc26084351a5513066eb81911b42064c6db81f50286089c49a8927119e025404e8891098224e2885cdd71b5a37441f58dd30b6a352401d8d2b1b9a08543858866a107051c0a485ab221536b62e78445182f11cc2044bfd89da35ec1868dde937304e409dcdd70cfe375209cc0070a86051c29e8149027204ec01583e917fa375423f8d4907d2374422e85a70b8a0ddc1be853d0c921cac38a89ef0e920f744dc4bfd8292051c09c813b0056069400383eb1ba60fa46e885a70b8a0e0c1bb837d0a7a0e04225845f20621c4c3958de11b9a192c137847123b236dc1a08bc5865e268a09dc139034a001c2e2838306ee14f40c885a904de04ec225864b15d740c4395413b86ee0e0c0c8826f0b5204e400385c51a92150c29e8dd50276204623f864c827706446d08039032636dc1bb8143070211246bd887109da377c190830d11ae252404a813b125e07c46e6413b832636dc0f6813b1a551dde35c872a834b051c0a49184827334ac09c81ed002e00640038543034a37543bb84430f6a17bc24c47b58b8a0e042a086711bba18846d690968eef34ac0038139034a0df43bb87510e711dde2a185ef0be612620d2c1ed0b8a112c30b8dcd0bea07f46db4139834a37440168d4907060df43bb85d90bde17d42f982a71ba634ac09c91d08f27108c221844b1ba6446c6ea4777834a374401680070b8a35240a18d7b23a618843a884230886112c6e98dd521a234ac024805301e611743268073036a06b43b58bc515d641fc09283f488bf17148f441a5800e011c6d08d2b034a112422f91d30ea3005c00c85c5070215042eec6210c26395430b413b8276374c2f6842d21bd16ee22483770a7a11cc818872b0c9d04ee02888810cd236442788de1022e47d419a87930275117e6bd8d2b0bea17cc2f88db70ea2374a09cc149028a039407380e31acd001e09c85dd0b7637440238da11a56001c0d2c2091b99001e09c85dd1bb635242dd8dd1008e36841248d2b005a06943da87b90eee0d1c5fe8dd71022375422f80f3086e028400380729023375c6d081a50f720d1c6958af71ba610bc4084bfd808e36846ed8d49034a1ee41a38d7b1a5600b41bb838304ea2ff457b8c171ba617d42f88db70ea337843a88d9097fb11246a48ddb1b4209246bd8377070609d42a1853d0702120c6ea848908be13b46ef8321061a2ff260bc4491b42376c1248d7b06ee14f41c090310e5e377c190830d0e3e300a57bc48d1b22359c07391f4902347ac0d245bb8bba35246ed813906ee0e0c13a85430a7a0fc42dd8461090a2bdc1248da11af634ac1f8802d028614f42a08811182e435440a8773210606f42ea8ddf09de137459a809523cd420e695802d03da002260bc38306fa0e0421a84290866375c6e98dd510e6122c334848d043a423c6ee8de10692359c6e68db705160cbc62048119a560ddc1c081b1102210d42148dd71ba617cc60b831c90230bf46bd8d2b005a4354408881521061dcc8f380950252045c6c851e780e2478e0278d9095ef14f42a183f1090a17746a48ddb08c216ec09c802d06ee0e0c13a91f11a56478c6e68af717fa06c45d8821503fa) (ReplayFast.packedGroup 6 0x63c4698979120205340a785750af605743fb88488a4f103c0618067001103d6310837d0702171484b90e90dd20d0a078c5c50c2d03a659780f101d203b468f40f1965e039400480f11a3e34fc8ec806300c235446a38d4303f2353429387c30f8a3b741a38d4d0096050c0a28581030e0f4c6a0831700620c2c03a8d5b084610a48a28d4e81e32cbc0788d21165e03c407a91c71a652cbe6a48b2f1ace039c6954b2f9a5603cc8e38dd494d310ac2188df094b335541218dae80e301c46a74a258a8614f42a08d5104863d9a4e9cd7104fa370a328cd9f04fa35821eac4251be906b65578a2f013a29a2038c2431b4901261c1837d029205140718497054d003e207910a801300241ea8d33001e37fc02986dd009247646a98dc900e2150c24c849b13a6210c6e083f70ca207b40d6800c93a7002400783d51bfe34cc0248dc900e2001c1c1814706ee0524211842907fe37cc85c826e912f36f4421c1f922cd1b760a38149241642e47034651843a0fda2ddc2230c2d0ffe2e286210bde2bac32543f580e61dac83f90f521a90f56342804880e3150c0a381430a7a05246aa8d351c16380401791d9085a0f8c02983ff00e2090c6d790b908fe11346fa8b2f13a602346c3917f20fe1d4c08f83f480e3355469a8e0b1c0247641ff8053085a00bc2a18147028614f40a483d51b5e064485c847f089a37d45978c1313aa00ac0da8d871916049403886dd07e90f56029842d005e0f521ffc053085a00bc0a3814908ba37d485c8daf07ab08140d6d0f51da1003e0248dc900120ffc705800f0cea385a007c049001237241ff8d3523b2382c6aa8149028e0fac2dd8193005600b430080070a8614f4007847f1bea11744088daf035a0fdc089920714b106b631085d121d2064c1bb837d0a7a06b43288de907ba3b8439583d51c361ab43818cd6902310cc7129208801f001c3108dc907fe35540a4814707d616ec0c9802b0c020024024838306ee14f42e790b921d209bc6d781890486003c3288ee107d60e042a086990a5a10ec202400f9b0e34d48ec8d55005a050c22b8403092e044c6b88a6d144a225c026807b23de047c00743ff8292051c1f585bb032600ac004800707060ddc1c085410b8a474c31090e910220874137864d0c9643441ff9157110a1b9c3568698902317141f5862121d218042a1853d070215048af853b212e1ba423f86990d5a19223b6c37d070219a41a145bb801216ec2f983eb0a86051c29e814910861db485c847f23951db600385bb1086188400485c50a860e0c1bb853d04de1db44084843a08e012490e8049001247642dd85f307d6150c29e8e231a8e01448ef884308fe381c0398769208a102c6ac91cb8886472a8f4c07321ca102a8efce230012354c21988431a9d388e71183eb0b7617cc4218423005e012400491d90a8614f423f91cb23be0d8c6e084331b790d8e02883630815477e70784331bf1472e00385c50706051c1bb81490c42193430b826f035a06440154e23809200248ec85bb0be6001c2e283eb0a860e0c0a383770a7a0524421847f1c461884326864904de064401585af035a425c86ec6ad0e55388e01785f321ba0144039876b0ed241fc822840b1bf2362c2d98e23088640c286ecdc10cea371a712c8131e69210e2dd8147029242e43b6c5f3044614ea2ddc0091b9201241c1814706ee05246aa8d351c16370c07881f90cea385c2dd8df5217209bc6d782270486389452845bb8cea385c02881f901e200bc22e843300e61dac3b4907f208a43542c18843240901e62468d70801301246e480091a6a16ec1c1807906fa123415490dd1aaa35c403d8e1705020134078802f01a244943b68068a1bb07b40fc91591b8516ee6e480091a6a01246aa8079000e051c0a48e010b76385c70085e51a6a03c40178df50852014c86e45bb8b9e42e423985bb088a47a22ddcd871b5e014c078802f0e023862004c5bb00f2150c00485f3093d00262dd838300f20ddc004826f000e17148e5921ea3a3351c6e38dbf21ce35928e5c191028e05241f58441005606b430b505195d61922704c5c506ee14f430b861b0b3a1c5439586489c0f00bc01a8d4e8b7705241bb8383001209bc03c837d028a041c0718e09054d002600385c500f201241c1837d0b76483490884b71c0e03c48e88d4f1ab212348e580351aa20a9c02984290bca17d48768617104207b43b980089c0f01e400385bb241a484425b804907060df470382a705524884083848d08e212e482891df23ba090c538874d14cd41468288aa29c0f0ddc1be83dd1c0d48861bb837d07b9487e2a1849ea43b07e490dc20f1b75381e90880490976298653082bd0566299a530ce0714c1484600383770a7a193c908872a9c0f0b1c53c4d779c0e388c3ef8d76a433179486f5217a42e19cc6ac52178ed642a490486731bf148569098d4d1bca378c6d180530b863b42909c205041e368a908c44b000e1714326859d206116ee2e284730c9a16742dd520f83ee34b2906c079208f34e433980489bfb19cc69c4bc5a08e073a03ccbc500f237f2575c3770a7a2baa905c033005e351203cc0070c42171403c864b0bde0ddc1be853d096e184c395870f0e6d4826102862a9bfb001c5e28bfd1b9201246aa8d351bea00bc07892071bfa36bc31585c30f720d1c9018ed10ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f14867479b80b2355c21e8ddb020207446d884a10f3634dc0308dc503e6380c69b842d1b363e546f6479b8a8605240a280e3053a1262384c0591aae0114250843d1bb6040420e8149028a018c07181a5053a0b5470e853b0cda385221ec1d100b2355c250838306ee0ab413880ff083b150c0a1853d029202f405b804508f9074602c8d570942150c0a381430a7a05240c8804303a237143cd841d217200ac6fb847d07d643e405f8e0301ca097c6ed8d37006a210a20ec41d0942150c24d80591aae010c0a18149087a376c080825f016d10f669b81d11b8a1074701879b01ee07e48a5441d80961e6c0e88dc500b2355c02184a10a86050c29e814900c634dc6b98d9b01de10746fb847d006a02fc12f8ddb04fa07e40398769208a1f0c0e6441d9b36018c6b98d3700961e6c0e88dc500b2355c250838306fa051421e870904be376c152827d03f22d445dd841d177a04d443b443d9ae603bc6cd879b03a2371421e8e150bc221946f6443d9b3635cc6e2838306fa0e0421e82211bb60a946f6833f04fa0cb461f479b83a2371402c8d570086108c3cd804b1a6e10b421b84331c0638546fb8d9b00c645146b98d8901de00c440d81ed23ea032c6f6481b8b960ddc1c08811863a07023cdc0591aae010c0c88147029242e401583eb1bee109470141d18942150c0e8806110dd1c260218543028614f40a480bf222a11f22c5c2150001074602c8d57008606442508543028e052401583eb093601646ab81490086128429e8543028e42e423e80ff21f10166250808503a235cc2c5870900b237140308007043619f2384c58b1a6e12842a1853d010a120c2118433102e37da02ccd37101e162c69b80f303a235cc25085430a7a0214241814702921c2470a8059000e42e41108f5d1bed016602881c500c60162384cd3701e600bc02880730ed641fc2c584a10a8614f404284831dce37dc40b851d2301162e69b802f01e6074468d813d1b62162c70a8437041a1e6c6e280510cda01cc3ee87088f3707446b9808502920514030800705321e6a33ec29900c22f3c33e458b83a235cc042858b1b8a20ec03080088b1736c44088df70b160e0c042837704ee34dc0f9881a8b1717241f48d370942150c29e808509060e042a08423085a162c20484891c0640d400880170be619a42768daa903734dc02885c9005e03cc0e88d730942150c29e80850906050c039876921a6206c20481ad00220414003481b887a217c70148119a6e00bc07981d11ae610cc4088f351bb6205441d87731b8a01440f9807283a334dc06184a10a8602140e8881b001221be032849a9037030c2508543093a37b40e8802f01d601ec042858b103607b410d821f0ef236c470a876b215221746c4481b853601342938e031b360f8c82c41d19b8a0744407c1fd1bd907466e2804d01d601ec042878f1c3a162c3bc90e503a1162e25085430a7a120c211842d086e10cc7018e151bee17248b28489002221b4285915683a301ec0268dc51b36062c01787790ed61f0c0e8858b0ea6045c6c447c3865a37b23c7c28b0bce32423bdc18b0eb641140e781cd019a162c097874e8dd309f453e46e39b8a080470a4689885a47b233ec5430a4e12622eecdd51c1e102c6e0458f9bae10bc6e9452780ca456222dd0391471105e20b845b01ce03ac699445b9a3e03bc6a944179a4234fc0798d6e831f050c0c6c145030d053e2a1849c829b0f4c0c340599b8a366c7018ded1c1a17b42168864806f002401b8d2100c234a46928d2d065a347c69580591a6e091c1bb838304ea0e041be833f01d22994083867d1a6d01666958dfd001200dc69080611a5234ac9078059001200dc6908d2500c234a40318d311a5a0cb42c784230233171400f8021070215042f785dc81eb1a0c6994059806e34846958d350cde1a0c69c848f1a6500de6958009006e34c4032837d01860e0c1528d2904fa01646928d2906fa0e04696833f03ee0cb45db4059806e34c40f68d2b001201946948d1f00f603a40258d2d04fa34941968f96806f030c2a1840f093603d40f685271a5600dc1408d3907c6347c03d800900220e0c1bb8381023208746968d3500b2175c6d68445228a09d418e81c280b3103c69791ff0e16016208cc0091a4a347c695804b1a4e348c01c8243031207b408b874f0f62068469640f59a56002469283e31a3e01ec68b80e900960e0c09e83770286051407a826f1a4e06241218039029e12841018581029a2ecc5288ae9169e34bc2ba854f0af618ac42487b109761d3c5d8811908b61ff207ac40f0186150c24d85271a5600dc1408d3904f640cc07a8d35064a0024692840f1a3e03a4010814d1a5e47fc4078d370c42174487486890de61b8c69e40f580120044010838306ee447407a8274829b347c695800900220e0c1bb83811b5a11148a282751a6e348c69d8247222a349c1908203175500de00480e91a3e149c692814d03ba053c02580371a4a0f8c03d804b097a12ec068877b031a063c3a981171a45063e01c803b1a4e205c697418d881e16340c4886f1a4e205c238815da3fe34d201bc3e300f605146918117006e03443bd91250ea6206c2c6888b113a04d420b414f881e1e3a0a6c40f0186150c24d84a1001234941f18d1f00f6345c074804b0b02348c08b80371f0e04f40a18145031a) (ReplayFast.packedGroup 6 0x1dac0ec8753025e2a62034c0691b890a662458e1c83a334dc0f680391bee0164706837d070215040d68e150b9244cc2fa85f30be2371470180870692141c6cd84f7066a32b20d6c2151bd900e60d68ddb1a6e47dc00381d11a6e00d40d68ddb00c235cc07680651c0600e4025801107060ddc0a1814900e61dac83f90a90532160c2ef90d51c2a115c2388db104e2433c05f91c88533001c0e880651c0601846b98039035a376c8c98d3683a306b400381d100b238348e3806683a306b46ed8dc51a6e07e401a8039000e012c02c8e0d07060df40318d73054a366c13e80ed00e629ec3b4810d0ef601ec6ab41ad9a6e37b40d68dc503a208541048e1508e236c20e8c007006a0164706803902220fc40258011028614f40a480750ed642a42c084c5237a02dc3b9825f1b6106b601c8069838a0164706837706fa14f41c085811bda0cfc6cd872d065a32cc3a08cae8073001c008802106fa0e0469b8435085200d470a8e030be621bc6e28d9b007236c40f990311bda0cfc70f832d06ca1bf437f86131c42165c3dd4039800e366c010801110de37140318d730be6012c01c8ddb1bda00ee0fc827d065a01a487281cc8073172c1108616800f074470a80391bee206c3cd8d5703a238540038705007237dc40582991ae601ec2da803b07c214f42a1848507060ddc0a18d3701ce06b451788a704ee06d46c48a8d024a04741fc804d1e350a6602c8e0d0292051414c480b807237dc382879b000e074470a80591c1a05240a2880b053312340718e030532177c2138dc500be203c1008d36901700e46fb81d11c2a35cc405881b886a34da405c7050f36355c0a381491152047e0738d36807334dc0e88e150292051c85c8db107d200e401581931b8a07d42f087050f36001c02c8e0d00a2047c6b9848d1c0610bc407411f8292051c1f480390056064c6e287050f36355c0e88e1500b238341c1837d0186039c454842f1c06122c70e82ab0516226201cc79b1aae05240a390b91b6200e40e88e1500b2383469b8d891016100c08f8e03091a35cc073804d041a37b403787b310b9047e0e88e15041a1e6c6ab803903121c14003814307c6177c2178053101e35cc03d80e70ef228bc558876b023e1d4a407c149028a038c13d829921da323c6e2480b8e0a01643e18e0c8e0b1c143cdc0591c1a04340e88e1500b238343cd8e03091619ac70e47c38b0213123cdc1d11c2a016470684751bee16d40a181490f361f0c4058457101e02dc120825f1b6201048a688150ebe433c1068d36901f1f0c02c8e0d08ea37dc2da802d0086435469b8db1102a014c10691429017177c02c8e0d08ea37dc2da8143029202e405e802d0086090469b8db100a60834867878f0f6111d602284748f8710bc69b447588ea43e23cdc1d11c2a016470687c308ea37dc21380591c1a1f0c23a8df708ae074470a8d370b6a177c01a879b21a91f0e1c183770286052405c80bd008609c23cdc05310161e3e86991548e0b001c0f5c059022238320e8cd3700b238340e8916d1bee051401a878f03d63714028879b0f86380c21485ed10be2d4c86f882101ca1c140e7827b019244146b947c39b8a1e6c02c8e0d0706051c1bb837d070205241f5848d091617cc6b98e1d05560a2c494802b008644ac6d88d891c3e0c841868bb48f3707e40f98ddb1b62010c12f91d483d71e3c02c8e0d03a245b46fb838306ee0df429e83810a8217d40f381eb07d6423c437810f0086185c6d88d890b8e387c19084ef061a13746468a9100da2f1a0f5c78f0326016470681d122da37dc70181eb0852376c08691f70706051c1bb814914ae24dc015804304e20b245d7478f80b238340e8916d1bee00d40f6878f1bb636243cd8db10b8637b401f87b10f72434c1a380691ae612342478e031c3a014c8ad479b83da0164706916d1bee00d40a381490322010c10e802b1b8a0fac0288e03085245023c7c1ed00b238348b68df7043e08846e28db11bda01443b987b10f7241141a390f31c4200d403a84290cd2380a3b9c5c3007e36220e8c0591c1a355c00381d11c0612342458d731c3a01ec69b80e7009a1dcc0f6821f0f1e37123b9c0591c1a17cc85e80070a8614f429d861b090a044402c8e0d0dbb143c26241d180b238340038d570292051420781eb1b8a017c2f681d110be208408887050ee61b740e7827b01c635cc3bc8d368dbb203c69b41d1800e103c0f58dc500be355c69b86dd085237dc2e481d083d7150c41d9147093d07460a48147217205140e880e501ce35cc84580e283a336c40f98377070237b418c806f0ed61da4854904509e643cc70f8e210e221a3c27686ce820307ac8a640599bda1e6c1f480591aae011440d886f1b8a34dc3e181011ae6013407781d11b6200cc6cd8d89019601ba437c1470292064c032802a8f371e6c40dc1010a86128424d479b83a236c46fb85c30f36039469b84330f86362404f8dec8f8707b408081d11b6212842a1820503e6376c6e280650e111e6e250853d0a8611f46fb81011ae607446d880591aae0e0c1bb841d21f2090413880111a6e03bc219804d087a07b40f98dc50e132f3c24e443d8b86010487190ce820307446d880591aae12840a48145087a376c080841d04821e6c031870901c637dc13d829d053201042e18e1d1b8a179c69b81f300a2)) (q (ReplayFast.packedGroup 6 0x2d3c0988414819b0f8c0748009009600e490580730ed21d6c86990eb0bbe10542c68d611a8a363403d80cd026204d4498874e8b1b03a4004804b007201cc3b490d30bbe10541f1875b0ed606242c68d671a92364403d8753026203322c6c0390bbe001c3ee868321de47ac6a941db9c02374c512800b1b4d01c603880e90072482c00380f1097a473c004822703b603a402580392416001c07884bd00e61da4869876b2152007c6eb8daf1aaa35c46cc862b1da2439c4048df50b82385c70d853ba07a386225ec0090022163c25e842f087310e42168e0a897b38048c78d50887310bc2148dad1be901c60788071243d053e6b087df1b6504ee2c78dd31bae37742ed90de80e303c490580e9007201c42c78dd3239e375a038c0f1213a001c8758bfd01d200e409d8a53175228940388429097a2eea09dc009009603a415986811c0236bc6fa8429087903c6074800900720e0c1be806500c60a9407890eb044e053c089813b14a60acc528414f80120194078822706fa018c1c182a50096004401c8007091610e40a78dc31b3e36dc6a3853b1b7910e621c84c0829f0024025814f1bba385c6d98d591bf214ee21a87dc829f482c8758009009603a41fc87c5068e01cc0a7828b175211cc038843514b111ce6eb84351ba10fe62f3840b039e0d261458d6681e30024032822b01e1080e6e181eb8cde371a0a7cd71086a35aa078c00900c603a401c80f11bae080c6ea814f086e07aa101cd490012018c6b380651b6e012c01c80070406430c2458ddc8407108c21a8dd1037b11cc40b40f18012018c03280e9007203c44e991cd037a07ae031841b0916044c52b41bda39a10dc2458dc104fa35ba078c37d0012018c1c18065054a03a45298113097e2efc529817f0e9a2ee201cc007007206f407881ed006e34ac69a8115040e349a0dec0f1037a08541098dcc837b481c6eb4109a3a236da078c1ed0212045401b80f10bea06f20e8c38306fa018415481e4837b06f490d8db6837b07e40fe8dcc81e307b42e2854301e2425c30c845f08861262078c52501e1045602181d08213042469582031a4d042608492131b41042610482051b9900e600381ed0a860ddc29e8381021207ac2e8803904c2010c02381bd08fe0c7408a83f90cfa0d2208ac1150e2a45421fcc3f91a6a34a40ff8d2c8693150c08481eb03da00e40088708853335c410a8d6883d704240f6854309ea19f414c8d2d069207ac69a4299821207b427a867d0a860a640f5858c853304240f684f50cfa150c14c81eb83d6110c24d44f58c02349c69481f11a5911d6085847e821f02a423f4109822207b40848d251a46045c23a8d350b8a112c30b86e3021e186c0f585d90be234ec69886fd1a52017427a8d3c88eb042469681ed069207fc01c8d2900222f3c3358d38821307b42eb85d1007209840218011037a07b4174827b06ee0e0418e86e307f204245e784751bd219ac6f74475842a35546b88e1701ce01ec0268475084610fc40e8e0088eb150c23a849e87f30fe429d46e388961c5430d45d783da175c22581eb0c03180410481fd1b3d18066dd81f31b45175e14c858d9bd208346d14299842a0a6229dcde9040236ea23ac1ed06fa0e0410a81fd1b8618048af806523b61082222ce01085237d21fcc21503fa370a1ead1dd1a4d0d2610582151a4d0a6669a82091b5d04ae0958e0a83d717d407841d18ba209b40df41ad88ee43e2095c3d51c0104562e2864c821f17148a7406986ee14f4327864d0b9a1caa02cc1470292169c2d4802a807309848d0400780b2383400380390896385201ccd37000e01647068039087e380a01cc1ad0bbe014c01c8df7006a001c211913f00a600e43c78df6807301647068445000f01647068007002200e46fb806903a237140878d7300c6380c69b8d9b085e38548b685c9228a355c4388d891c3e045401784d9022e36c40f9811f8b820c34095410f821e366a08ac5c922da0ddc1c0881107060ddc1c0822104ea0c742de410f807237dc003801100b238340878d37006600bc6d88d570bae1fd2087c0391bee0164706810f01ca11d408f8d56821f016470680391bee043c23a8d5700f607ac0f680c303a23714003804b1a6e019c08a876905321dea08ac007009601ba087c1eb03da07446e280391bee001c025801100b2383469b810f1aae01ec0888ddb04fa1dec08a410fa2da1fd408785d7044d07ae69b80391bee016470681eb01ca039c23a8d5683d7074400380c300ce00e46fb81eb0dc617cc29d41eb83a2001c06180671b8a0164706838306fa07ac1a48a5309160aaa1a4c0591c1a0a66145829883d707ac06181d11b8a00e46fb800700220164706838306ee0df46ed82a503f209f4529810d04ea44548e48ba883a301a401c8df7000e012c02c8e0d00c201946b98e031a6e10bc70a916d0b9217d48a28d571b12387c01780e70c2e087c10e8ddb0e0236c2034c0391bee001c00880591c1a0e0c1bb814503a234dc034806100ca35cc7018d9b06920394088810d1bb609d46ab802f0ef201ec3b5876921a616340ea83f916da2d74157817f170916365d7911523910fe61f1804b07f21d4c2c690de87f304c484f4349800e01a40328e0307c6366c0308d731a6e074401c8df700960164706814508ea355c01780e70ef201ec52288a714ae) (ReplayFast.packedGroup 6 0x194410142279baa089c6e041bd8002028400181bd04ff122c6e08051051200e42458497044f35bc07691d7108906f600080a100060fac033803907060df415381bd1b6e37546ee805104fe010c113843f091a0d245dd427f800e11dc01c8147028605240d6802b017e03940c88241087a36820dec1eb239a06f4026820301da01ca101c769208a121c10141eb818606f633781bc8003028400183eb00ce21bc021800103d609fc1c1837d1baa1234140427f83d603b413f41eb892e122c6ea813181da35ba005cd7b01da3572000c003014200046bd8d850cde122c6c540018072000c1f5886f00ce010c050800700021dac83f90a9026216cc0f5862109160034708800b0b9a45d2144c48b1ba907ae1f5886f00860e0c1be81eb05030aa4116852684ff07ac0de866f1acd07ae20780c3037a19bc84641bd8a8614f42a091e10afd028634180670006028402281bd008600e46d08dd1137235ec04f8dcc837b03dc0778d67092e19b46ee413b8d1e16ba050c0a100060fac0338039000e051c0a4886f0276115c23d827f03d60a24039876b0ed241fc8228281219a36946de8191108a00ac03181bc8513051c0a4804b00a200ac0c88d9e83d7019c050813b04fe000c1f5886f00720664113828900e601340f5427f800e050c0a480e501ee02dc13f8813050107ae0f580728513001c3b5907f0d060a020f5c1470292012c028802b1aca03fc448413b80060fac43780a100ce00e40a18149017e43e412080e50276002c3dc834700e6014402680ff1ac904ee0038149028602fc13686831b4102860018067000e00d40188d8108761f1a001c067000e000c31080a1027600b401a8033006207ac23d8d8083d7050c0a480bf04da35e209dc039000e050c0a482890d0607ac07280b9035a02dc098824104da205409d800483d71a0c14481eb082904c622b813101e1105601c8007028605246ff8477035a040c05f8d6d048209b40268da700e61ecc0054289800e188401c801108720a2422b80a9082a41fc098868301e110e602180110072150c29e85410482029c20a90a900163d9c0f580ed01ee35842478004882b10543b5881900e603b407b861f1ada123c6ff4415829205140298051009a36fc6b682a301c50a2602180450072050c05e80e505121dac00042898072001c85482891b0236942db81a70c9a0c342e68dfa851300e42da81eb1b06369c04f8de4814300e40038dd300a6028409e80730ed641fc854827f00d20a0622b847708f637548668dd084ff00e4003824104da002c6d0413d8286052409e40a180a6001c0a1814901ca02840168035017211ec6e840a181ca00e400381430292028405c81ad016e115c23d8dd5048209b46e890cd1b42205409dc75f0015028607285df0072050c0218da1014201146e889b90bbe44ba001c067000e000c072813b1ba637740298281005a09fa140c543035a126213fc5df0072001c0a180431b4219b46ea8477014302f412080a08277039401c8007028603dc8f980530bbe19bc7078477035a02f40168043048236cc050d1070015000e03380a10276000c8f981eb8072473a0ecc241017d03c623b847b1be5000e0c98007028e05240168003006a00cc01881d901e221840de806100560fa46c040f18a86050c29e854102923d9c0788df083b3050c0a48df901e236ca0dec143029235ac0788d608277019c01c80070286052409d813d805a04f2066cdd30326018486f8147029200b401a802b07d23742050c0670072001c0a18149014217840668dd3019e437c09ec035006637446d080f188f6034613680be819b02842f08067007219bc70280cd019f00b486f40cd8cde347402880850072001c09e81430292442c23b81ad017e040c1368d751b6600cc1448072814307ac6db407184560452033c00900ce018403880a1040636da050c0390012019c0308071000e03c405080cd019e00bc0188d40819f1784004804b01d200e40398769208a121c067827f21be374a067c009009617840748d9d10ca37ba066c009009603a46eb8d551b86385c01791e88143002400884bd014210e470040a1885e06f2038c067091e0024033806101e203a403880a11bae38046aa8dc3005e210a050c03901e2019c03880e90142177c86f802f23ce3522050c0f11ba61a0c6ff40718d12382c2178dfe80cf03c4004804b004203a401c800700e217440338e011ba635b46a8807b005e06f43bc876b0ed21dd4822875b1dde36fc6ca80cf01a209ec1408e050c4217ec87480a103b2188402585430a82126c12180cd0c92141c25d84b71565090e310801f004207761bb853d03b73b8472a40a1800e174400480210c4243a42fd801f002203a41c08541038206fc0f282410142115c379864923861a620dec4371bfe108c21a81bd1be1019e004804b01d200e4033842f0bbe44dc2ef842f226a162c6a641318b6a4352033cd99000e375c6b88d550012004421c90e71c2e1884074804b007200bc03987690eb6434c03d80710ba203c400f802106ee14f440480671c3617ec8748ee1019b18842a18649093612dc37986f109762acc067407181e2002402580e90072001c1c1837d028a43ac90584bd00e61dac3b490a921a6076c1f1807104f60a940ee82a903aa03346eb8daf1aaa35c46cc81891da2090c03d87530b06))) (q (q (ReplayFast.packedGroup 6 0x2ee003813d019a041c6ea800b005a374c03b80530072050c0a485e52236437c8768d4901ca03bc40c87c7016e359c83f90a91ba209b405d8da0827b00bc09e8d48819b041c6ea8007001600b46e98077000200e42248dd1006a03342f881db034903360ec80010892374401a8107000e002c0168dd300ee150c10180cd0932007c01080070b8a00e41bb853d0c4216bc770868f0c92192c6ef8457048209b42df8da1044f435440990ce819b0004101871303b211246e88035020e001c005802d1ba601dc02980390a86420c11380730ed2411486988791b6e126c0058039005a001c6e98077020e089c13f8ddd0bca033213fc149028a0a8c07f80e2844f37546e980530a86051407280ef1ace441424c827b0546089c6db4203820e00b42a18499007200b46e98007001601dc0838dd5000211246e8803503b6080c6f085e903b2437c0a280e501de359c15191048407080c6f041db9bc2076c0778d6700c2080e6db883f1b21076e8ae8de083b300042248dd1006a041c6ea8007001600b46e9807700a6171401c854307060ddc29e800901d2352423f8021003e01cc3c9845d0ed61da46ee907f208a18842f7878d21aa16bc3da826f0b7e08746ef8dcd1b6e1a3c8798de0820f000422580070002002c04f8dd1006a00b46e9807700a600e4083845708ee03a41fa4107800e00b400080ed8a861604262810d020e002408c849e813f111c2604077884610a4216885a805b01dc211802d00c6359c1f5800b10de36dc02880010072001c08c8ddd07f20a2c3e09125013e03a43f78d48813f108c1f5886f028605248b88dd10866375423b8e09017e01e6136822280ef00b40318d6707d6002c4378db700a2000401c8007088604646ee90c307f235243e2813d068e44e40398dd501ca06b2016c3eb001621bc6db8051000217cc01c8007028e050c0a480090056016409e9171032237446d085c3005a01d43b5907f21524534867803f88ae0762016c5c5084610cc6ea847720a1002e0088009008a002c6e8802d085210cc6e9828923a500b60088009001635ec0218da1008a374401680391b9a478c01f400b802200240218045005a000401c800700ee076c03c820304fe027c0298281001603b403a803f0ed2434c0a740ed9bf235ac0769130801700b46c5800b24310a066f78d690bca465201fc03f225a1ee204fcdf11b06369c6b68de50b8603b404f427f800e000403b8079002200242a1849908ee040c22587c2840717d40088009008a108c067847715d6193c05387c280f300040ed85f50022002403c800683b7076c03b80110012001c000803904fe004400480451b7a36fc214802d1b8e02cc2f291951ac9076e0e280770022002400380010072076c101827f8bde01e2113c5ed1d71080e0e2802d002202cc1018d6d21ae35d2101c05101da01cc3b4904521a6102c42f8e0483d717bc3a841bd802200240218477089606f20edc0110012010c0228423019e11dc0dec2231c11033e0678429086637fa067cdf1085a37ca059c38306fa0a9c0048149028a442c08180e2814303fc0244079802e00642e283770a7a18840ed86490166192a03bc00100ee001a01fc5c3007d01de2f9801106fa19a422187510e75019e183833118f1000e2e284770dba184a000c00700ce000421187c708e6000c21a91fb240207aa001c00100ce001c21187c708e600e46fa84331c16000c038c10d0359000e2198e0b0852380401a842307060df400880792406361c70b848d1ae20aa4026806f06c61da46e18077110a207c2788325232e3662000c03907060df40a481450002375c1138dc30006380403880110142039407b80ed1c1635c424782a701c502862f680ce80e300041138dc300a2019c6eb8007037a01c46d740038002089c6e1805100ce375c0018df5006a00e400381430292080c0088063014206f46b880731b5e1dac3b4826d20fe411405f8f9908ae3e32101c3eb0002019c0a38149040636bc0c880430055080e03380011bae00e40018df500f2170c1018d86844f00040338dd704fe089c03cc0f701da01e470542278002019c6eb80031bea09fc1f5886f008636bc2e182271b0d09fe0018df5006a00e4003814302923804029827f1b5e09b402180bf0142115c1fa427f80a6000c6fa80350072001c0a185c31b0e09fc07280f701da382c6b88477091e02f470b82410bca441c867427f8b86089e01c8203813e37a20dec0031bea170c01a8039000e050c0a480a100e610f43b5824120fe45bc05f40a181ca03dc0d68e0a800700e40038147028605241f485cf008a11ec20680bf21f2090413680e51b5e00cc0018dc3032621bc0158e01009601840398d711b321dac3b490a921a6433c3ef88090b82385c70d8af70a75000e01980e500a201cc3b590a9219e17042768e188003019c01c80070286052400180a1000200b401a8033006203c46c080bf040609b400240018142000c0338001037a09fc1f5840f10de011460b8df2837b019c001800107d606f443780451ba207ae3378df8837b019c00180a1000200e400381bd0406383c3378dd4837b37446de81eb00a237446b580ed037a01ca101c5cf22d506f66e891cd04050006050800300ce00e40038143029200040de80110096018c1138477091606b405f80e5048209b4039843d1b42) (ReplayFast.packedGroup 6 0x166690803700a634ac1f585430706051c1be814910de34a4152827d12e200ac08c849c80a70ddc0a1837d028a1604086918480a329a46ff84271be5012e0a1814904da02da01fc041044d001600280011a6a00ee00086811a55003e0868036800b0014000844b1a661a146954005800e17141be80050bea184c3898736800b001c2e2803f000234ac00780110096000401c80070286052401b8d391a521f1c2058d2f000a1efc23b90a9017e09041368d27005b01042e190ce801f00e400080071a5600243e3800f037a0012007c00700121f1c2e28001007201640d28aeb0c9211dc05980051ba637546ee8db71ba2359c02f84250f21002e0a38149125224ac01540059a6234cc69c8d2f1a52109486b4001800e002c002803b0002003c2fa8053084600b42e2803906ee0df4238861715d60f74028804b00c2075403880e9241643ac5308113013e0f5490b806e80e3108c3e380cf08ee03b2028c42300120164028405388461714310811915d60024028c6490f8e11dc067400f800e000400284230b8a003c01fc5ef02320ffc30b80790011003e01d910b000a00ec00380010016027c029802d007e00e4007805108520d8c6df405381ca06b4074405186c636f201fce05085210b46fc8dad1c1d00ee01d8009000e00041be80770be6001421185c50c261c4c39d403b87d6002c437803b00c6028201dc00700020df401d80770cd21cda01dc543093a001c0058070800b00b40058007000200e41c1814706fa052401d800f000a0fac4378441091a0a9424591cd12e200ac025807106fa0e0c15291cd12de25cc07480730ed61da4822875b0ce6150c29e85411ab2371c2bf82d31b3900160038001001600ec007809f000a00b401c8df1007e0024074804b00e61da4822805100c236fc205848f1c090146002853d0a8615040038001001600ec04f8df1007e3544016800f01d200e4004804b00e61dac85492091ece1dbc76e8769208a171403d8e0507f236fc2fa821d20ce074430a82fd064a1bf41b08de4807f00e40038143029211dc0d68103017e03946b6826d009a00fc6d3403b805a001401d86851bfd00fe01980730ed641fc0a18149087a00fc8a6403b8076002c1f5886f017602841f5800b10de014c028804d1ac9014e1f5800b005a04c40a48147017600ac841803b0002001c8b880530d0a37ca029c1910002001c8b883eb001621bc0168039006a01cc3b5876920fe411402980cd08ae453486a86511281033601c800b07d621bc000800722e20644029803500e61da4822837d07060a942f9802d0b8a050c0a480bf048216ec21e84190ca224a40e781cd0c2217ac19286fb1b69014e0a181491b3e014c01f843c817700ec000800722e20fac005886f005a00e40258063026201dc05d803500e61da482286850bb902ee6c98dbd1bf2378c2f3886480ef007c2f983eb0b8a18842d7841b0175014e6cf8dbd006647948a6403b807600e4005802d000a0024074807700a6012c00f8021000e00042e28d51005e01cc3b49045213a01846df840b1c0a18842f781090c9101ee00480ef023100ee01c800b005a001400480e900ee014c0258021000e00042e2838306fa21bc0319165054a044c70380730ed601ec6a38d431a7e00ec6a6407b87020df419f8145019a36f46c78d6507c2117403d88ad148e0a8454d40cd81ee03346c980d11abd03de6f18d6901a3117437440cd86fa0e04196803b067e35ac22e8a9a80ef012c0108dff1aa621bc031802f1b82365c6b7803b1bcd014e8688009003e0084074802d0016001c00085c507060df406680530be621bc03182a5022629ec8e686210b5e01dc8ab4053801200140168001000e046402940cda1a2112400040538cea3812002c005005e00c46a080070002002c002800f006600d4207854300a6369423d81d921f1014e00380010016001401a802d0072050c0a4826d01e202fc05b847b1b7a36a407f8d6a801f00cc01a81430292027c7038da508ee0342002c0530016000401c8007028605240668005001e027c23b81ad020602fc072824104da01cc3b490d3029e10f46b587df1bf1003e002800e81e3087408a4005819a103c01680070002171401c8621027a1924325845708ee11ec120826d015a001436681db03ba03dc6e0810101e10776029843d112d076e0a4814505460184071413181ee04c2002c053000a369407b83f4827b002c0668007027a103c2a1810d03b104f60a181490172191c05b4107804243c2066c00700020024010801f019a17bc08381098c420772083c0070002103c08380cd01de17143108649091e112486840ef801217142f786210a86126c25b82430c910336029803901d201cc3b78edd0ed2434c822802d0016001c00085c507060df406682a901de17d486f85830bca3564768814f043a419c0f282fd23fa37ba083c0090002001c08c800f000e0004004811900a600e407480730ed24114016800b013e033407785f500a601cc3b490d308e2053c3b590a9081e485427990311aed03be2078109239a3cc2066c0e90012018442190df0bca371a05dc61300ef0df442b402d8002001c06680bb1bba00b408c8008805b001c066813d001600b46e98077020e150c3e38dd101de076607f849a81df00e40038143029202e405b8457048209b46d085c3044d)) (q (ReplayFast.packedGroup 6 0x11847ef47018dde0d0a37fc0c302c91ba611d83848667050482087d506661fda371c84716c519be31a8231049902ee3378b06816b02d405d46df95c6032458346dd865a0f5a36dc2f90d620c72346c1b70d7e0c7a344c3cb0e711a1683187aa8d072d8c1938ae28bbb2fd41938b068b7f177460340df81be16fa340c73f18e519f635f85c28ceb3b9402f467396aa17a45f2466f95c617a45a1466d8a52156c0b18ae28cd31d0c06e465985ea09fc670823105a61e9c3eb85e91716030407a8655038a015406182908ca30ef40b14639877203240af828d066a0cb47e742d387321e1c3e7832704a20b4c594808519aa0e9c05d462b828e0bdc82a461f8e7a339a19ec28d06da0cf206ec73d0a4a339a06cc0dd01b118660da831e8c033bf40f18fa08bf70bd40a183a704fa0c642ea84fd0ead17b614681c5067d17ae0cc83188bd303241de840a8b7703d42dd81e68bcb46cc2f0c7d10f3d177e06180548bbb0c9c58d45d78bba175c5f345dd86ba0d4466045db960e01dc63040db81b608fa142cfcb1b963e8414287f68bb31b2418e45d786a62f422e1c3a50639170682f85ae8b7f036c01545bd90a216ee03080548b6f071c7d045b5838e16ce1a88fa08a0b301c612850516c5163e1bf83750635036606c802a8b1b154c390458b85f21a622c1c95912ba16ba2bfc553167d15a617b802a8a8726ac1a8893e8a831afc38b453b874a415483482f90b5d0cce146833302bd149e43f8720887b1bdc21e42a9854e127c1544505826a058227ec3cf0dee1bcc83490a7070913061db83b3170112f615d82c517e912361da848c893f01848c3448d8766311a245c2f90709121e09a815e89072cfc03b8cfa88f731cc0648ba288f3165c2c986fa88e70c5c19044718ad20562227cbdd00ee2bb2225d04307ad111e16582bb177d110e8458c5288830f4439d443f8cc216ba21ec6f30b5d10ee84582ea88731d0c64f42d38c720b4a20dc7431909105639f8c9c881715dc0b143ff90061e1c03b43f9896e426a1fac65d08a50f560e2822886c70fec8444349826a15dc0b04347836608b2193c55b237d0c5e1bf827685a7026412842a1874e0562065c1ab0459016e02d80ca81070524041428b877a1b6a144d20123f50a060fe83168257109c42a40b18ba602c208cc4510231003e2e0800e80a30144095427f879646ba13ec3a70639068601e81a084871c6c346422787ca113a0ebc2d503ad08761cb81d081e30ea407840ed873603b2067c55f019d080e1cc9160809717440254047808e44520f5c3a3235907762b791ba80cb019444241db808e16f20ecc3c51e861b7c39b41d7879e19840eb886283ab45e412541d18ab247120e7c55900fa47120dec3a90d8e0c720d6c1d32219069622884b90939053e1c582c507ad02c6202856d016104f62aa91be80ef156403b40e1879a03840b241318bfa141421041199ee611fa08ac2f5074a1e84826831882273d040b0410982c6196407e41038592214a080c3c71c8103de1e8873681eb0f2419f40f18d761ca2077c37f06e606ac138407f854e0aa403f901081db156c0aa40d18cbe1bac39940cf88a212e42414071895a03ea02cc3c500e2333428880588167156404b809f81f61dfc3c09041104a3e7c0b14059878a027c6638aa3095a0f1404f8cc707a22e141d883cf189a2a8c0648ccb0aee058c3d5878500e2333405983c5079e0162066c06121fd02ce07d809702ee2c8204fc3c500e233341e78c4d07a20f2c65183b106fa11442af8545098e027c2888cca813f2e1455180c90aee04d40b187a920ee13f436b8523199d01ce039849c80e30f1455183d106e215e4059809f00e212ac66380bb8ada0562059c3d1078a431204fc3d1078a2e141d883cf189a2a8c064857502c61eac3c287a70f0e0dc402c80fb013e2c8412980971812331c3a08cd1014f191c78a409f87a20f145c283b1079e313455180c90aea058c3d5878500b203ec042904110920dc404f857a8143196c2d7409f8a8e056203dc16300f34104424857a80ef025c0aa4071878a2e141d883cf189a2a8c0648ccd0aea058c3d5878500e20f1425a8aa280e74414031849880e302141e28aa3079e016407d40678d6216ba02fc6eb22f5016602c82bd057e2a8a02cd06f189901561e8816480a70c9c146404b808609b40e1404988de11e42a2403f806616dc433403b8aca114485b4037806e00ec10982011de500ee78081f91df100de7178e3103f638d2007c30d034d001625b86cc8007170c01f40018002001400184431a6a34ac21f80f4800700046958037000e050c0a4803b1a6a000c693804304da02fc1ff84771a7219d469940038002000c01b80ff0002001c0028003007634d40078d2b006e150c690804907fe1272024cd2500aa001c3e38d2f0082170c1f580390482029c867886f0f6234a48228f99081617ac69c8d3d023219a201dc001000600dc00387c7007604348fd40038076000401b80070f8e00140018d3500a647ea001c03707d617142f9800310de012c2dd40038be600dc00880431102000c3348d3d1a4e348c6928377070234cc696876d06320cc41838a890962144463d403b800200dc002800706ee0e0401d8d351a4a016403180ff0cd2012469e80f11a5a1db46938d230632019a02cc03700a6150c02c81eb0939) (q (ReplayFast.packedGroup 6 0x7940f185f5102a03240b28b8a81bb1e4441f881b00ce445c3c8883f17ae314c0e38067056e3e841aa8ce701ba3eb41988f3681bb019c41f879118a62f5c15b821710a21c3c2f88fab0e3e3e9c2e280dd0c2d21467d08fa5042a397241fc067074a0f7240ec22d0bea1f0484a48159c623bf410a8f008f73397477980e71d79020e04180e2862f0bc43aa429981922e2a033c217074a019c40a8317107e0bd43dc8851068617fc0f380610dde0a64430875e85331bbc40e88670531207617a83a51039219e39e847a90cb38b4719820b1c6921860db85c706350a6614c8d208f7307141568bbf10c21d6c5aa83bd105e1ee43d587d910f20a52430c0c110bf0fdc02a483f80ce1f1c18bc5eb10c2217c4288815042e05d441f831710851d7e30a88750be21cd218bc2ad074a0ee40e3886301920c5c1aa87dd1b760bc440e431781920ee45088a1516920e6c3df81351a1e1ce439b86550bee1bc414a87d70f0e03b43af80850cb616bc0db8645062d218e39e8ba28f7f0eec3df486190be019c42a821690bf2144156886110ae219c42b886510c646dc42b887710de04d45028a0910bd21e632a8f4290ef0ee443780c90f7f057c3d587a90fb21fac14a833d0caa1efa437c857122e246c42f486792f625fc42f486590ae071c431c9ab134e217a430c067127e24f442b885f8d1a216e06880a10e71215639e8be690a305ac40a48458eca1f6a421c73d18e520fe39e8cc0907719d407b48218d1e076240ec31904aa0e1240dc5eb194d206611d86e0902b019c409c0e505d9204628a8ce0901f037c0b2480b85f20c6a3e0c06102c904560a282dd022a1e3a033c79105ba27044e281ab042e1cf467380d10e72196c03347b385ea1bbc1a042178f822e943c88ce9074a085c1df83dd05ae31d406483bd055a0bd43d98be9105e34442f487ab0fb21f240e285ea8f930a541468665045e00e41c245eb85ea0cfa10bc79119d20e9410b8329878a0f7210bc7c10f662fa43c88ce9074a0ab416b874f078a2e9466183bb18ea03243ef836d05e20d9c14687790fb61f243d6815f0fde0ca468a86050bd6085a3efc0c907761f7c68a87ef0f561f64404c2950feb195439c47ef8bd246dc68847df87760d543eec7370e721b5432a8ff906711f1e81991ab0e691f063c8816b19d11ece0d5879119d20b741d287c107b91e461e98080814b0f3c05247738f361da637780f6815f02bc137474f8ed2330a36ec6f90e7514ee1d4853a8bf70e341c58afa8b7b2d24681838d0f6516de28f8d0a80cf1a34033831e862f0e9418b83188a7715bc18f815904da1cba040d08b01010296330865d0a75020604080a5053f0bd414f45b387520c721e3c6ef0da50a7e1e58700814b020414f80a505ef1aec0ee40a5853e0e9c24680810e86330c63a82bb014a30b41c5823105ee059c5d280c90ef21dfc3e680fb0cf245a217bc085013205642b68d04814b1d0c63a82bb19860e9c05a868d014a19242ce86210e720de418c81ab04c22fa43b481e50b6502963a183a7016a34140728c750576059c5d280c9095a330c24680a50d82342c17b808501f6027c3bf87850cca41043ea88070526057c14a83690db90bde1d383c7209d029650d8a1704fa0c7c30c837f05ee06ac82782ed17d21da4052835100563e840308efc878f1a3450d8a1719860dfc1bd823b0632017c0d582550e762fa481987690b650a7e14f83a901021aec078872b0ad60f1c09cc31f063a17441bc81390c990f1e14f808105a203c431e86430d760ea418f831d032206ac13083790e6e017c8d5897f1356150c2db893e853f020407283c705d61d0c072818718ea0aec66183d10b7a0a7c27e87690b662fa227ec6bf03660c7a1e3c74301ca1a340c3829f9436285c06080f70cb6017a06dc65f0b5d02063a180db02860e9c3c882f504fa0c642ea80810f420a7c2b7874e853f0bd40a183a7078e0e1418c827d0baa286c27e8341053e17ea040c79105ea036c1d3831902861d0c3b9856f02b2454c136808120f91e4684587908f8712b467f4505984a15dc28247c186f20c623c8c0db074e1234168879b0ade05640b380852156454c3168749198231cc5d1847b1a12027c68180b518560e2c118879122d1027e2568551013d1efe36a873a8f231f343bcd041019218a6199853302c5036e84587910f361de407282f50752061c1e5814501820e1402a862901b51eee6398ba30bd2343a3dcc673177d1ed682f8ee0854f0f3c33082a70bfe11023c8d08b0f211ece03e80768f371d0c3b947918e861de4168848d0ee61e4c3c8878c8f271d24639479187521e443cf87d10e9230ac04a91b30c5a18dc78a8d028f2342ac3c8879306a630ac09e8d088f27301c09e8cb88f230e343b788010e921e423b6c56b0ace1db23c8c13f185604f48df82311a1214bc3fb82f103791e3e1e885bc8ef31de43c6c74916911de60728779030d1dee04b903a8ef30e341d282d10e860f443b980a70e92340c3af84ad012e1bfe3cf87850dfe03ea3bac7490ebd1dce3a48d148caf08d432b82928edf0f5c0a7838d15f51db61c6848300ee04f460d476b871a01da3b4cbe9038e31d23afcb4900ee340a3adcbbf01922d523a8c6b104f91d3e0ac8043035a06fa382c0e50e091c6e125870983320c7a2b4c1970ad11c16070818688c3) (ReplayFast.packedGroup 6 0xc9c04a82b104621e7c3e8871a8fdf05ac3f78859057e0f1405d886f046220744238ba510ef0324371486f80ce15fc61648618e72196c32f858290b3210c63a47ef873a04fc05d806701ca0f1442b83dd02d60ab417484fd10b221841cb8231063a207417882f50fde0ee41de8b808fdf41043fb87190fde2e92430c95d12b2216a42cc85712f625fc42d481d812a0e5c3e6871a817702ec40e883f81022ca240ec0bb103a20fc04a83970d8e0ea40408c5319b604f43cf87d122d218b431b8f1519a920fe03380811819207605d8067010233a46298c0d101b0c9c3fac2b10462025441f47b38c6e3b3a341c56508f915fe39e8c2a817705ac05d857f0d061ecc48b891b04fd1ece1e2823105621b1c1ce80c90dc61ecc47788f304fd1ece3e68799072e025436082510f2f18b478a46e3877a1f543fa82928d830e5c09e84828d0725ec4bf827e8aff019c4ae895904ff0f142f58738817705ac34d8067101a0afc1e2881d046202ec5d287970d06178437140bb80ce1a6c4068231057e03241de80bb16961f2c1cb836320821de42f48cc31a220bd413f4363872e1dfc3cc87cd01f604f48df807722d212842598d0b0a8e3414316836319ed02ee1de80c904620afc2bf82f504fe211c05d873d0f562d243ec87b3038a0a322bfc399077a08c415f869b108e2c6c3bc86350e7a21f45a487210d8215fa423c231012a2116193883f8f3e1f44423481d80ce30b41e2806712b2257439e8c2b0d7e1ac442d407590b201d240dc1c50445014e3d387ab0eaa1f640294815838e0d54300481384163e92406cc75160e2fd42ee855b073618d406ec7a301b91f2e616809516951f2672f8e4d041639923cbcb63012a2b8a3c1c24f1c5d1c1609f8796849f071c77a82091dd5075e3888736822b31d45838bf50bba03be04a80b38f3e1f44127407f80fe0ac415b8bb280ff2efc1608bf480cf019c07781dd00ce0e9403f81ab0e0a045431e86c50d6a02cc04089c51382075c2d7470580ce1b1c077856f01660e94040816719b6314c2ff8b8b02b2335406483bd010a0afc04f862d22a503be03f81ab01de0c7a370c6d70a771324089c5770225045611b82d504e103be07280b3030e0514040806713820e943e580b301ca01fc0c381ab074a0c64059808100ce27044e2807f035603941bf80ef05aa04542f5853b045117ae32d87828a7711042f886e12385127e882801121f50a9e16882cf17ad02be0578f7f205e39ba0c6c0c301f502be3e48201041a3dba052d0ab19b501fe033807f014a127c0598704814b02cc409807e810703941e8818680ff02cc04089c1138a020c03385eb0c5608dc072807f0a7618640c380d9054e0a9203fc0b30102019c04185eb138227143158237074a1b140c681430ade02bc0ac80a500fd063605989c1046e019c1d280e5030e063482a831504e21f2e31e87230b8517ae04180b300ce0e940728379079a1f2a2e1c0f7018217dc3da40838b8602cc223806701ca02045eb8c53010617ac65381c71f420d5467386bb101a33542568fa31013149426245c386f202cc03383a501ca170c1e487cb830e15bc0ac831904da454a223c44717ae0adc62945c380ce181c1bc80b301022f5c6298ca7059e071c2e186bb19ce18141aa8fc70b0e3e823d0c3c107b902ce1d280b305ba1e841ee47c99c9e07d472e40b3874a02cc3e0c3c105ae0f72057c3a5036a02ba24fc3a50ade454c06dc26702b102ce0b58067074a0f140ba90ab014e0f741568607016624fc49e8bbf0eb62d545f08aed17ba0ef404b80db013d02ce0338607078a127c0598917123617d45c040b3878a019c1d280a707ba181c24f87c1055a05d41de80c901660bd42f581c503261f244f585f48f9312b43e4809711e617d23e4c2ad01f621143e442179692340c10b87ba8167019c30383a5014e0f144d589a7196e2c6c25680b301b718b439486b50e723b9406d47c192f625fc62385f58e721cdc32d843c893f019c30383a5078a0f740ba85f516e221e424f875f224e2e8a2fac3250f8e019c30382ad074a029c2fa875f0f82071c3e583550c0a3ec23e5c0c907762d2468184ad012e03ec3bf87d510111f061d280a712f625fc5838c7318c20d5430280971d8a099c3948ee50e721e0e32f91c28c0f0e9436286430e5117d6033849f8d7603c4130831e8433079481985f51ce23f2c10a8fda842f025c256868484270e6c03b4067842e0f3c033420f841e084c0fc8fb0842f019c1bc83a522321e4403383c517ae0f4407281870f22019c1e282170cd2333462983cb194e071c24f82b707a22e2c0648379074a17fc66a8319094e066407e87830f96181c10c47a1874a0de488c46e78736414a30bc4d30dce1ac42c54067a116019a155c663055517fe1d280b4893f01b43348ccc854f051411b82a70f4209f624f805483c3109c747413b9d02390c19a8e5e81bb220c390406780ce1e441d2883f01ba020c0d590af0f22019c41f80dd010606ac62983a501ca04ec5c5818701920c7c05a8319045a335407785f5212a018415f84ad1dfe1c5422f413b8f2220fc03380dd010606ac40e408398a627044e283a501ca2f5c15b861705ea17fc5c581870192050c13e86e9063206dc04181e102760d0a041c1e70bea020c40a45ff8f820bd40f385ff0685185e6298bd7056e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x147c5f04083a116020a059c09501660c9a368c095064e1c7c05940ef80ce31ec58d8c070b7e18d40cd80ee8107019c0728083030e111c12786d1193e31d45a58cc319d20bcc1dc838d07ae20043f383390daa03da368c0830da21e0e3a18ca6822b019c08a8c368da3019c041844701ca061c1768527849e08dc0e3878f1f4108de3a18c528107020c6618067193e0d3463a82b7046e0f640b58c75056e1f7a11bc74f18ea0f7430083c31281020e0418236861f01fc38f811597ea066c08a408381060c3c19483d902d62c6c2ad806718f6311c5c086d10a4e1a9c3508cb90a3e3302293cc47170203240338c7b072a3c2439e8cc1236e1ce465f848f0bd23fc43d386790a4d1b461de80c91636156c15b806718f60e541ad8cc1236e32fc2f485770f4e1e1c43f9053024a0c2c65c87210a3a19e4657806d02110c3e368816b061e1e0c35386a105e625bc19483d90f7e0ee40e387dd0192219c28f8b98867704d42bb833b20ae05824b7c2b70f7f319c28f8c728f07019c61b82b7038e1e0c1ec816b0f7d208600a82fa8f7f019c61b81c707720adc5bd80c90f8e1c7c6dd87dd1f660bc48654783986e0f7430083c301922dea368c083061e1b440b58b710e0a3f341ec873d18e646dc63681351e9d1c1615683288da30adc0e38fcd1f6a0f643e3430f80ce0d341aa816b186e2dec64e82b7038e032419483d9236e326c09a87be8107422c04142e58c6a0372041c0830d36019c072807f0da20c3c172824f0f063e843a781d70b7e329c3c3848d10061dba0ebc067038e30dc17981d68da3019c5e48bb3177e2fa45e88aed0bbb0bcc1188399064e0ee438c8704861f020c11bc0e505d20ca20ebc39517ea17740cd830f0f39020e07281d7030e020c0338237053b0f34060829d02c908de1e68237028a25bc2e68669070a1a4c368408383ae039417680828f0707942cf85930f05020e0eb80e5030e020c410892d97ae1d0c5f44821888e019c12787c701ee3e843a7861f0e1e19967e38287840239aa041c1d70105093e1278c7b06ae329a127c34d06a2321210cc1c7069a0bcc77e8dcb1f42086414387f683af1f040b581d6847341c418841d7878a0f74156869b00ce075c117823917922efc5f48b5517a22bb43ad839505e61c640a083bd0dc6156c3fc887d0fb21c84332829284730ab43e382390fbe31d211cc23b032a08bc1568067104208e463d89ab16362e041ca80c90dc61e6482987370e72049439e868f0cbe32e44bc8cc08473095c12c8255047608e40ca822f055a03941dc81c7049e030c0718063051a1f5c39b87390f0e1a3c32f848f1082041c24085c70f9211340368b31042633b2127c1c707721c641278395069a36e443c8fdc849f071c0338b7b01921b8c1278efb0efe19e407e48218e32019c61b897f160e311c5b8839505e604fc1dd836f207e414c092873d18ce31cc7af86bd10b5075e1e283dd12e2075c13b85cd125a24f449f88210e6d24b62e6862d00ce00e483483850d2624b4365802910b51e0e36886ca83af0ab434d808503ae2fa4576875b01ba1e0c07641d7855a03944b887c704ce0214033897313721f7c88281d68fbf019c64f8cc30e9e2e9417987de83af1f1c042869b03ae2c6c5c080dd01da03243c1c79f0f0a19e407d41d7838e075c433878293731a6c0338c3712f625fc5838c75188e0e541a682f301da1e743f18ee506221cdc39c81250e7a1a3c2fb8c6718e625e635e85ae92e7007449684f5227925c603381910baa448400c80670e6e1a3c42d86ca81bb156c1cd80dd01d925be13a827100864482368c51f0da125060648ba48d570afc1678bbe8d53009400b80b88cbb303404a8b288b0b1aac2c286a8849b0e2c126443f8cba10fa49bc027003202da29fc565090a14fc277461f8f36187a469c2d1059230322cec5a50b3a1bea422cb4911a62112498cc2d05822fa2033d08b00cd24ae82b83368f430e743d04901859e0b245d948d3985602545a44681875244ea334c79b0c3e33a225ec4bd18e917b62f68afb012e306a32cd0690ade050c8a985c30c42030231cc56b1e2a18ec2e145ed812a442225ec68118a511de26a854485a71f542f640bb8c6e020204fc5d10635020604c809e80e70264038406781760e9c0a182d30ade454c03383d1018241a431085c280cf234c16980bb03ba454c85582a10102019c18b89c51382336c2f58072854315bc150407398a62e2c1de80c90c5a0394042809f19aa114423b807285a7234c04082d288bf0c642ea831c85a702ec0b388d300ce03941758c53062e2e2c1de80c900ce30346748635046219a41698659199a1e9c3eb8ca7096617a40af8639051a33840e281c7065a1bb437a8bd71f923f1422f822a862f12f418b8c5291a705d405d48ad905e311a454c5570c661c82453c7ad06dd22762948720912f19548c6483f8bfa126218bc2bb0562303205dc067062e0ea405d87290e5615ac09c46c1872e025415882310d821c6e2f08250862f1c6c18b883e91171744835488583661e463068228862f05ac38d8b0700ce2bec1588b4b01762b8c36f83bd02820f141ce8719073208c43718f430f9a1954337829303321f5c18b831a8e371e4438d486f83960724894481d9d7e3e8488782831df91fbe04a823104951c6e05d80670fde33a46298c0d0732) (ReplayFast.packedGroup 6 0x1e1c03b8c1b10ce30843b684510a8a1344403878501ca0bac09f895912ba2ecc0aa852f035a301c17987f70f1e3afc40e8043044506b61e48ebf02ca203c0618043008a03ec7bd8fc30966000a0cec6b90e4d02ce11880b30ee1053e0b5831700ce0394175819d16262c1c594814f033f0d641a58b490ed22c6a0a7cb29076a08c40338b130722372c6e7814f1002200c3ea87f705e62c6c2ef82f0833b05ac07282eb0112019c0ce8bc900ce30dc6428095062e067c1258c7b06a6327406086550bbe08c41da8095072e019c0d68293027a1db43eb8c990f9e1ae4128862d0e4d092e03382438ed21d2464e419f84620ed40728ebf029e20043ea819f00a906760b580e505d602240ce8c530392025418b814501ca3afc05e856b00aa443c0218f7b1e3e114418681250a8a3f342748c6683970f5c0e4c359069631cc3b48c46816702543c380b30a5e46fa0cec16b01ca0bac18b819d011106b61188095072e1e643cf87d50f0a1f4407d824b04a2199c0cc881b0521067e061910f051a010c40d419d846202541cb8145018219540ce83b50772270465381ad00ee335431c837301ea01540e280c305221f5c3ed87cf0eca067a0d6c231012a0e5c3cf87850fa2067e12886790bbe03ea0cec0c10caa08c404a8397027e06748df852f01661f5c2ef8292833b08c43cc879f0fa2092c0ce83070606373c3fb419d9e3e35f41c8829482bf45a42f081d082a3159c367414d8c5a18dc78a8c60825f18b431b8f15192902ce1cb813f0f0e1f3c3aa81510606092a044c0b301ca061c0448c2d01662e945a587cb025e422c63a412f85920e5c11880c9077a0d8c82087d50ef217a41498cc31a2219541df86dc822b20040a7409186922d0a044c0b30122422c04441018c2208aa077c1ad0201022657d82c90c6a019c589839515c6050447888ed0e322c1c36f8231077a045458d82f30ef20dbc3aa919d052e21f43d687d7033e0674044866d02be195c1468721025e03ba08ac3c71e65024684580b3022a05345fa80e5030e0afc2bf83c516c603240338bff180e0bcc1dd895b12ae0e6c2ad813f0e3221e48db8505184a1e9c3d587ad0f0e21fc3aa87d901da414c11982350522024408e81cb03921d6412186a50d3a1642121c7210c62164436c84cb0485053608a83c70afd0456059811501ca053208ac0b30a7e019c08a8c8521160a6a08ad08b022a203442c4115878a0c9c3cc9041236e04544068c6d06922dc20d6c37f035914fe1e3880d21162162059c0b3185a05ac6748b4b0a7e1e6a2dfc697104114fe1cb813f00ce327c3b48cc305e60d2c1d982d31002200c3c391bf0a5e1fdc11880e118e90bc611883b5051a1d540e282f101e914ce20a8c8485ff301c1a58c0c85cb1a9c17f429b994e177462940b382d6149c30f80b30375086626884cf05f502ce3b4821911a61e0c1a58c0d0cba02cc17242198f060a6c179839b064e1e743c387e31006086416982ff8a3e336a169c3b3029d0a6e3a18c0c852b1e643cf87f70fa20db417f824a822b311c58d87f50b7d03be34e886e81670c24368407f80da020c5f480b3077e01fc15681150e7a03bc5f3411596aa2fa45768bb3064e1e645df875b04621b8a03fcaed17660c9c3cc83bf07ba0dcc8458b5517662efc3ad807f077a08c416940b381661cf43b48be68167019c5e48aed01660b5c5df882f0ce61e9c3c3886717c2147c42a40f98d5e43da077c6ef00d60a6c1a2406da11605ac07280ef05d21aac04183bf00ce045464f8a17143631d45a58ba5072603244178d110bd21e9c3d587870f0a01dc4338d051a16159407c806d19ee0fec22885f5096e191423e42178f0e219c2db40f98aca03e407e8085094212cc7be83fb19ed045604183bf022a4624799411581060efc35580ef022a0394174882f0a660a5429f80ed10ce021443180c9105e0efc7a187370cbe196c379873d1422285410b8d090b5e11442b284010c8a121229fc79920821cf43dd4295877e4622148c29506d60a42299d18910850456033873d23123272077c16b0d56020c1df806701de045464f8c75169630b45d28393027e14fc11880c9077a1f343e882d320820bc40b185330ff104563558115077e0f741b987010afe08c439e8844822b2fd431a81148d7b0824778453f83361fba077c08301670efc843408381de24b40778aed17d2019c5e48083073e0f6c5d98095120218d406e80b3061a0c2478f45278e862ca20ebc1d70ffd0c3e4e289c119aa336c02f84010d7a14fa10cc125235106ee033841a81df422c041838700ce03940778447049e06ec64f8c7519861d3c67483b907ae2004176821883af20141eb41bb81de03940c382ed00ce111c293878281df020c033839f07b603bc64f8cc3069a06ea077c083073e01fc1ed806701de2c4c5838b1b038e0d343008fa10f1e1b7a077c16b01060dc41cf807f01de0f6c49881d7188e301c2df8b81046221dc3cc41d780fe1f1c7d081c7061e075a498c067126103be03380ef069a24c661b884717fd219e1c98555024a054a0ddcc9f126230b43e5819b1d7e06ec7bd47df833218b4138434987760d2210cc3b91b9e180406182188f7f0d6c6604083a116020c5f487bf0fbb1d0c5eb47bf82d6020c5df8aed17d20ca41ec885500ce2f241ca91b70ce61e9c3c39053024a)) (q (ReplayFast.packedGroup 6 0x1fc0728187026e022c03f807300ce05141e89069042e07244cb80f70e9232743b486e510b61e3c1df41c9871a090c18885db0f3a1e1c418880318c215640e4838d08d2072c2b38c7318ce0494351813320ba0bcc4568c6c86230aec1da8243071a019c234856706261e1c40183d70606141412543038ed20154061844084870e3412185db0f0e200c25e81cb8ed2123416881ca84871dcc11dc2bb076a0e3410c834b0e860f5c1ff8d04842f04dc0398217014e019c21c421780fe01cc0538217047308dc63a421780e604dc10b807f00ce029c15d848d071a0864297880110061f543c3886704761d0c68542198f06330a10bc13700e61da4053879a826f01fc072818700fe04dc045807300ce32140cf839319aa01dc3cc8c53027e039429380f70182314c65383b9190a0bcc1e8814519d21c643fb822f070a1a5c17d8023002a02e413a826f0c421744324419f8606314a09bc07f01ca061c03f808b00e6029c09b4133872604ca09bc5df00ce321409b8ca705e6314c1dc8ce9042e067c66d42178ab61c641c9813f0d4e219c09287990f3a1e8c3fb87e3110608bc188419f826e1594060865519d21c646298ca70772019c64282f307a205141c9813f057e08643044137814e120a045c07f01ca022c0c341338472219a07ed0e10bd1024e012801f01c5022e10b8073055a01fc1218b07165213a4053878d00eb01fc0338b131652067c58d8b39095a0e241da83d7100e1e1440087e70faa23c447683d1028a03948db80c101ee0a5c5a186550daa1b9459f87ff026e04cc02a80c300e203f41498093011601d4117842307e60e1426282fb1fbe005420344e996521da43c6424387a20514834821700e60ab403f80670a62265c61b8c85076a0e34121878f014e325403b878710060f5c12580c101ee196c274805e8487019c1218c848a63085c03982ad00fe019c298853f091a15fc282824b0e9216f2282c48d07260a5c189879f0f0e1e1440183d703960d2c65b80970a0915fe03980a7042d14fe3b4879300aa030c3b48393014e11043ba45358c7a190c21e446987a2051483484690e5911063cf87850e9211046814531842e01cc03f839318a6149e0538cd5012e01dc3cf87850a0b177c038421780fe03940c3807f042e095a187c7431695095e2938b4a842f01fc033841b099601cc03f8216847715941dc83d1028a030432a805501860a4c10cc22f070a08643c5421787260ab4334823b18ea33a466183b506960f5c10b8802847703dc3348393027e0ab40338719046e1e0c1dc82f30a0a08bc12c823b04ae0dbc3fb903f1002219c03b830f0a5f0d2c1eb450581ee1b943c783d1028a41a41c2836310b613a60d787908837106c64f44cb80fe120e3b4866880ff422c1e28073073e019c03f80a702d6424c5768bc9177e2f743ad83930ab2025c0aa879f0f0a01c2234c63d0b85110604b807080ff05ac03f83c100e50f263518d0a87830e7c16e8328877f06bc111436d8b5e10f432f873a850b0b5c850424b849632141428c7a84970db4142824a86db339c1a78ca686d72e941a48d1086c716ac01482fa864f008c00a80b8862f0e0487b41518d260542038c2bf00e10c4e1c9886709050c4639087df06250c0e15f82d285ff0d2c66142f1875a029a169c3c900ce2ca46428cd50726025c03b84ad0dfd0a6e2478164852f159c3bb418d857e12b40c64239824a08e214ac1c505210a161a583531939092e1ac8cc0835b0d2c169414d80be15ac0a64073a11601ca0a7c62d234d02261e0907480e702240398bf5029e2d8c06482bf04962bec07281ad030d092e0338bff15f60e4c2f68c1b00ee12b481d41ad878a0e8c0338bff0ad63c543958641035a1e9c3c3886718421acc43041ad8bd230948f8886080e7053c0728073030d053632086b70e4d04be1e586dc817715ac78a872b0c76190486040b387460ca2039c0890746053c16480b311e62b8c4778b070dbe08c41e286e30efe1ce439b80730cbe196c59c856b1dc102ce04a839701120e8c0a7806701662dec61b80c904620f14371812f0f9a45a2059c39701120e8c0a780b312f625fc05d83c5029a1e7c09e91bf0bb6319c2a38f150e56190435981d8829b05344bf897b0f0a1d8c39c87370caa197c32d8ee10ad6159c6308c67095a01cc788908518b6149423d40bb816625fc4bd814f16e202541cb808907460f1405d836b0776311c0a682510fa640fc2ed8f150c8217d205dc97f12f62dc404a83970e721cdc32a865f0cb61b5477085470ad6159c8df8c6118ce1e643cf879d0c6e12b409280bb106e1f4441487630fc611a4128868708ce031c298853506da0c44351847b025646dc27c8c6c8167053c04483a3078a1ce439b86550cbe196c0d680b3077a245c48d8ee10a8e15ac08184ad172906b6064891712363b842b58567172a18dc360414f829e05ac0338bff035a303417f83590ed230aa0d6c08902d60c5c0a78bf501ca0bac60683b500ce2ffc57d8393027e25644ae81450ede2004401878700ee219c3b68c1b184211442a284cf035a02141258c070f1e0bcc6e78fa1050a1fdc141865f0cb63bf42c1848f0231092e1e8814508a215142688165101e100c839847f0c761904247843d088106b60a78089028a2fd40b58c0d062e0ed43b7880115f6019c5ff83931006) (ReplayFast.packedGroup 6 0x195403f885b0c1a06bc37680af0472086c3d587d907aa0a4210dc219047201cc2f4836b0e862e2a0d7c191035e098433a40a7814e1cca01fc1ed1db63ba41978ed7043e086c40f8ee31c563b5401f8ede814f09f407282eb0086036c37683c704fa02bc10c8073014e0a7609a829c814f010c13e80e505d60eac05a86ed0daa019c1e380af043208e403980a70e862e2c6428cd50bd20e5431985570f4e21fc172872085f708e4064829d97161d0c5d2427d82ea010a11bc24f17a22f241a58bd683cf08643a782370e86071c5eb41cb85fe327a0e0c3d102860ebc32c40af82ce010a03fc07f1435029e64f8c7519d20ed41c481ca80ff1d0c4e2407399c21d0c688406d9d8e19dc76240619fde19dc7f6404381ca079c0c3807303da079c153806100ce01b406083d100fe19a41d680af07a2051438e80a703da030442f8043049e19947d040af8ebe425c1814043875a030407b81ed01ea0dfc0218271212e02ba021c3ad01060064021853504e9020e89081c10ba21ca203fc0c101ee17dc1e8814500e607b40f382a700c2019c0368769049e09f4041871d075a0e1c053807f04e73e841698f7a81071da403981ed010501fe03f841b00bd09761cf832883cf01841e2908700d901fe2ca86e90b7e0702030c2fb00e607b403680e500c20974130833b00e607b403383c504e6469c39485670baa440439b406181ca0a740c383c50e6e0a74036807303da09cc16b82fb00ce018403f81ed078a1f1c1ff8f430caa132c220834d0f7d01fe03682d700e607b41e280610f8e0bec1cf827307fe1c7414e82ad00ce03940498f430caa17dc32d81e70a7a123426583130e52190c12c838500fe4242189c56705e20c4c3cc80e5093e030c03980670d361c8c13b822f088e2dd41a686e3188d111e03981ed0f8e019c2238483089d132e0f68c7b193a449c61b448d83da2c1c58d91271691120e18981250f321b8c633444f95c62dec5c082691731018603981ed00da09cc37b82fb053a0b5c17883ff00c20394227806708821234241807283cf469c0f3862d007241a2220c44108f618147c484bd9f6207cc73d444f8dee1bcc178839f078a024c24f8f430cb63e4c13b86430a6a041e083802701c5079e27a87b480c301cc0f6806701ca079c00d801100c202e42278483091b11ec1ad8b7b019230da241c865042a1af2227c44f08f6181476280e71cf5113e7768f07041a219214ec07303da03940b5829d05d9111e78e8f2503ea3c62220cef51dda07d4783441b8032070217dc0e500e607b417d833b85da0a740c342fb80da0e7c1e2807303da019c13983c7070e0cec13082550382469c39480150a7a1ab417d838486770f1439b806d073e0f1403981ed04e60e1c16b816b078e1f1c03386d50dca13d4834833b0836216a19dd1b700ce0cec42d441b932e0d344d543878c861adc394433b9236265c4bf89ab14120ef419d406d870e03940c38073070e019c036824f01ca07b417788d301ee03042fb827d00e6019c0f68fa105a63dec439866485a707cc735406d870e0394036818685471d24615406d81ee1bdc3b480c107960e1c03981ed00da0b4c1ae83730b7603d4151805486bb0514834863885a7039403981ed05de019c46985ed017a3afc169835d06ae32721ffc3c507460efe3af85c70b8a1ca219dc2f306750e1e1e2806d07460f74072807303da422c174406d81ca01b40c38387010601b4241438783da01ca0d8c1b104450d8e1dd833a80db01cc0f6806c8623066c5eb4305827e050457143038b8e1ca206dd1530ade0eb406d429b8d3e3262141ceab23161ca2139c06d00e509a6179813284c70e8c1ee425787460a5a121c4b319d908ee8a983af0ade036c17542258bfa436210bc3ab0169075e11883910ea907261ca8720837718d411883990e32050430482930fae1f6c3e7887f0f5a19bc0b183051139067e1d690dc81bb0d2c22540a7a0d20eb450b407f94360d8c03ac3ad070901ce845807f01ca061c03a8073014e0eb45f4807f0fb9029e03f807517ae2efc1da8aed00ce2f241c9844700e61d0c5f480a7089e1e1c18188030a5e2f4203ac07300ea037403f8b29075a0c3a06ec07f01ca03740c3413785a20afc62940dd80e601d41d6807f00ce03740dd8c9e81bb01cc03f807501ba04dc1d682d10ee612343cd83ad070e08641a583d710061e1c43387430b6d04de1b88737027e0eb41c38c5319d21c640e4819f19aa1e3c653807705e60ee43cc87f7070e01dc3cf8785012e0eb44e089c518a60afc038866901860a0c37281370f7107261d684830f1e0eb41b887370cd227044e283710dca04dc0e4864510b5072637289c1138a09cc0d7885a826f0dc413482250c1a216a06ec07500e60eb403f8067083601d4039826504ba098c1d6807f03ae04dc06e823b0e8631d206ecce919aa025c31980dd1d760c24763413780ea01cc132825d04c60ab41b883ad070e072409b879a83af01cc03a83ad099504de3b4878f091a04da0e5c34b03ad04de3b481cb1356269c09b41cb8e720d2c1eb88030f0e219c14d868b090215941f489fb026d072603a807304ca09741d6807f09961e3c33489c1138a04de3c8883a8117174c367407580fe03940c3808b00fe2ca43c68073026e029c03f808b16522c1c15d876900e904de03f82570117))) (q (q (ReplayFast.packedGroup 6 0x7fc0f381f5041a1f220ffc1d1042a07fc3e441e79ca208047b841d183a212f40f882090f9107467c48f7503fa395a0e4c68f0ba61b220ddc851037639bc0ff8e6a837708040fe8fc6833b10842cf84d682cb31441a48c3c82bf0c74347845f0bb1053e2b984f8827716ac2d086fa826f14e434c413390ce04ae8708348820f114405684bb217d03ce1e8835c81b7159c77287270e5a14b41b8865f0e7102d62b3819c81630344058863b1dc902c605d814d06e21cda057c09d0c6e057a02ec3491935012e845804b1e86196c32f817f02ea00fc52d8a8305722a4c1e287370daa3d0c32a8a37015e2a741a682f30772071c19c87e90fda1e1c3ec828f052208c40618a71073e059452582f3117a22e41b1886715922b0c8db806100b902be01f8a37027e296c45e88b915260f1439b86d5105e0f1c5648acf0c0a0d6c057839f02d6292c2bb805d0a6a0bc477083ff00c21ca455e85471fe637ac561869b108213243868fe10ec21164411405d80ba2b3a057c03f14b62b3c3028a8305722a4c1748a7103361cf456883a305060ffc7bf407f8a7a053c01c40618ace14b4395404b82fe3d0c32f865b078a422c01f8a93117222f45418061153a0bcc1dc816b14960504025834f159e46dc0ba8f8f146e424c5388231056601fc56883a301760a5c55e80bd158602740928eb080ff0e4c38c855b0c6a1fdc8ce887d06120722025ca4b00c22a7454982f311720f1439b86d5015e0e840258ad100fe0f148db8363159102be52588bd117228dc849839314e208c415980af15a20e8c770856b0ace2af4561809d0c6e1c6c0ab40af856608c41c9814107720bcc38c855b0c6a1fdc8ce879910fa0724186905281031a8c099407f8e7a2b3a030ca93078a1cdc41783c715922b3c0ba8a37212629c402e8393117a22e41d18ee10a8e15ac2b38abd1586074435181252056417202ec73d15a100fe033803f04fa01841e5823701ca0f3c17682a70086017409580c30cd218040ee91530b9a01fc1438fc710ea18542f8873280ff036c5eb405d80fe010c0ee86b7028615bc82f86ad22a6034401f827d00c20f2c11b80e5079e0bb415380af010218f403985af00ba3bf2040c03f04fa01841e5823701ca0f3c17682a701a207947d0804300fe454c31681dd028615bc82f86b907620dc405782831ef60b4c5aa893d0eb62ecc5f080bb01022f7203fc03f00c20f3c1e580d103ca00fc13e8061079608dc07283cf05da02c2030c27d016a01fc1278043028601841d59069007e039484582ed0f8e1ce439b865b0cbe012c058407f808601841d5807e816b018401f827d054e02bc0218bd716aa2f241c483b7016a2f441a583d7100241041a48be5236e036e3a48be6816b2f5c49f8143075641a43a18be922a6190c2fa406181ca00fc13e82ef016a010c03083af125a093c84587c7016102d6021827d00c20ebc1e3866880c301fc021814320d200fc13e80e505de0a9c057908b0f8e1ce439b86550cb6197c0258061049e02c2030cb5517922ecc3ad8bbf00c22fa2058c03f04fa0a9c0f38fa080ff010c0a1906904fa1ce439b83c70cb6197c025866880db17142e687168097050c06d403f807e0ab4021908b00da04da01fc067015e00fc05a80b101e6010c03f81dd22a617340a1856f21160394125804b0e66196c32f8107025702bc0958efc820f12543488072809717342b783af0d1e1b3c0ac804b020d04ae23d87490532314a083c22d0be2147430940f38086050c1e587370e721bdc32d807f075e15bc83487b481b715bc3da40cd8b8a41aa05ac0b1008601fc07280db087502c603f83c50e6e010c0a1856f22a607742e683af078a41a4347905f03b1029e1e28736814302841e48c9e81431a8414d407f807e010c0ba866880e7024c08385ae80c30ef40dd403fa11601840338043007e0ebc2b781dd22a61adc356807f078e01cc0728043028602bc053803f0c1602c402e80a08163010c0a18efd1e061ccc82f865b126a16bc779832f134d029e04980d101431ccc82f80a080ff15bc1d7870f00e708b4025815880c3010c01f806d015e0bec03983c70432018477e8f0306623b62030c073015e1cdc1bd83710e66010c01f806d05f60f1c449865b0caa086411c83b904561844306851504361eac3c287d9052608c403f80b50c92018413a407f981a1d0c6164073815e00fc021806d0dde1bb410d82fb047201cc3d587d90e263c04115866b052901ce37780cd0e2608aa036c3a1065100fe845804304fa039417583ab015e050c053803f01a2196c02e8073070e01b2039c0af04fa0bea02ec917019225ea01fc27d007e010c072823a807f017403f827d078e02bc10c86fd0a2a01cc14e803e80db15bc0ee86ad0b81017605380e5015e196c068809300fe09f417583c70086050c02e861104421834036856f20be067c2d7406d815e1cdc1bd8043075608e428a821b0f561e1405a864904ee018604280fb00e2090a02ec07f01ca02bc0538497078e224c2478655008609f417583ab0dfa07b438b85150a4a147c06d80b10452017410c82390436097c13087ab0fb20a44030832f065a3d847b5812b1ead0186030813b01e601b203fc04304fa039417580af01b60bec03f41af9dee3c3c2c48f0a80ff029c398804304fa039417583ab028641a437283c701b6) (ReplayFast.packedGroup 6 0x13bc144c0ff0afa417c082800884eb13dc7b1415d884616841f583e90ad6417c5758289088a0572063c3ed07d20fbc13a80c6815f0e5c05744e38e8e23da26ac74713dd12062d3859907da0fa449b847f090212f62b5864a894f1d343a389ca884f1d1c4ef43d589521622101c39d07b907561ea886680f7080c0b982030a2a05fc03d874d137d01ee292820302fe109c101816902fe01ec3a6890a80f715cc03d81d5040605fc257857b109241041a483c709d1121e09a853a884f1d344d943dfa0be0df41bb87370e221caa03dc51f040605cc0b485250a2a01ec21384af07bd109e2b58681095e276448689d711c226341e3813313450f7e3a089e080f7147c27182030a2a0fac1f684bb0932126c33180c300f615cc2bd8849109641043c383df1222233443389030e8203bc49243df8692058c1de842680f724544bb8575077a01ea101c5250a3e14542bc84a707be13bc262820309c6121c26a891513f223ac29e85750af6212c3c3886713221a0425e44878ae6121c2bd44e38a9e152447344879092212c820878709c60d2424383c71141138e271888e89df0fac01083ed004e14fa271c203119a094c47f82f10e822492243c8492082121c2f483c71209121e24386ef211625a2243c411084f0f1c4b443df8a4a129c28a850500aa121c2a380c30182123c1ef89d90ae605ac0b38426894f12d425788aa883712a420d44278af6212c3c383df115626cc470838d0e8a040c03b89e1129e0bc44ea43df87d60fa41ef9005084e12362178e84890f1c4c07b43df87d60fa47fd81e120250c062bd82d590522132162c00120bd0a7e1d6872c844f0f448db4203828615b482f41d58a9e152c47241d38e8e258a0e6c7471185070e3a3898283371d1c4a140c590ce40ac2714043808623cc01f81731179010e0a58043117a15fc4e28749142a1d0c50d80c5033626ac2a1834b132e04e635d83a901e21a0418f856b035604e20cdc57f138a1d241e38a14818b05a406283c71355031648d80c51e2604d428a8a08824f0f148db40ab8ada02ac0ac4121875e0562077c56b0d010316062857f07d60fa40b9816911e6246c07785150a4a147c50489db13fe04944cb8121053e26ac09a8f491c8610a47a54121938a04843a18a1a82431aec1d4831f063a0bd44d58543069206ac3d3895d0f0e08742c8868081df15fc4e287491429031e2b384ee818b22f42bf89c50b32008400c8027090e019c16a80ef0b8225740e18167123605041db80c506b20c1c1ab83010696285449f89ab0a2a2824063897f01c617a406487a71ac6075a063c1d323621c4c11440c58afe271445e848705aa17040b3891b076e0504077895d058a019c2cc801903860e2444383df07d20f5c400880320821f3c3f0887f094e145428f8a0913fe15dc2f483490242049c2648163018e03143ae87590f8a080c50d83af0ade0564042819b09ba12320cdc9ab12fe07540cd893f039a074c8d887111f69080e38c85530d4e1c8410187fd0c5e089a253c5c313890b562bf89c50a4a147450a89ff024a23cc2dd873f143503be24388bd0afe27144ed85c102ce085c48d89eb076e170c28a851f141227fc2bb83f309921544253835706160d2c49f84df135620b482081630bd2030c4bf82d501dd129e4ed88bd13d6129c1f484c51fbd170e4ed88bd00ce121c2cc83eb0b560fa450a83590b3e286c36586a11cfe3f942148fea8b83121c2bf89c507da0fbc4798187024a05144ff851f142a1cfc50d85670a8916fe179834f0dae0d8a2decf831ef207e472d45bb80ce16642d586cf03b9167e0a1856f20bd16462b589ea8b1312d4458457f807e05fc45e456387d600841f68027094214fe84590da8a6b1cf43a189ca8a6327542d3859913c21924319800720bd14be2b0850587da0fbc28245278286158c82f410d822204340044505828a1512275c6330c6a254a274c74d1341135682f856b0979132e1d1856b0e5512f63a08a0e83c310d40f0449f812e3ce2246c30b061a3e12231c82908c5121e45e8067132d01be073806e890741ec2bd422587d6089223dc3a90ac244ea230c451215911661c0837d067d114e1849008889f00fc56844478aca1212220c37106e6019419f443b8876396473e81f11ccd10ee21d820903fa3dda21dcf8b03e63eca20dc4af096a2aba1fac111021612021ead0790af5058637390e102c1053605a80f70c7605321e4c63b08a50e1e32086c30e5d0dae2bc85e286bb0eb41c3435b8776121a19dc23d07e9003e01e800e806700cc00641d58722075219cc27b1fe9073e1cb81ce86370e5c0aa43138a4a14542104279832609e2181c21d18090bfe7e88e6d08523f4a17dc0c90ca10b9600d8011016d0ae62c98420854f0ea4397429d86f20dc418d429b8ade1cba12fc54f10a507ee888825f090106ee0fd81ba85330e340aa411b89aa046a14ac5c910e10a4e2a6854919bd0a3e2a7854b0a922cd2108c927058a24ca107c3a923861cba0fdc20f051e07ec1088e5e851f083c73281f71cf50a1e2b5847c850706440c982288473064411c40a9815200aa13ec54d0a9e152c59e401380260044071427589d63db2127c7f309bd090e2a6854f0a922d0211dc4611fdd08e60c98222845b173c202421b8f4a058210cc32d06c907fe17a907c83cf11e43f241d183a2)) (q (ReplayFast.packedGroup 6 0x6440908447030e3acc75b8475127a24cc4938939119e12ac12f80c3059e0dc41d482a5125e24a418384268423084416582c1129507de1d481f6888f129c22344eb89d6148c1b885190b4616b439b85110df5146627583710326065c19f44eb8ac2148c395859b0b5a065c0c8851b09d5141606484ef895a1dec3b544eb86321b3a137c19503220ab42748279075a09ba274c19503220e8c1378008878705141e144e38c8e09da26ac36d01921a12261c38d0ab2054a253c095012e2542242c5230845120626480c48683064c0cb83cb06810abe15783d6859f0514167443b826a1b82213c3b5039d108e3a1874914390b3e1e8906884ff3c5c75982491e4109e613c82d1058e225213cc8a30592252a123c24704fe09e479e427f866a09fc7d042479f9e09fc7a341f7832e064418c4009878a002205fc24712ca18cc4a84009802e065400f8197004a07dc1d1843f070a0004004862d1e2a02fa123c6350c6e27c20fbc2cf08460e7411c824703ee166c2d686cb0326064449384270875091e291824708db25943a08958848f08e40fbc3a1002e0094236824703ee05fc05b4247832606441248247090107de0c9819108ea091401381f71d6911d60c981911d7a389c0f98eb688db18d44a24423832a065c1c2817f08e90b3e1678422887716f42368fab03e639ca211c4230322064c2d4859b0c9610ea240ce4f004e07f47b7442383260644111817f11210b3e0009069084608e416782c9124d108e2d4859b0c960e8400b802501ca02dc0c981911d823e047d38fc903e208e42114475802e007c0128143016e00221e1c3c3074641a2236c20503de39a222ac92f024a233a139c193032209ca169c2d31f41111e468809911c5111600b8025016e0bc435440b58b52166c14b80b5075a19321abc34d06ae267221fc143075e41a221ec30721662172213c95f12921a844b24423924e025446744198dea1cca134c34b04d102e60338ace8037006c00880b8800b106400243ef847a0f221f6c4bb0d150fae2b7812087d31bac330875687bf013439b43d58dea1bc4071436d8aea0bea171c0950e36094a162c6ed0d5a09ac399428987521caa143c5610e6e013439c40c58aaa0494062426b8cbe196c071425b84b609ac1c2427f86620cb47d642799e8e0cbc79b4263807e22e211fc72b0a7a1cdc834805e833f1c1c8b14109925a1d343a08bd880df0eb40cf835d0e5a18f4071404d8bee1cb43108108805f0134017806e843715d410d857a83ff115432d849c829b07fc37d401980320532107c019041d081e00c856880c3006403040b1803202c206dc01901b5080600c836c8177006405d41f9803210fa0f5c0190bd5076600c885a83a7006413f41c3803217d206fc01901bd036600c80d88337006421e405f8032017a0b8c01903b1057600c91c282770064296410d803211b2084c0191dc1038e00c85ae8057006401540c78dda1cca054c1d71005028e1bf83750631010e00c80a3015100661f78019008501ee41888268033006408440298a9e15ea010cbd3005200840f88812803300647a14069878a1cd2028c42b086e3a0a014c20503de081c73240279ee23dec0fc8e5080433e840fa8fc680330fb41f4801909420084013856b050e141423f862d0ac6042c162402787de129a010c3ef0032010c21183d480330144014801907da0fa401380210a4e01ec03480b7017e130c825407b8ac211141bb872c804300840b840518052169c2cc864b00a20f7c010807b0a4e038a03dc02900a2169c2cc864b0c9a18b41f683e900f6010c2228581000211d4240407b8052014428285a70b32193431680210af2061c16283ed07d2044423a402182fe0082028c5a70b3212f4326402184f200a42d38599018e00840f5810d0c9900861e2873704f200a4063804300f624dc1f4802120be0a24868815d096e109a010c02904f2014406381c302d60f14021807b04c6169c2cc85ab004e14f42b5864d0efa008416d823f09de1e5426285130275008603d80290b32008400c81bf179e10ec0cd41c3805209e406383a30c5a3c54021807b09aa18dc0e940c7926e129c034c57d0b4e166432583ed07d2417c242800709d6259c31b89f480a309e40148051018e159c8d38257028a01fc3168001055a01a4021819b05c60b6c0e1874712c6230c47b891f0192097a034c0c70ace469c2d38069030a04362c0848080a309e401485a70b4216641f583e90c96043449b84470402010c2ae85190a2e14c482f86130b020142223c3ed07d2111a086c0290b4e1664325810d0aba129e1008042821b04340c28042821b00a482f807b00420fb41f4810d0d060a262d385990c9a469c2744029805209e629380430b3e080603d84e8839b15d42bd40e3894e010a014c02902fe038c0b8c043021301ec25340e380520fac01083ed097e0a2424d40298052038c2c0817109dd038e08480e313a2148c29a41098e861d242918a2101c714bc2c084ee8053010c03d84a7008601ec0e68663008601ec0e183c50cc6138c021807b09d20bc40b58027003202e415f80430b421664014802101c6424c13c861503361d1c26a891f012e15d41de80c91d5e04241008eac89d31d043a38a2089c7010c03d84e2888b158482f442380f605fc25343ef8b020fbc2be850487df0fb41f5849b0042) (q (ReplayFast.packedGroup 6 0x24ca039c017001306540c88009073e09c43168001050500e600b81950322452400440259f3a00947df81f31d41009610681f51ccd007e1c480dc802f00942d4859b00e6005c32582e1031d005e01c80b5004a0414088859b002e1b340968025020a044405a86cd0072168c00f83fb0842142401d837d236e05fc05f40b580e600e401285a90b36005c3268409081a02d41708517017f07dc4e08747138d01ce0398025021602fc1f6853d0ad609bc1ed8282817f01cc01c859b002e10340748567017d03a603980e9017f02fc13740e9a34e03a2039c039004a166c00b84bf21fa042c345827f081100e601c8025035a0fd407483d907b601cc8d340e9804a042c074811103de03d2074c195032203a207ad15304ca26d44a580f504c61eca132c2cf21160992167c74d13cd09962d485a30b3616b43a6897b11de02bc2c141f78e9a1d2450841ef830200920d6c039004a0fd405f818f83de148c13740bf804a0f6c17080bf031d00e60128111004a060401282cf05c2099c0d6826505be0b64316819303220b6c499896b04c600e400681f7133a071c73182091f5d0b6e3a6859b0b52192401281050c5a24f401c874920d228441e580b5134e27ec16d872b0d021a6c4c9826902e623ba16dc5a3003e0c4c43d41ada13206b4137c26f13821d0c50b42cf804a042c2d4859b059e1932169c09d0bca0872167c5a90b3612f47be427f8a2e1032131c9c1095226d207ac94b11ba02744da4025a11603d40c1802481eb009407a852303dd009601280f504c609be3a0874d1399009601280f5032606441ed82dd0506098c27a8741128907de1e5906883df108c4e6873d138d065e4a28745090a24f2039c53d20d1009617583db032e03d42d485a30b36005c2d6802503de0a0c16780b700e607dc13789470c9618d4003426f85d60f6c14185ad0b3616a42d182cf00e6005c01281ef016e065c07a82ad04de23f446880c91a7e129c32580cf08d909be0fb85a90b36064442388c90192358469f82490c96001a0fbc98512ca23e44908095019234fa0cbc0f5118a065c4518745090a22e20cbc3db032e0ba20f7c14307420a0a0cbc0f5118a16a42cd82dd0c96225431a818f800e0a0a07ac0f507a2002c07a818f0796227a0c7c0f507b2063c0f7800b111a0ec4451817711120e3415688bf06a60f5c40090410692144445a418f81ea0f64005852311721d3445140f5801603d41ed88a3001609ba07ac1f720d203d4005843f1112226c0c788b3024a35fa0c7c00b052e22fc3a487471146060c45c40f5801610fc444818f01ea228c16d83a307860b7444c9069111a225429e83bd04620e5c39581f704fe1ae445f8183032d09fe44d8889027e06444598867024a34643cc91a31af1065e3a388b881eb10fc00583d303ee228c0c9819711360d2c1ac889f117e03d42918186831f002c44882ef04fe063c29184e2831f002c44882ef04fe063c16982ed079a41a2177c3db075a0bba271c00b117e1d2445142d3830e10fc1e782ec83df002c45188b90e9622fa013c1930322009c0f782d2899f40cc8d58732823f045c08f44b7899e118214dc3af053507be15681ee88770eec21d41e188620782102c3a9040906b61d681ac86831bbc1a043878ad60e1a0c5c18b10dd014e1dc805288eb07b440a433387720cca19ec3b906790ce60f6833883f709840fd420187960802234c3ad08d1070e1e581c2829312ec01d909d0292051c20f80430056100c86844558eae0fbc1ea444788a212ec24e442787aa1cda20bc74715dd0f7e3a38a5c86af0e8c1e2831b87be3d0a165c2b109a90b0608982ab8daa029a141c195032e0f141c242798e221cca102c1970322466a0f7c1930322009c0f782051cbd03761db80dd069109be3a687491172148c45f41ad832a064427140e9875a09da049c34b039d022604b84d4801702241d684eb01ca0b3c00583c5079e098c25a80e9010a1d34049412185761352074c089075a0b3c07284eb00160f14165400b81120bc41d682cf09d6039400b801f087e41a40c3844500fe03a4849826304de24e447d88cf05ae12d404b84d50015024e4b58907057e1352044c0e5002e009404480b7087e024c1ec80088127022409080e5002e009404980b6824308e404480e5002e009405b81dd09d6168c2cd8193032200fc09080210e2a1852090c74d1265022604484eb0e9a00fa044c089050603942758121035a27044a588dd04f2177c12f428389d612d44e041ad8382048627580e501120b2a049c43f079e0baa044d08b09d20f641d190690112039427482e90786024c1d1856b0e56105c14184b70b4640c2044c5a90b36048404483a307b241a429e864d234d0226072831b059e0ebc22383a907a20b040d68121055a064c0ca8089096a03ec06182ab05d50c6e27580e505970fac0c342c18242039417741ad89d603941314089888e13ac3c08787035a02244c9894904a6235a0d6c9e711c625442a7831a81131e1440387810f0e13ac15288d1035a022447741ad81ca064c0cb818711ba03d40d688d881130e8c1e1808911922354145c57505150a961c9807684ff0f6403f906884230d5c4c48351130d048611c8009042213ac0728191024215bc2b38447030e11d4493893b059e0ea4392845504fd048611c8009042213ac0728193032a) (ReplayFast.packedGroup 6 0x27f405d81f90e6e0f144e1882f13521ccc0b78a190d3609a40858994849f07cc0fc8737078a270c1b8816f14320a5c127420d8c461cb20fcc1f30df226a43768a130dea05bc50c80bb07c20f9410689fd0aaa07e432d817104ca26541d4860700e601344ad87290ad60e5c31689e9013a11ac312882a84cb02ec2aa839305e61a8c1a781250ece0992040c2f3069e0202137c3ad0dea05c40398643036e11ca0fcc1f31e8607e2106c1f302de286413f81f993861bb4127416f83e605bc3a189c282df02ec2ad8719027e07cc1f383e50e7a284c0938a0702de24642bb87fb0f4e07cc0938a07078e08320b7c1f302de07e2132c0bb07c20f9c09284e4841b0d244d441c3878e26a20bcc3e107ce152427040bb838607cc05d8179041a28640f9856f032a270c127c749142508360e180bb02f21d1c50f856f032a1d344e441f78ade06520bcc74102f107361e886f9219105e60f9873d142502ee0e180bb03e605e40e681ef0e82281c09389c283df283409389ce839b07cc3a1874d143105e60f9817903ee1d345034179875e0a5c10681f3049e05e42a481ef0012270a0bcc1dd22a617340ae81dd0d360f9c1f083af052e093c26f87f3109607040f98a0702f207320fbc1dd03ee454a127c9e3001226ea0bcc1dd22a6173425a815d137a05e445b41cd839a244a106c3af03e60f841f383e508ae454c0ee82970c5a1a6c0f781f7140e27dc26f84a908c620ca0fbc5cd02b9070e0e188df017623a40f988f1024e09ca05dc0bb03ee237c106816b1195083605d81f311e215cc10088db041a1bbc139420d817607dc05388de83ef02ec0e1c1f30e9a23c205dc1f302e607e405d85730386059c4878175040226dc4d2874b078e27b20e1c0bb02e608342b981c30956152c1f083e503ed08362b981c307c20f94457854b095207de13783ea838708340ba81c3057215cc0fb87190e8a26dc25583e707ca059c2bd8909109205043fe41c382ea08340f988bb04ca07cc0b38067123205042bb851f0385083646389f303e628642a5857309560f9c1f1857b109220dc0a784fb0daa059c49186d3026a26ba0fbc1f30a9a155c4f441ef83e607bc4fe855113d107be2a4854b13c5070e0f989fd03de265205dc17301760a1c2b981c302ea07dc106824f05731d14452424f82820f941f3854d0e321fec42581750e8a15ec258851d136108360ba82870e9a273a0fbc1f702ea083414341c3850e070c0fb8175041b059c3a2890883ef059c49141c3850e15cc1f083e707c6070c5018549040226bc36981f70daa266c0a783a7218e093c41c41f78a920f841f383e30da61b540a788390fe6137c37786a3143d070e0a085730e32153410681c3026a1b540fb874502ea26ec0f7898a83ef05041f283e70e32153429b87af02ea1d14452899f06da07da143c1f303f107be38c83e107ce0f942a986a703dd02ee0f981f902ea0a0c1d780d101750a0e3a687471391093e34d824e84ff159c0ca42738e8e23d2137c08506021192132c1f313861cfc50941f9807e22ea0f9c18303e501ee1f083e707ca01ea0fbd11f12d907ce0fb826f0a2226f40fc816d027e1554484857704ca273c38c81f3041a272409a826b878e267a132c1f7030222940b6890904de07e428889bd04ca422c4b685e90f4e1e1c412813d04d6253417889b684df07dc0c1851b1375070e1f383e3038501ee2a8846500f61382135c3e107ca025c2ac846484cb07dc29084b31361098e0648070841b0f9c1f1820c83ef1d240c081f6840b011482441a5834a21b40cd41f782da148c48e88c1040a27b41db826303ee15dc2888a0a84c708144f6852113ba12cc16887ab0f0a422c4c087430192287c07d82f112c205dc04a88f483ef0bec0b181f71301070e0e191908473101c202801105710896202822d0ba61c9a102c177040908468a981dd0b9a1ab40c78278840b084410287490a46060446042118a461d2447a420f86fa0ddc09d4205895a0812062c6a3018908360e1883909f508161f083e50ed6156424f420187ce0f8c09a84fb107a1ebc1a441f982ee060c46f41f78186198c0d241f38aa60f841f383e50e321a7c0f7cf9b104502e639f80b883d7019c55441d980ce2b420e9c09705f6032415f868483870f941f387fa835b018c44040a18142327468486a71a2900261e283a30ad600220cdc4b90d99065e25c84da8013002418d419580120d5a0c9c009084d06460048454829300240a4418f801209aa0b8c00907a90136004804c80df0024037415d80120b1209dc009050d010e00480428033002400c412d8012083a030c00900c102c600480b081b7002406d411f80120892088c009040102ee00480ba821b00240fc410b801207aa07ac00903b103a600481d281c700240e140df8012037a06cc00901b10376004819a817f00243da405f8012017a05ac00902e101ce004815c80730024420402b801204ea013c0090219005e00480e2801700ac004c009004e08140394009804e002c1a083d30012084401c801704e500e600582cd0011009e00481ed002e168c2cd819303221854010400b80e6002c01c817502fe1112005c0730016228c0c080bf0682002400b8027040a0842039c073031d00f601e811e8013005c11c8017016a002449940b5816a002c44881810e9a24f205ac073032e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0c11d80031fbd0a6e2b783ab0216197c14d82d3009a093a172c2c517a90b3e322863f002d0b1680281e1091a3fea141c6430d9d08066838cf907e634320f7c747147101a681991ab00d1070e3a0874715a506963a38a4c816f1d043a38ba68127422c08a80b705720bc40ae80fb034a15e414180930e8e15d468081d318dd06963a38b44822b05ac01140b785720d7405b802281f705d401140b7878a03d2049c747173d008e1a98093058a0ae41a084510ac2083c845854505e2148428d81a503de02dc88782e5004606740cd4093a11603ec04981c301260ae4162815d01f60b3c62f820102da2e4c23d8c93166e0e342b083c700de32d417580bd052e30646a581148403024c07d82b90422070e3a48d0081270d4c049815d059e03ec0e18749168a31bc2828b9e838703ec15c82c50ac21d245a28c6f015e11a46134093868203ec10082b9058a11ec0ae82cf06a615841e3806f05d602f414b8d4b03860bbc5828c3517e6024c62242ef85de03242778b1115f2045458c41c383862b821a9c177058903ee84580fa853f007421040fb82ba334c25682b9058a15841678c5106822e240bb8b270ab202bc07d8c0b0c5a0a7a1a0c16d05890cf68458c6c866743841b6430186ba017a16ac54b07e615ec16a8466858b0574162803e85df0e341c48b10858b0ae40ae830121161d345938c510e8e338c1628c0b015e0bba162c2cf058a0c6e1e8816e86031d341804313810a0faa180c2b902ce15bc0ae8b890e8e338c0378c0b05c20a2c177c0b119a50b868458c5085b71d1c6714251813218dc12842d38c8618f400b42c598a22c9c5c4808905e2334a15cc15d058a0ae416982c918510ae615c81832116057416782c48573057416282b921160afc1648bf285730b1415c839f0e090ae6162815d05a20ae2167c2bf05a23142162c2cf058a0b6c0c18ce485b70b1417082cf858a34440ae82cf05a6422c25a8c2918e20bbc12f82da85df03240b58ba085a70b4c0c182c505a63394170c7490a46344a0aac39302a90226255808882f30db482088490aea152c0bc42d3859e0e7c3e082c51a2205741678175168e153c25a8c7105a62e8403cc57500f20db2167c2c5059d0b6e0ba8b4685a70b140b582cf9a221d3467242c5858a060c3a182c50e7a148c6714115846203241da834b06660452148c1c705220cf432a86d500d10b368708252858b0a1c0ae42b98e82338214bc2970132025c57c42979832025459b42878e8200fa141c4b50f8509ae3bf87810dc61e1c1b4807683170ff484440198032062a132c0190ea508061db83b516dd03ee04b80fa83f3139c23041ef819e20d484c41a58022004c0d241c396de02bc5b040fb819203ec3bf8781208220947cf82fa83270b5c3d0414d891605320bcc4ab0af505760bc8acb02ba1cf43a48acd004e2a9a0bcc52302bb2b240e18ac903260f140bc8acd02de29bc564815d03271d1c565415d82ba064c51a8179159a02bc0588aba83272b240c981c38e9a2a9a0c9c17903ee2b320bcc741159105be1ae80f58e6e1b9407a406f81a201ba0aed08b1501053e26685670e4e1cb4361837106ee064c3138738813b0eb41788405045a174c394407b8ba6101200cc15d078a070c04e807b029e00640b7891d0aea063c2d28193141608044d680dd0da505be0b5815c8177196c0c9409d9e86057203dc5950b2605740a781ef074601840e18a0100f61df4039816f133101ee2ca81ef0b2605741d18061029e070c50081790176190c2e886410b9a25844f6809d00f6049418f899883df07bc00c4179803205e40f7c747029e00643a08a1e82f305740a780190746070c254817913d9070e3a3801882f315ac320872c82bb053c1418018829f070c00c80bb0e82053c2788127236e031c37681ef06f20f3c4b680d1016226dc057894d06ba01bc09bc15d026e063a0a7c0190e82070c13283c5029e07bc12b8179016b03c435d8857016a07ce2e8831e829f070c00c874103f207cc00c814f095209ac4918201078e26ba135c3c70162243c10089a4829f09940f982ab029d09960fc81f3137a2424100826a83f307cc07b86d502d626f44e7814f003212a405889b6829f02ec00c854f07ce0f8c241814e83e7006405d85730aea07bc0f98913137a0f440048f5f211603d44f2897506ba02bc4aa41f3824e089c48441c38e9a00620bcc9f7131e05be00c80bb10ce04943ce883102f1006605d81f3003227f42aa81f9140e05bc50c83e107ce099448c81c3142610ec4d483cb050e26541d482f5052e20b426f869b218d0a5e2bb83e707c620dc73084f8850f02ec1f380c4838707cc0e181f303f2281c13289190aee0802132c1f304ca284c0f9816f143203dc37283d1017602c407a908b13d20d744be80af12b509960f9801913fa02ec1f381691176019c0628994803307cc0b78a1904ca284c12b89c3052e0eb44ad82c70ace1a044ca81f9140e006448c801f038500660f9816f14320994509825713860a5c1d6895b058e159c3408995017600643b489e913520ecc049427388a20fe2134c3cb0de61cea132c1f302de286413f87491385093e269858a83f307e40f987370e660de41b883c5079e270c4be824f03e605bc50c872b0a7215ac34c89e90e5202ec0f9816f143218b4169895b0c86063a127c1f3049e) (ReplayFast.packedGroup 6 0x200413582af010a028c0844137878e1e6a095c8670a16342a065c0cb061e422c3a18c2d015e31d203ec173025620bc03e8b29194e032c09b8ce701c2018466d8081039e3212065cb29181a02bc221407d825620bc09c8199026e0384065807c839f181c0e887330de205c41698ee480fb0384030813722460e340b484c100fa1d246398c9d057a181c1eb88030f0e09ac04281ce8197092c2eb860705be0c5406541cf839e074632d810b031e05c412741cf81c2073c399407d82d2130417e824b0e920e3463983c3057a01f42614061875a053c31e8060839f1bc413782d31031066609c812b0a2a0f6a0b7c2c7039d04e609581730e9214545a4412b82e605a41ec812b171633845948ca72116314c0578c0d00de339c21d85bf19b642ac642412b82e605a40cc812b027201be1ae83ad01a205bc037837906023b940e88728860314e431e82d30e460c0434c413982d205cc0cc812b07c6422c3c9838d02d20af43a48ba319820d2400f87a7208232743c3880104d60abc0428be701470b7c051412b87b604ac61280af067904ae8458139188e2fd40958b7082730e3405782bd16c6301c00f834917fe410440082af02722eca0dcc37901e906662608ae316862c6c8458b07057a007c58990ab167e10ec5a480d10d761a0407885390c5a066457d83a10c7a1b940dc4199803e2c4c1a487a70f9e04d4118824d03320a7439b86d50a750f661e3817307b2339c6708b292116038c62985930b2a02bc60683ad0c0e018464283d519b50f661ec83e107c71d2468743e187b60eb43a480e30b261654303864300c232743948d0907bf1a6c24043dba1161d2461580af18e50f660b9878c825704ac10e43d5899203121e1cc9d024a342215ac0c3222504ee1d4813a855f0ed415a835107ad0a661f98ec881530ed41a582f301520aba135c559053101c606482bf012e09ac03843bf8e8e318a1c2c74d0e8233621a7c74d19a50ce63a38d00864f2afc67e8c1d027a2cea157c38b076a0aba181c74116590bb63a08b8e85cb1d0467242e3a116020a002c00514c10b763a08c1085a328cc10e8a6c847f0e9435d80f106ba18f411f429b820a015213fc60701c509f66388c6504ae31ba13bc4af198d00de3a6803684c31d1c5cb425d844e06d212ac747161109463a38b72848341e401441fb8e8e325a0fac74716c907c63a08747185d078e13e8257051d074635680168377035484a41b980e6162a04cc1b9012e026457941b9a3f2289a0dbc2c904a100161688004836b050c33440938006024a0a8c27b08e902ee1cb82e2813b0ea4039872a81131d1c62a407f86062c5a034c3a90d8a1ca201dc605067100de3a38cd6800b0afc1648bee800700ec1cf87c101120b9401d83c5024e0224001839f07ba070c1ef807f00260efc0e8400380760a14289800300760224002806905e214541cf861b035642c40f181ba800b000c00280690112000c178851500760e7c0d580830c3605ac85880b70506032401b40698a26145401d800305e202240d5882f00d2186c178816b016e15d428681f502ea090c1e28739017607440db81fb094201e43a38b0903ba30e2044c3c10075020e3a382ec80270b741cf826104aa004c8d38729070a06e40da8150800700ec0018f428027098412a80130105000e01d800304b9004e14d8728800700ec28a82dd04ee123c24b85130c36106c0b5801307ee0ab41cf8241105e02ec0ba90fb0112190c13f809d0c0e020c16281f1179a2f6c5e1834f00050c56289861284ef00ec13b825c81770f1405d4277807605ac18a82ad0a2a0f1439b865b02e205d413b8327011220bc1e2839f032a181c29e910284ef00ec16e839f04ee06e40db8083078509de01d839f04ee190c1e1c515055a00ec0b58088862b00ec1bd82dd05ca095418a8736811302dc3a38741169a31dc0448d06862b00ec16e8515062a144c0f8c579098a106c0f8437d8a26186a0fac74703e90c5601d82dd0a2a15e40d581950a261314281887a85db1d0463b42e5905e0a0a0f8c61b03e107d63a08d0c83571d1c3a08bea814706ac0519060835f3c140d78ed283e300340fa820b03e23ee20facfed03ea3eba14dc31507090a0e40f81e3206646ac20941dd8a9e075201dc03b03ba085e3a687471555077601d80bf026f46dc1bc80c70dda04da05fc74d0e822ab201dc0bf05e200ec0a1c74d078500ee05f82f10e9a089c8db837d042e00ec12184b505c902fe28680be81c3197c20c40bf8e9a02fc28a83c32116181c176829b028502fe3a680e10a2a422c1e180bf02871d1c66b8c5516562e3415f8088817f0a0c0a183ab0ade07742a291c1017e1ccc248850687871d1c3a08cea85cb1bb48db80c706f204dc845874118ae01e45c740e18e9a12d40b380e10a2a20bc17680c100aa1e3c2c9848f092e0f0c1d686430a261ca404e90310baa08a417243c3818215e402a849501ee05142b885010a890a6e14d81dd22a6106431e8072826f0d7409b806e85db030407b86f1031d0b96176861b03760b921d8c67d031d0e8616980f0871305c4399412d8ad604b2106c10d032102fe10680be86d315342a78b2c86b3153c2a48b2486af3324590886719010a0e1d6853909a61cac141872c86a7335c04b8b2a8683124479f42ef828e11da11dc451093204640c74003801a)) (q (ReplayFast.packedGroup 6 0x4ae2a781bc81e71d1c64340df82d205ac079874d01be1bf41d283d1028a15e40da80c10c0e042c0c7872905f2096c19040df81be008c2b9857902562aac25a8167165600a442687850322015401b8353031903ce0b585790e9a03cc09682f5036a0ea40a8c45f01c504b62bc80df01e6050c1d48191018203dc085812c81e700141e8816701e60ea435d80f503e61ca2079c303017e015406184b50af2097c1438c1081bf1434001816b000a0bac11381cd0f1e15e40b380550186046c1ac81b901be06c40df81b5038a054405781bd02d603cc552415182a230120e2ca5503162eb20dfcaab0316303a0dec4b5020506e63a38b2a832303cc0da418b896a097a0a9c7471699052615880ba81e70ea4079412f8a9e152c59d40bb846202ea095c3d1023b1a3407a411187a208fa06bc04b02d2035a087c107096e0b3a06bc02b01ae0b7c084811105b206d46298b8b078e20441de8c85046e329c07fc2f3038e0d2409a892a81af04440158c0d036a2e2c64280ff020a043c06b8c52821f00ac674863502820e5438c8231077a0f1c65382f303ae1fdc3d3887d0692043c670814919b504460158439053600ac0da80ff055a1d0c5d28111076e00ac00f8d11236e04ac1b880ab169504461e38cc280db01b4835410f8d4e163207fc04b023903b6179919c819714f40dc91d2805700ac0bf80ec805715ac01580ad0c8e0fb2052c4510ad612ec23e404d872e4692023c4790b3a1932015c169009a00ac0bf8c0c805700ac0268110805703fc015817f023a15ac340817f009a0474673805d01360294653402b81fe00ac0bf80ef023900ae07f817f009a00ac065811d097611442b583a905ea16cc36290af037e011c087402b823a013425d8ce7075204bc65381d119c210ec66d86c7064600ac0de80d301aa081a097c235023903fe07f817f0162047207fc04d01fe04460bf8b8a81ff03fc0bf80d7023903fe0bf804d190a339c0b98b29022203fc6534111810216fc66d850d19c103fe0268c53023a12ec0b98b29077a0acc2b58ce7190a0f2c07f8cdb0a1a3384097811117ae054c1bb84610316139c84441538ad60e1c8bb875f20d904461e584bb0ad604441bb846109a2054c0c5c2af0e6d054e25d908907da076c8dc804282230f2c1de82310ad600ac1c380c308161eac3ec9113051a19540e282690e76088c08882af03b640da097c50d097604140c5802a81ff219c1ea879919c21f5409780ff0caa0ad2096c65b0e5211e432640a599c210ec052407d8ade09ba026c04d00fa306c06b8169009a04b46038bf5057a05cc57d807d183617ec5b1819102a62ffa0c8c56b0d020a8a0a9c3b50696007c1eb8c2510061e1c433850d184104b602683c705450376201847e80bb0bd42d983a9079e1b1402e404d87a604740588169009a09aa04dc09b0c76190410681710d6a093a04dc56b054e0cec09686c50cc20642026c04d07a604740b985fb01360374058815303a315ac22884bb01fe0bbc06a80430d16046431d81d10711054e18081df0a1a0edc16383d710061e1c400904102c614a40a987490785077e06180ff8ad6114425d81e90d9a0bbc0ff841f008604640c7817109a639542a240dd81621e3204dc82f009902461ad8073a2fa444a02ec6b501ba043485d83ef03be01ca026c3d3023a05cc2fd80ff009a15ac1d4872b0e5a1b1435a810b0c76114425d8017107e1cca026c3d3023a0c0416383b707a604741eb8801100641043c3805d0122219c06b83b70ad60b1c22884bb01620c1402680c303d200ac1bb84b7031e1904200847c809b41042058c6d197e08c404d402b870e15ac0f481ff0cbe01340c7802b062e12da11ac3a9050503762b5804d07de037206bc0d7046903fe1e9811d079615ac25d828306e6062c1a180ff055e1a2a0c5c4510976126c0ff845106ee0dcc1e5856b067e0d0c03282af0316047a048c0911635017602e8c7a860b1d24684430187a602c412542af8c76190406e42838ad609be395872d0b9a038a135c74917450936320812c846b198c223407d87a601f20f2c36706c506e602687368333416c79d835a823b01f40768cd50e863412076c07d01da05a45ca40ed80fa03b466a874900de340a076c07d19aa306c163838b076e1d2468180ed18c20f3c1e391b5196e33fc00f8349192a410442b880107ae45cc1a8810d09fa2f72076cc1b058e08c41e38515196e33fc00f8349192a1e9c35d80f10f9e18b4384824c8197339c6538bd706aa181462981c701da164c0f280cb1f620df423c40ed99ce329c5eb83550c0a314c0e380ed01960a0c2c38ce10dae3fda065cce717ae0d543028fb71f621b5c065861a81db46ac2dc8fb08197144c67040a3899e16d204dd0410c51023e1d6823f0d76408203ec16902e60c1403e80cb01462e2c594912318a604e4653808f026e3382047c3bd19d20e6c2bb8349026a1e9c3d481610f0e21fc3f580ed1152026c04781b50d36006464283a50d1a06e418e401987361c64179811d0d3a0c2c3528755066e08d400c4139878e06d2051c17300fa032c051830e826f14540da40a3a24605a4051882f098206d43a191b7018e31d46618379057a04ac64f8617076104ae1c6834b07ae200c3c3812a8147448c1c68169026e1d0c5d28d1118ea330c15e8349003e1e9c8208c9f0f0e) (ReplayFast.packedGroup 6 0x20e01c81c3016e15d4845808306da03e401c81c3096a41044248028829f07c417180390386044e1b680c9077a1eac3ec8879037d0446089852b043503e60ba81528133026457f40bd851e01e2055cbf102662fb2052c29705962be204eca770b7e2a1204ac039218901fe2bc813880c31d1c5be403982fe1d3401c807f02221d1c04a8c8680731d1c0888039017615d4055807f017a2cac286851301f2027466740398af204440da80610ad60bf403f80bd01ee1bd40b8814f0e4e460c01c80a482e3190431d8170815701842bc8111015606d2030c747022215e40da817300fe02f40b480bb0aea00dc2548b2b2116038462a80af181e01840b140ab875e02aa088c51502210256845809482231d340e780b100fe073c1a7817305c2044459340ad8e9a02b20e7c07f0a2a1d34172407fa11601fa0b1c54f03aa03e20abc1d519bd051e3a38b1482871d1c57240db8e822f2a04fc74116fd01fe0bf807e813b12bc0ee408f95e22b9c07f8b1e80ff1d343a3814302e601fc62a8b2b02d202ec04783bd19520f2c071873700d21b54643809d01b608fc3208c0f015e335a04ec54f0ae603e426488670f321e1c82088371096058c27c857b0186103c25084a90d9a00da047c74702e62cac2a7857307720d2409a87a720821e1c424808f2156321c0aa8085013a09cc66784af0af50276595854f19ae12a410d408f8692410442481350a9e1d1c2b980f9026614ec2bd8c870daa12a439980370cb6197c2b5809c80ff0f1c0a18173013e05a4058806f02ae01fc2a785730af61494047409f828605cc2b98169016201bc56d8b2300fe152c254857a80d30bd41d480690d8a027a048c3bd012103fe1a680fe828715e409c817302d2073408c854f020e04d41dd821b0e821d340a18525039d046e3a682dc820f1d3408341198e9a0c0a07fc3bd01fd01fe424884b20821e1c1a4807e821f2d042438b1e820f1d0465540f98e8e3372056c7411911002e08d800a808702b425d8565020e051c08c863f0086017c0f4865f031e043c1c080f8847f0eb411bc56704dd074e25681d2828f15940a3407189e201c2065c377019508d60448c36812b0bf404a40438976010a10ec2f3114e0d220abcadb16b62e1c0578b6a809b055c2f0804c80ff01fc652420d9ea2116a103cfef048a3f120a3c14709a21e2a0ffc2f7030d07ce16685e883bf18341a341a189ce012206ec6b101b904a61688ab8811b04a404681a082a71d040a941db8e8e1d0466241d18b2616541264145828a00a206ec6bf021a0302021c56508a20354069804301ba002a0e7c4af19a107363a682ec831b1d1c60740bb8e9a1d1c5c64095812a02ec0bf80928177022406f809500e2063405d81750aea12a40e78af903a607320e7c28b039902ee044809500e2073c0ba8009166e306419c82b301e218b405d81cc839f05fc15c41cd82fe05720c6c39d02fe062e07d815d05722b8415f809316c202bc05d8797172501c604a818b011206340ba83c5024e05fc0018747039a01c40578a72839b07bc1458afc831b062c04a808901be05d4093817f000607d43a380af15c9062e0c58095011205fc0c68003024e05d428681cd0f3241041b68747157d07363a38326837f0ac4889418d8012049c00183bd0aea070c0f88f4305f6032411882b1112d062e04a80df0a2a098400480b682cb153c2a48ade812b022404a874d0a2a0b9417b80ef164e0d3c088c0af00de302a04ac08901be025405ec74d05b502562bc81b50e9a1d1c5c6809502e62cac0e88037015e303c07081ce812b000c5558005181e032425a818b05962cac04282a0811f12a413b40898112025461a808f0e9a30cc06f8b690aea1d0461d825702ea05fc0c88a75096a15ec424904106920f1c61840958a2a023e0448747187102260478089078a04743a0809481330eec09a821a812b023c044817f02ea049c37e80df03b605942a7809504fa026405e91bf0f3241041a481bf022102f6543825714fd02665fc825717e10256044808f02ea05fc06f81db02ca15d404a818d02220f1c53b84d9078a080c0bf82e902ea15e407886810d7603bc1e383230a4a02f462084b5109e30fc2628099053106361dd8135055614ea04ac17f024e31c40ae8bf301e203bc04a862d0a4a317c0e68c5882cb049c5138b0502ca063425a83bb026a152410d41db824e2d5c5b78ad7147e075e2b981c58a9e46fc25a8240837f095c1e38c42831b2c2c12b8b0282cb0f1c57f408f8e8202240b2808f037d059604480df038a06340df874d07521aec395856b17de2c04627821d0f320f1c28a904102c9073625182d4838b022417b81bf8e9a315a0c6c74d16d5022606f808904a2020c0ba8575037e09542a7817f0e8e31bc54284b50af6212442590410f0e0d240c6827f189106fe0ba85750a1a064412a817f0012000c1df84a90af6212c3c3821d0e8e2fda0c8c54f0a922c0a088c3c7189502263a6808881bf05a406f874d022205ac619411182d602240c88111037b1d0462b419194f2059c5808bef000a177c0c5418d9612094c5fb4145a0f2094a06fc16901bd04b63a387411941037e06f874d028a04b406f816b0e9a15e4079828706363222096c0df0e9a04b40a2c16b151504b606f874d02ce05ac15f857917f62c3407980bb050e18dc64480b11905))) (q (q (ReplayFast.packedGroup 6 0x1401c804d01de02fc02e8013074e15b40ac8085024202f202ec039009a000c01b80ef017e001403083a70bfe15b408d805d02b1018601c804d000600dc07780bf000a0da4030404d806e000c00280b1015900de0018075096a000c02680370a96001403a806180f202f2026c74d0099017604282cb017901362bc8003036a001402683a90ad61cac35a81d105e200e403a857500c2051404183eb010a0b2c044809b00ba043401187570daa02643a38ca880c3000c0c6404d8e9a03ca014c00500f20222009c03906d6000e0018029073a0f1406580b300260f1405a4013809a181c0098f4301d2202c0c7404da11600a400180390166001403882e9078a032c1ce81951e8603a42b587370cb6197c3be814d0c9a06cc2c74003800605ac05b802900e6422c0264003805201840018073878a0472001c03900c2000c15c83c500520e7400281c303260f740449093055a0db406481ab0f561ea43ec87eb00e6076c17a839d02a10186845814f009b0f1401c802904060ba41e284fd01e900a6014809d00de0182014d08b00c2049c04e807f0052001406f8b5916f212d402681f715b10186014800502d6018204ec029000a027c047c0c10cc6037a03fc08f005302741d180a7015600a417884b502ea00140f180790f820222014d08b02ea029c002809d015612d4044836d208221242ba8029016201fa014c02915e902ae84580a7013a001404480ab05e205e40fd40ab814e0014044836d0f4e1e1c04e80ab04a607dc0a340ab800a1d1c60040a7813a001405580bd000a00e43a38a95014e01bc53140ab83ee0272053c039000a1d1c54a8a29015e02c4547409d814e0e7c3e08005025a029c1e080db013a00e409382b901120db406482b70f561ea43ec87eb00e60f1c00280aa814f001405e80a70226027205ed08b011102ae3a08c7e814f00143a08c02813b001401c8741152d023e002803902d6290203fc2b101920a2c12f8b0e80e704d4148404d8ae60512002d08b0e9a01cc047804d05fa00e404e80a5038212d4058806f05d6001428f835901ee0f4407a87130072089c0118573018215e402a848f092e3f5433b857b00fe212c29285cf0f0e0bfc1ab40a5807215e41088186813b01cc047804d007229e4049c211016201bc5168aa5015e299a03fc8091fad01ce047807300fe01340b381190072024c2b980bf0e9a12d43a0851f0a9e055a03fd08b011e073401c8073017e1d3425a81bd057e1354042807f075611c4149807880ff00e404790c480e7023c0398167007202fc25a857904ba04542b9811b028a0462039c08f02360e44026807f020e0bcc84581cd020e0eec01c80bf02360b243a6814105d606f41b6823100e61eb41b786550cd61ccc3898dd8811f05ac0ba808e80e70db406483bd00e502661dd81350221023e026809900de02642bc8039073e0ca416b80930782027405280a7050e023c58540a7809a0f0416b8039012615cc04e8579096a0a1c053851f03ba2e72053c4b50a9e03e428f8be3197a03fc63540a5878e013204cd08b009a029c04e8127078e12d4055809915c22c1405880a4813312d412b857301322b5456b81650af60e44118884b0f9e06dc0588adc813312d412b80bd04ae064404c40bd816202f2055c04d014e00e41d183c7013a049c055810303162dba081c257024e040c60f8bf30666219a081c575038902ae25a82570ae602ac0eb81dd16bd02ae12b85730a9e01e40a280aa814f422c04e8579050e12d401c804d024e0ae42b983c7014e2b9c0a28b66814f12d428f8243014e1b540818b0b077a043a081c0f918d607cc611409d809a02741e0839f0072049c0ae832905ae01bc01c8741009a293c5438a5f01fe0f1c550409d82ea422c04e40f98ae6075204ec0390e820134093815d013a095c1e380f9144628fc5248a3d015e1204523869b099503e612b812702ba03e45198a27145613241de8135058103e607c8a6d0266299207cc0f9069204cc3d38787016204a207cca77015e02c454d409d824e05745278a3b078e147c5508133158d02560a0821c809b00e42bc804d036a01d404a81c10106153c04e809300aa030c3a684b50e8e040c607409d8ae6013403a8579036a02540e080830e9a12d43a381630ace11a460785df02550256845804d017601d42bc81b5012a0bc401b84ab0a961d1c3a6807918a902562bc804d036a025405d80750e8e1d3425a8c55181e0c4c1654095809a0252041c74d037101d601c8216809b05ac04181f72116013401c80930ae6020c178812f01f20f14026803921261f1c04183ff05e2024c2b98003019602740aa8f430cbe1cdc37d868f0d2e1df403a825b04b2008204ec0390e8e027454f80ff14b903e6026828500720134049857301060bc407c812f834a050c25a874702a62e5a07cc083009a00e404982f101f21d1c09780e3047e190c3be869b029615cc2408c6903a633f20aac747082e2f040e98bde829712d403c825481f300e40268093010607bc3a380e3047e190c56283df0ef90136845804d01f2020c0fb8195028609542a384b500f1013684580f9010606542b3856b029607d43a38b73173601345cb414b8a9e052c01c85750e8e12d4106824102a9054e12082a481f3020c01c80f903ee07ba07cc08300720654845856b0e8e2a1453980af157d) (ReplayFast.packedGroup 6 0x9c28d8cc9018a3204087813b03a2042c1bd8733032e0f2408f407f80d202d203ec73d004d01ce0c1803880df05d401d8177016900ee01d8749009b148c013403b807600ac041402780e601340138042809b023c5c8807f02f605f40268cce804f023c6778b9100fe01bc55b804d012e333c0138cf904261e7c3c2826300f9023e03f8183199e2e4403f908b18ba01bc55b810905e2305428d8cf102ee14440218cf301fa04f203ed08b18b901ce0b6807e80df060403f404d809a2ada034c18303022a8a026ccef21160134021817700fd01361e980e50ed61e64820874900fe31742f485110045012e8458c4c8087026c02185231665010e04d81830e922c8201fc03f1946060c06c403f81b21d242918cb0807700dc03e403982ea00dc0bf8009801200fc08d400980720264047800901b600ec05080a6807700fc01c8043009a012c1e287370de23d0c32a808f01f2024c30390930ebe043404a803b01ed012e0258038809b20bc021c15d008600fc03780b300e642ac05f804d00d2038a039c03f00e6024a037c15d007e024c03780738e7a023a037c03f012602641ea80bf008602e42df80f900720e8c11b404382d600e601c803f80e605ac021806f007d010e039876901de012c07780f9014e026406e804307661d0c047816f0162036a077c099014e01cc0b580dd0e86023c07780db014302bc05040738142061c13d80730095028684580f680e70f14101807301ea13f4174407980f2060c05040d3871e0e6404f405780ae411408e400b8456088c0d981b1020204a424e80d301aa002c0d641298cb6017c1234127903e114425d80d10376126a091c02b02fe04e2090c55f0f1504762f387bc82371cf404941198e86341a041c743010504460888e53042a3e42088c20b04123a42028c111058a078402841159e7e0672089c73d19ad044616281110866109474841119d0e10b47fe40e181c20b4a087c561051103ce087809f057a03ca05bc0b7057a03c2087c2b3058e0222084c7430e9233e2052c0a50056029a083c55f211100061c18377000218b4138841c820b00dc084802b0129040e015817f036a004c1d2868d01ea0de406b82790639004e0bf81732246004c015813681ff02240e380ca81f712ec08281e881af0e9434686db031d000e00180d68057000c01540a180060282025c003009503e60018a9c81ef000c54140f380062fd2078c00318e903a60018d0481bf000c5a540dd80062aa206dc003157903660018cae8197000c65340c18006330a05fc003158502f60018ce08177000c5c540b98006292a05bc00319d102d60018ccc8167000c54940ad80063212055c003193d029e0018a70814b000c616409f8006303204ec00317d1026e0018b308133000c51b40958006296a049c003159d023e0018ad08113000c629408580062e92041c00319ed01fe0018cf480fb000c55a4079990e1d0c650407180060604674404380062aa454e834b152500662498f3e8027000c0338169171600ac6748719190a2ca41c98ce118a60ef40098c0d046201c404a8ca68027000c6428ce1003201c400940198006314c6708b8b190a01c46538003026a0ef42bb802b19d21c641c9813f02660d2404a816119b61e9c3d482330246010c43f87eb003222a466a40678006019c0c0802b02d21d0c64f8d1116962e940388cc3026616da038c003005604e2033c067030206d2033c003030200aa01fc003007d01860018c0d0622321202ac175000b001407d851500a900fe01f800315521d0c568405d8006072a02ac177006e00e60018061155100a617c87508027000c6538ce70b7e2e2a002d08b02ee05d40018005002600e40338005002600e401480030e862aa2014c2f7005100e60018c850e86000c1088c9e8053000c0ec401380060014009823500ce2a0a009c167000a004c01c8175000601740ba800300aa00a403880758006019a038cad121562b0a014c003193a2a4c63d8b7b04961b5c0f28028807305d40018039000a017602e80b9000607aa02ec0030a65004e002805d009a000c64e8a9318f6004c5bd405d800a00e402e817500a9017638e84d900ba0e9c17a815f0da500e6002817500aa00e4001806700c31d2456740398006327c1d7803880bb000c20a405580062aa40338c84809b000c0338a4b159e10ec54e403980fa04e2002c16700721d0c002403982ee000c01f800302ea2aa2014c2bb076a112c2f44005800a05dc001844e800b00140bb8003007e2a0a002c17700060014014803f149500a60018037057a00a400f8a9c806f000c01f4029875e01f2009c0c903310016001817702ea2e2c674856f075e084467385bf04de329a001c74d0026000c0028029006e00e40e082f716ed00de00980030af206d40e080ba8053422c01b80290006001406f80a4806f00dc01480130006001405682ed0236037c06e83cd0c56186406c8054806f004c0018005006e023c56d4037807200a402680f10c5a00dc0028149017901360098003000a023c5bb40398026000c002808f05d900de0098003000a00e40478a428053004c0018005011e02ea009c013096a0132009c03702b6000c01c857900ba07fc026801300060e142a5908b005101760018005015a00dc0ad80a4809b00dc0018005007202fc845874d01260222009c0370006)) (q (ReplayFast.packedGroup 6 0x3a5c01d901880d301a4035805900a2400a052c053009a38ea051c5ef003d01567248e4500aa392a00bc063002d001607580048007041c00140a1a102000a010c0210005027e8518002813b0484001409b841e000a04cc1970005025e0cd8002812b41940014093819e000a048c51b0005023e28880028117157400140898a42000a03ac16d000501be25c800280cf15f4001405f8abe000a025c5230005010e0d08834808301040218e9f00aa3a92021c02700b2409a020d00f1d1a00ec805402d809a014c74f402b8b02000a009c05d00260012014d0990005007e30d802d0c25002630d802d0c390016002805f154900160218005151e00ac0334005800a017c3a48aa4800b017c5528abf00822b040258a470012001451883c700522a6c0ae8133003e2ae416390b514d5010600487430081019e3a18ac0809705b400440438e922afa020c183154900f6021804a805b000c2c0806f0b8a00b401e867b1fdd00f62e385c50b9601bc01685c9055a00340f6867b2052022418487b71dba067a016c5cb00de00342e485c50b8e00f40168002807b07b47f7900720523f5c0208707043e3eec10c8f64805b17242e385cb00de00340f6802d1fe23f7c7a6803d1e4500b62e285c9020e171c83285cb00de0034307860d0b6207b4016821f00ea019c279808b034d019e2e285c90b8e41942e5806f001a183403390090e3e0c24383831f1941019e3db85cb00de00342e380670612022e1838f2e80cf3b742e285c9020e171c832806f0c1e18340f6806701161c7c7de8f69065a0d82033c5cb00de172403a800d0b8e183c2d881ed0e0e019c74e8f690e92023a045c51b040100b67e88fd9005a1c1c38f83090f6e080443484d90b0900b6016808b048a3f42047c1a70f6e3b74140835f1f7a0cc403285032059022e01681a308a63f7a044c1ed005a401c33d8fd0805b0104016820709e63f64122902880e333143a18ca88097012c803403d89ba00f201cc0390c661d0c089403995a61d2401c404ba02a012c74d406f800617142e390650b92183c30680890942000c083805d00262b04037818500e10226306860f0b8a17242508003020e017400987430e7a044c0c28abe8087022402180511d1102267ff80591d25021e71e804d1c710216043808500b2015473d40879fbe39e40138fec810b39d401d8fe081073d8c02c8f5481030604001406780ce405c74e804b201101fe81180591d4101f602a80271d3501de7f78e7d00b23f8a03ac00d00660104742406780ce40040288e8a80cf0164033406f8e920462036c68f0115006600c81ac80d73a340218e9680d3402c80c804b1d3d019e74a80431d390186751902500a2407202fc1830011009e21a802680bb12cc01340598866009a02ac431004d014e217802680a310b4013404d8856009a025c429004d010e2128026807710dc013402188920082002c3d30009002e085800a807301c4556400b821e002a01bc17300a900ae23d800a8053143c00140218a36122200bc0190841004e2528026801700ac01d4003a11600e401b800902d2002c3a180bb0086032c00b8013013e18d40698719005606d407980890042031c05e813501a21ccc014864f1dca000c02f40298462050422884bb093207a406180d501220d6c210866b0ce2014c3088fec804300e400587430026027c044823101e600dc00481690176010c06583bb002e18d406981410e3200ac0da865b00421bb402f80bd0c1a04d4001864f1116049c11440039e8a13f400140218caa00dc004802b00da021c0108fc9065e0cac7e040218006012c3068540802f00e401b8009005606d41e380170072002c3a18013013e04141618635006e0024015908b05ce03fc8198fa7019a222c01040178072004c00b908b05cd005e01c8037001205a40058743017600ac0da806b01960eec009809f020a0b0c31a80d302821c6400b80ff099e3ea47d386710c9e12ec7d1401780d6032c04f83cf07d20aa43ab822f06fe0dd411e805f08be02b403080ec802700dc0818008801700dc0048103002600dc0048039005601c40da80a5058e422c078804301a2002c32780e91dca0134028802909fa005a028c037001200ac05780de809b00dc004802b018203c4038809d05ce028a005c037001200ac06080f100e2049c005809d05ce16d2005c00b01f62214025c0f5031e1b94358829d04421c5a005c4bb08a2002c0ef849901ea063c1b886da808700dc0918008802700dc004802b0156000c0b48085028200e403881b502e6019c8da882f01e202dc060805d1b9e02a400980a4807f11340288026807701d4004c0550011009e039803b00fe00ec039803f19a2009c66580e500b246dc03e402780e600ec0268cc900de010c01f8cd1016a0604034805900961e9c3c38357027a1cf4604873901ae009a025c073007602d40b68b8500d217a4025404d80e600ec28d80b4807f01bc021803b00e602d401f90ab19020e4c0418cc700d205b42868077170a332c3cc857720820bec025403f807601cc05a8cc9007e3204040804c807f00ec0398083198e02d42b0806f0086043c35a813b08f60ea41e783cb07a2009c3968c4d007e2e1421d8ccb015e03846044081807601cc037804301020f5401f882f1995020e01d8073016a083c2b0806f00861e2c22880b1098e) (q (ReplayFast.packedGroup 5 0x5604a80a100d900360218049002a467a003c03f222200d400381c9063d001e0068006801f0244044802b0096002c004803f222200d4003838106ee0c6404d800d8ca6013401e8052801700ac044804b0122023c005800d0146007c00e8068801b00ac020802d047200bc70d8e13007634f2005c08f01120244006800b006208e2005c08f01220224039804b010200ac010800d001e01941a2806700ea00dc012808506621c0c65d8b83153e2c7403884110e66026c62485f90016005c0648c7d024a3b4a007c065068a012c0098031004a02140118703001d00c672a802e804701941988335010a36ec017400f80ba2a7a006c02100e6023c0408023005602240488007007e003c01a8703222213dc19881170222003433f8e911f22013c0188189060e0d941b0804d0fe2081443590a904ca0234765400d8122022401f911100a20032010c0890096015200ec0990041003600e8091011200fc202808f009601648138479045a0014888800d23323b341248e990b620c9401a807b204a0c3401981a90f6e3b747f68209008a0d8202cc081202601cc0478058803b017c048808f1c16027404b805b0d2a467c11d801d211601d4040910480b7404c0478073204e020402cc2750045015e098801d233d015600480a30e65007e2f9801e80a70c2c03c4051887a0032026c06100a2014c0268e9c80a33a5401d9016808b01ec244803d800e1c2c3838060805f017c0548049106a00bc00a80110229003e007803d1c8d003e0078f5b00763d62003c007008a3f9c01d8fe8808b014c0288fec807b392c0268e48806b01ac01a8f2900a23caa01ac06b014a00ec793402d805a409c7528051203d00be237822c804b0154041802700763d4a00cc6771d31003e02880531ec5001e73c8e77009a39ea002c007000a00ac01e809109120a540228092800f00ac00280071d263a6c0268ea0800f001c01d80512035001e8118053202900160158005001e01f403f40058056019c003800f003200bc71b8e9b07e200940478881006e020400d8e2908ba0012017c08f001e001c00c80591e1a3d9401a83f1004a01944408fbb006e020400d80771e5a3b3c0fe805b005d009602f806f2111003e003800f00de000c228805f03f23cfc054400f814e003c80685f30096007a007c0871d12001c007850300ce0d04399400f8c06001c05580651cce001c40b82391cb2009471f808b09da139c3c48ea90a8a38dc00784910f62015c7534087810e001c05380ad09fe0272056c007014e02ae0fc80a98126027402288710b2e164c14f84d6814f02440478238810f00ec015900680d7021c71d402d805a) (ReplayFast.packedGroup 3 0x44807300960244047803700ce0204015800b0012001c03285fd00ae10840088063001a0004002800f03ce11e443880250006004c00d8019035e00e40738ec9004e3b32007c08f0112019c00580070122015c032800e8003012c047808900ce002c003802b0122015c00685fd084200440328081106a0004007c4590a8a1244344400188f21674324864b005202741368267000100362fe800d001e027c1bb83ad08820274023400f8b9a1a3c07186fa801b17f4396809508824292003c0890096002c004802b00ce0244047803f001e001c00a800d0449)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33994 : (runProg 6 (evenMask 217) (s33994,get4 s33994 0) p33994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h56 h64 h76 h80 h103 h108 h120 h127
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z7738,(R u1 Z3 1)⟩,⟨Z999,Z4663,Z999,Z999⟩,⟨Z1755,Z5440,Z1755,Z1755⟩,⟨(R u113 Z2617 113),Z6578,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,Z4820,Z1158,Z1158⟩,⟨Z1973,Z5598,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R Z6837 u68 68) u92 92),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z382,Z4197,Z382,Z382⟩,⟨Z1310,Z5104,Z1310,Z1310⟩,⟨(R u108 Z2218 108),Z5804,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u64 Z3057 64),Z7112,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4411,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1494 93),Z5253,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6194 u74 74),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3393,Z7507,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z7789,(R u65 Z27 65)⟩,⟨Z1028,Z4724,Z1028,Z1028⟩,⟨Z1815,Z5489,Z1815,Z1815⟩,⟨(R u113 Z2708 113),Z6682,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,Z4004,Z270,Z270⟩,⟨Z1192,Z4847,Z1192,Z1192⟩,⟨Z2030,Z5650,Z2030,Z2030⟩,⟨Z2959,(R Z6869 u68 68),Z2959,Z2959⟩⟩,⟨⟨Z469,Z4246,Z469,Z469⟩,⟨(R Z1358 u74 74),Z5138,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5958 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3183,(R Z7233 u74 74),Z3183,Z3183⟩⟩,⟨⟨Z904,Z4472,Z904,Z904⟩,⟨(R u93 Z1529 93),Z5301,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2513 113),Z6354,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3456,(R Z7567 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z4771,Z1095,Z1095⟩,⟨Z1850,Z5523,Z1850,Z1850⟩,⟨Z2777,(R (R Z6766 u68 68) u75 75),Z2777,Z2777⟩⟩,⟨⟨Z299,Z4039,Z299,Z299⟩,⟨Z1213,Z4874,Z1213,Z1213⟩,⟨Z2069,Z5699,Z2069,Z2069⟩,⟨Z2988,Z6977,Z2988,Z2988⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4302,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1408 u92 92),Z5176,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6034 u74 74),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z7334 u75 75),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z933,Z4534,Z933,Z933⟩,⟨(R u93 Z1581 93),Z5337,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z6418,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3501,Z7625,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,Z4799,Z1134,Z1134⟩,⟨Z1943,Z5554,Z1943,Z1943⟩,⟨(R u127 Z2831 127),(R Z6809 u68 68),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u103 Z346 103),Z4152,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1241,Z5067,Z1241,Z1241⟩,⟨(R Z2158 u44 44),Z5738,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3024 u63 63),(R Z7060 u75 75),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R Z747 u16 16),Z4359,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1437 u12 12),Z5216,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2358 109),Z6114,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3333,(R Z7368 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z982,Z4584,Z982,Z982⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5398,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z6486,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3564,(R Z7691 u92 92),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3620,Z7745,(R u1 Z10 1)⟩,⟨Z1003,Z4676,Z1003,Z1003⟩,⟨Z1761,Z5454,Z1761,Z1761⟩,⟨Z2652,Z6594,Z2652,Z2652⟩⟩,⟨⟨Z250,Z3978,Z250,Z250⟩,⟨Z1165,Z4826,Z1165,Z1165⟩,⟨(R u103 Z2004 103),Z5606,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2893,(R Z6843 u68 68),Z2893,Z2893⟩⟩,⟨⟨Z389,Z4211,Z389,Z389⟩,⟨Z1322,Z5112,Z1322,Z1322⟩,⟨(R u108 Z2269 108),Z5844,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3067,(R Z7125 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5262,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),(R Z6214 u74 74),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3412,(R Z7516 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7809,(R u65 Z32 65)⟩,⟨(R (R Z1039 u68 68) u92 92),Z4755,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1822,Z5497,Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R Z6726 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,Z4010,Z286,Z286⟩,⟨Z1198,Z4854,Z1198,Z1198⟩,⟨(R u56 Z2044 56),Z5660,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2969,(R Z6875 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R Z480 u12 12),Z4258,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1363,Z5143,Z1363,Z1363⟩,⟨(R u45 Z2297 45),(R Z5978 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7259 u74 74),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z908,Z4495,Z908,Z908⟩,⟨(R u93 Z1533 93),Z5313,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),Z6369,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3463,Z7574,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3758,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1114,Z4777,Z1114,Z1114⟩,⟨(R u108 Z1858 108),Z5529,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2781 u120 120),(R (R Z6771 u68 68) u75 75),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z308,Z4122,Z308,Z308⟩,⟨(R u56 Z1217 56),Z4889,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 Z2084 45),Z5710,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2993,Z6993,Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4318,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1412 u75 75),Z5184,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2330 45),Z6054,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u56 Z3282 56) 64),(R (R Z7343 u75 75) u92 92),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨Z953,Z4543,Z953,Z953⟩,⟨(R u93 Z1591 93),Z5347,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),Z6442,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3508,(R Z7638 u92 92),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z147,Z3847,Z147,Z147⟩,⟨Z1138,Z4803,Z1138,Z1138⟩,⟨Z1948,Z5569,Z1948,Z1948⟩,⟨(R u56 Z2844 56),(R Z6815 u68 68),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z356,Z4167,Z356,Z356⟩,⟨(R Z1250 u120 120),Z5073,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2165 108),Z5745,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3029,(R Z7066 u75 75),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4376,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1470 29),Z5222,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),(R Z6126 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3351,(R Z7374 u75 75),Z3351,Z3351⟩⟩,⟨⟨Z986,Z4603,Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5410,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6510 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3574,(R Z7699 u92 92),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z7761,(R u65 Z19 65)⟩,⟨Z1007,Z4698,Z1007,Z1007⟩,⟨(R Z1787 u39 39),Z5462,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2674,Z6618,Z2674,Z2674⟩⟩,⟨⟨Z258,Z3986,Z258,Z258⟩,⟨Z1171,Z4831,Z1171,Z1171⟩,⟨(R u103 Z2015 103),Z5614,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2927 113),(R Z6850 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z399 80),Z4228,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1330,Z5121,Z1330,Z1330⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5855,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u108 Z3081 108),Z7165,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4448,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),Z5274,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R Z6246 u75 75),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3422,Z7533,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z7844,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z4759,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z5509,Z1830,Z1830⟩,⟨(R u56 Z2745 56),(R Z6736 u68 68),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z291,Z4016,Z291,Z291⟩,⟨Z1204,Z4861,Z1204,Z1204⟩,⟨Z2048,Z5669,Z2048,Z2048⟩,⟨Z2976,(R (R Z6901 u74 74) u75 75),Z2976,Z2976⟩⟩,⟨⟨Z525,Z4265,Z525,Z525⟩,⟨Z1370,Z5152,Z1370,Z1370⟩,⟨(R u45 Z2303 45),(R Z5994 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u127 Z3255 127),(R Z7285 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z923,Z4515,Z923,Z923⟩,⟨Z1553,Z5318,Z1553,Z1553⟩,⟨Z2522,Z6382,Z2522,Z2522⟩,⟨Z3488,(R Z7582 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1119,Z4784,Z1119,Z1119⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5536,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2785,(R (R Z6795 u68 68) u92 92),Z2785,Z2785⟩⟩,⟨⟨(R Z323 u39 39),Z4130,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u56 Z1221 56),Z4896,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2116 109),Z5715,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,Z7029,Z2997,Z2997⟩⟩,⟨⟨(R Z692 u16 16),Z4334,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1418,Z5194,Z1418,Z1418⟩,⟨(R u45 Z2334 45),Z6066,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,(R Z7353 u75 75),Z3319,Z3319⟩⟩,⟨⟨Z960,Z4548,Z960,Z960⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5358,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2555 113),Z6454,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,Z7644,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3856,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1143,Z4808,Z1143,Z1143⟩,⟨Z1961,Z5575,Z1961,Z1961⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6825 u68 68),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z365,Z4171,Z365,Z365⟩,⟨Z1254,Z5086,Z1254,Z1254⟩,⟨Z2189,Z5771,Z2189,Z2189⟩,⟨(R u127 Z3037 127),Z7089,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u80 Z813 80),Z4382,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1484 93),Z5230,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2381,Z6146,Z2381,Z2381⟩,⟨Z3357,(R Z7490 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z991,Z4614,Z991,Z991⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6534,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3582,(R Z7709 u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7774,(R u65 Z23 65)⟩,⟨Z1012,Z4703,Z1012,Z1012⟩,⟨(R u103 Z1796 103),Z5475,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2678,Z6662,Z2678,Z2678⟩⟩,⟨⟨Z263,Z3994,Z263,Z263⟩,⟨Z1180,Z4839,Z1180,Z1180⟩,⟨(R (R u103 Z2024 103) u111 111),Z5633,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2942 u125 125),(R Z6857 u68 68),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u1 Z421 1),Z4235,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5132,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2280 108),(R Z5887 u74 74),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7204 u74 74) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z883,Z4459,Z883,Z883⟩,⟨(R u29 Z1509 29),Z5293,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),(R Z6270 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,Z7543,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z4765,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,Z5518,Z1845,Z1845⟩,⟨Z2754,(R (R Z6755 u68 68) u74 74),Z2754,Z2754⟩⟩,⟨⟨Z295,Z4030,Z295,Z295⟩,⟨(R u56 Z1208 56),Z4869,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u103 Z2058 103),Z5688,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2984,Z6951,Z2984,Z2984⟩⟩,⟨⟨(R Z533 u12 12),Z4278,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1382,Z5160,Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R Z6014 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7323 u75 75),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z928,Z4520,Z928,Z928⟩,⟨(R u29 Z1564 29),Z5329,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),(R Z6405 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3495,Z7606,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3797,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1125,Z4790,Z1125,Z1125⟩,⟨Z1930,Z5545,Z1930,Z1930⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z6801 u68 68),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z340,Z4142,Z340,Z340⟩,⟨Z1230,Z5060,Z1230,Z1230⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨Z3015,(R Z7056 u75 75),Z3015,Z3015⟩⟩,⟨⟨(R Z722 u74 74),Z4350,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1426,Z5209,Z1426,Z1426⟩,⟨(R u45 Z2338 45),Z6086,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,(R Z7362 u75 75),Z3325,Z3325⟩⟩,⟨⟨Z970,Z4568,Z970,Z970⟩,⟨(R u80 Z1640 80),Z5371,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2575,Z6471,Z2575,Z2575⟩,⟨Z3540,Z7664,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3866,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1147,Z4815,Z1147,Z1147⟩,⟨Z1967,Z5588,Z1967,Z1967⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R Z6831 u68 68) u92 92),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R Z374 u16 16),Z4182,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1287 93),Z5096,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2210 u44 44),Z5786,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3044 127),Z7101,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u80 Z817 80),Z4401,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1489 93),Z5241,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z6178 u74 74),Z2435,Z2435⟩,⟨Z3382,Z7498,Z3382,Z3382⟩⟩,⟨⟨Z995,Z4652,Z995,Z995⟩,⟨Z1736,Z5429,Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z6554,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,(R Z7725 u92 92),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,Z7739,(R u1 Z4 1)⟩,⟨Z1000,Z4667,Z1000,Z1000⟩,⟨Z1756,Z5441,Z1756,Z1756⟩,⟨Z2628,Z6582,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,Z4821,Z1160,Z1160⟩,⟨Z1974,Z5599,Z1974,Z1974⟩,⟨(R u56 Z2859 56),(R Z6839 u68 68),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z383,Z4204,Z383,Z383⟩,⟨Z1315,Z5108,Z1315,Z1315⟩,⟨(R u108 Z2223 108),Z5808,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u64 Z3059 64),Z7116,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4412,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1496 93),Z5255,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),(R Z6198 u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3394,Z7509,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7803,(R u65 Z28 65)⟩,⟨(R (R Z1036 u68 68) u92 92),Z4751,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z6690,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z277,Z4006,Z277,Z277⟩,⟨Z1193,Z4849,Z1193,Z1193⟩,⟨Z2041,Z5653,Z2041,Z2041⟩,⟨Z2962,(R Z6871 u68 68),Z2962,Z2962⟩⟩,⟨⟨Z476,Z4247,Z476,Z476⟩,⟨(R (R Z1359 u74 74) u92 92),Z5139,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5962 u68 68) u74 74),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3201,(R (R Z7240 u74 74) u92 92),Z3201,Z3201⟩⟩,⟨⟨Z905,Z4476,Z905,Z905⟩,⟨(R u93 Z1530 93),Z5304,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),(R Z6358 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3458,Z7570,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z4773,Z1107,Z1107⟩,⟨(R u108 Z1852 108),Z5525,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2778,(R (R (R Z6768 u68 68) u75 75) u92 92),Z2778,Z2778⟩⟩,⟨⟨Z300,Z4040,Z300,Z300⟩,⟨(R u56 Z1214 56),Z4884,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2071,Z5700,Z2071,Z2071⟩,⟨Z2989,(R Z6984 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4304,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5178,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2326 109),(R Z6038 u75 75),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R Z7335 u75 75),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨Z934,Z4535,Z934,Z934⟩,⟨(R u93 Z1582 93),Z5342,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),Z6426,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3503,(R Z7633 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,Z4800,Z1135,Z1135⟩,⟨Z1945,Z5556,Z1945,Z1945⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z6810 u68 68),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z347,Z4154,Z347,Z347⟩,⟨Z1244,Z5068,Z1244,Z1244⟩,⟨(R Z2159 u44 44),Z5740,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3025 u63 63),(R Z7062 u75 75),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z748 u16 16),Z4360,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1438 u12 12),Z5217,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2359 109),Z6115,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3335,(R Z7371 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z983,Z4595,Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5401,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6494 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3566,(R Z7692 u92 92),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,Z7746,(R u1 Z11 1)⟩,⟨Z1004,Z4683,Z1004,Z1004⟩,⟨Z1762,Z5458,Z1762,Z1762⟩,⟨Z2663,Z6606,Z2663,Z2663⟩⟩,⟨⟨Z251,Z3981,Z251,Z251⟩,⟨Z1167,Z4827,Z1167,Z1167⟩,⟨(R u103 Z2009 103),Z5608,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2895 49),(R Z6845 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z393 80),Z4212,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1323,Z5113,Z1323,Z1323⟩,⟨(R u108 Z2271 108),Z5845,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u64 Z3070 64),Z7146,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4427,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z5263,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),(R Z6218 u74 74),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3413,(R Z7517 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,Z7810,(R u65 Z34 65)⟩,⟨(R (R Z1040 u68 68) u92 92),Z4756,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1824,Z5500,Z1824,Z1824⟩,⟨(R Z2731 u125 125),(R (R Z6732 u68 68) u75 75),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z288,Z4012,Z288,Z288⟩,⟨Z1200,Z4856,Z1200,Z1200⟩,⟨Z2045,Z5661,Z2045,Z2045⟩,⟨Z2972,(R Z6876 u68 68),Z2972,Z2972⟩⟩,⟨⟨(R Z483 u12 12),Z4260,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1364,Z5145,Z1364,Z1364⟩,⟨(R u45 Z2298 45),(R Z5982 u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7266 u74 74),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z920,Z4496,Z920,Z920⟩,⟨(R u93 Z1534 93),Z5314,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2518 113),Z6370,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3464,Z7575,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨Z1116,Z4779,Z1116,Z1116⟩,⟨(R u108 Z1861 108),Z5530,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2782 u120 120),(R (R Z6773 u68 68) u75 75),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z314,Z4123,Z314,Z314⟩,⟨Z1218,Z4891,Z1218,Z1218⟩,⟨(R u45 Z2095 45),Z5711,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2994,Z7003,Z2994,Z2994⟩⟩,⟨⟨Z671,Z4326,Z671,Z671⟩,⟨Z1414,Z5185,Z1414,Z1414⟩,⟨(R u45 Z2331 45),Z6055,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3283 64),(R (R Z7344 u75 75) u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z954,Z4544,Z954,Z954⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5350,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2552 113),(R Z6449 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3510,(R Z7639 u92 92),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z148,Z3848,Z148,Z148⟩,⟨Z1139,Z4804,Z1139,Z1139⟩,⟨Z1949,Z5570,Z1949,Z1949⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (R Z6818 u68 68) u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z357,Z4168,Z357,Z357⟩,⟨(R Z1251 u120 120),Z5079,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2174 108),Z5750,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3030 127),Z7082,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4378,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1474 29),Z5224,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z6130,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3352,(R Z7386 u75 75),Z3352,Z3352⟩⟩,⟨⟨Z988,Z4604,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5415,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6511 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3575,(R Z7702 u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7770,(R u65 Z20 65)⟩,⟨Z1008,Z4699,Z1008,Z1008⟩,⟨(R Z1788 u39 39),Z5464,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2675 u120 120),Z6622,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z260,Z3987,Z260,Z260⟩,⟨Z1172,Z4833,Z1172,Z1172⟩,⟨(R u103 Z2016 103),Z5619,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2928 113),(R Z6851 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z402 u68 68),Z4231,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1332,Z5122,Z1332,Z1332⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5860,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u108 Z3086 108),(R (R (R Z7177 u74 74) u75 75) u92 92),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4450,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),Z5279,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R Z6254 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,Z7540,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,Z7846,(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),Z4761,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1831,Z5510,Z1831,Z1831⟩,⟨(R u56 Z2748 56),(R (R Z6737 u68 68) u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z292,Z4022,Z292,Z292⟩,⟨(R u56 Z1205 56),Z4862,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2049 56),Z5670,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2978,(R Z6905 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z528,Z4270,Z528,Z528⟩,⟨Z1374,Z5154,Z1374,Z1374⟩,⟨(R u45 Z2304 45),(R Z5998 u68 68),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7311 u75 75),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z924,Z4516,Z924,Z924⟩,⟨(R u29 Z1554 29),Z5322,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z6386,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,(R Z7583 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1121,Z4785,Z1121,Z1121⟩,⟨(R u109 Z1905 109),Z5537,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),(R Z6797 u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 Z330 103),Z4133,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1222,Z4901,Z1222,Z1222⟩,⟨(R u109 Z2121 109),Z5719,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2998,(R Z7045 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R Z694 u16 16),Z4336,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1420,Z5198,Z1420,Z1420⟩,⟨(R u45 Z2335 45),Z6070,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3320,(R Z7354 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z967,Z4553,Z967,Z967⟩,⟨Z1606,Z5360,Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z6458,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3533,Z7652,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z164,Z3857,Z164,Z164⟩,⟨Z1144,Z4810,Z1144,Z1144⟩,⟨Z1962,Z5578,Z1962,Z1962⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z6826 u68 68),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z366,Z4172,Z366,Z366⟩,⟨(R u29 Z1255 29),Z5088,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z5776,Z2205,Z2205⟩,⟨(R u127 Z3038 127),Z7095,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4383,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1485 93),Z5232,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6150,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,Z7493,Z3359,Z3359⟩⟩,⟨⟨Z992,Z4615,Z992,Z992⟩,⟨Z1723,Z5425,Z1723,Z1723⟩,⟨(R u113 Z2604 113),Z6538,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3585,(R Z7718 u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z7782,(R u65 Z24 65)⟩,⟨Z1016,Z4704,Z1016,Z1016⟩,⟨(R u103 Z1798 103),Z5476,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2679 u120 120),Z6666,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z265,Z3998,Z265,Z265⟩,⟨Z1181,Z4840,Z1181,Z1181⟩,⟨(R (R u103 Z2025 103) u111 111),Z5638,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2946,(R Z6858 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4236,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R Z1355 u92 92),Z5133,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5935,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7207 u74 74),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z894,Z4463,Z894,Z894⟩,⟨(R u29 Z1510 29),Z5295,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),(R Z6274 u75 75),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,Z7544,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z4766,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1846 108),Z5519,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2768,(R (R Z6756 u68 68) u74 74),Z2768,Z2768⟩⟩,⟨⟨Z296,Z4031,Z296,Z296⟩,⟨Z1209,Z4870,Z1209,Z1209⟩,⟨(R u103 Z2060 103),Z5690,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2985,Z6954,Z2985,Z2985⟩⟩,⟨⟨(R Z536 u12 12),Z4286,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1383,Z5162,Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R Z6018 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7324 u75 75),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z930,Z4527,Z930,Z930⟩,⟨(R u29 Z1565 29),Z5330,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),(R Z6406 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,Z7607,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1128,Z4794,Z1128,Z1128⟩,⟨Z1931,Z5546,Z1931,Z1931⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z6803 u68 68),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u103 Z341 103),Z4143,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1232,Z5062,Z1232,Z1232⟩,⟨Z2154,Z5733,Z2154,Z2154⟩,⟨(R Z3021 u63 63),(R (R Z7057 u75 75) u92 92),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨Z724,Z4351,Z724,Z724⟩,⟨Z1428,Z5211,Z1428,Z1428⟩,⟨(R u45 Z2339 45),Z6090,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3326,(R Z7364 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z972,Z4572,Z972,Z972⟩,⟨(R u80 Z1646 80),Z5379,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2576 49),Z6474,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3542,Z7674,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z4816,Z1148,Z1148⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (R Z6833 u68 68) u92 92),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4190,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1304,Z5097,Z1304,Z1304⟩,⟨(R Z2211 u44 44),Z5797,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3049,Z7102,Z3049,Z3049⟩⟩,⟨⟨(R u80 Z818 80),Z4402,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1490 93),Z5242,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6186 u74 74),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3384,(R Z7501 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z996,Z4654,Z996,Z996⟩,⟨Z1749,Z5432,Z1749,Z1749⟩,⟨(R u113 Z2614 113),Z6558,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3594,Z7733,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,Z7742,(R u1 Z5 1)⟩,⟨Z1001,Z4674,Z1001,Z1001⟩,⟨Z1759,Z5443,Z1759,Z1759⟩,⟨(R u56 Z2646 56),Z6586,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1161,Z4823,Z1161,Z1161⟩,⟨Z1975,Z5603,Z1975,Z1975⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6840 u68 68),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u80 Z387 80),Z4208,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1316,Z5109,Z1316,Z1316⟩,⟨Z2229,Z5809,Z2229,Z2229⟩,⟨Z3061,(R Z7120 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u80 Z823 80),Z4414,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5258,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2492 49),(R Z6202 u74 74),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3395,(R Z7512 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,Z7805,(R u65 Z29 65)⟩,⟨(R Z1037 u92 92),Z4753,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u113 Z2714 113),Z6694,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z281,Z4007,Z281,Z281⟩,⟨Z1195,Z4850,Z1195,Z1195⟩,⟨(R u56 Z2042 56),Z5654,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2964,(R Z6872 u68 68),Z2964,Z2964⟩⟩,⟨⟨Z478,Z4248,Z478,Z478⟩,⟨Z1360,Z5141,Z1360,Z1360⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z5966 u68 68) u75 75),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3204,(R (R Z7242 u74 74) u92 92),Z3204,Z3204⟩⟩,⟨⟨Z906,Z4479,Z906,Z906⟩,⟨(R u93 Z1531 93),Z5305,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z6362,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,Z7572,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z4774,Z1108,Z1108⟩,⟨(R u108 Z1855 108),Z5526,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2779,(R (R Z6769 u68 68) u75 75),Z2779,Z2779⟩⟩,⟨⟨Z302,Z4042,Z302,Z302⟩,⟨Z1215,Z4886,Z1215,Z1215⟩,⟨(R Z2082 u120 120),Z5705,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2990,(R Z6986 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4306,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5180,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6046,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨(R u64 Z3280 64),(R Z7338 u75 75),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z936,Z4536,Z936,Z936⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5343,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2549 113),Z6430,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,(R Z7635 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,Z4801,Z1136,Z1136⟩,⟨Z1946,Z5566,Z1946,Z1946⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6812 u68 68),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z353,Z4156,Z353,Z353⟩,⟨Z1248,Z5070,Z1248,Z1248⟩,⟨Z2161,Z5741,Z2161,Z2161⟩,⟨(R u127 Z3026 127),(R Z7064 u75 75),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z4362,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R Z1439 u12 12),Z5219,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2360 109),Z6118,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,(R Z7372 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z984,Z4599,Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5403,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6498 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3570,(R Z7694 u92 92),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,Z7754,(R u1 Z15 1)⟩,⟨Z1005,Z4687,Z1005,Z1005⟩,⟨Z1763,Z5459,Z1763,Z1763⟩,⟨Z2669,Z6610,Z2669,Z2669⟩⟩,⟨⟨Z255,Z3982,Z255,Z255⟩,⟨Z1169,Z4828,Z1169,Z1169⟩,⟨(R u103 Z2010 103),Z5610,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2916,(R Z6846 u68 68),Z2916,Z2916⟩⟩,⟨⟨(R u80 Z394 80),Z4216,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1327,Z5116,Z1327,Z1327⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5850,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3076 u44 44),Z7147,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4432,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),Z5265,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2498 49),(R Z6238 u75 75),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3417,Z7523,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7815,Z35⟩,⟨(R (R Z1041 u68 68) u92 92),Z4757,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1825,Z5501,Z1825,Z1825⟩,⟨Z2734,(R Z6734 u68 68),Z2734,Z2734⟩⟩,⟨⟨Z289,Z4013,Z289,Z289⟩,⟨Z1201,Z4857,Z1201,Z1201⟩,⟨(R u56 Z2046 56),Z5666,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2973,Z6888,Z2973,Z2973⟩⟩,⟨⟨(R Z485 u12 12),Z4261,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1368,Z5146,Z1368,Z1368⟩,⟨(R u45 Z2299 45),(R (R Z5986 u68 68) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7267 u74 74),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z921,Z4503,Z921,Z921⟩,⟨(R u93 Z1535 93),Z5316,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2519 113),Z6371,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,Z7576,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1117,Z4781,Z1117,Z1117⟩,⟨(R Z1867 u68 68),Z5532,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2783 u120 120),(R Z6793 u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z321,Z4124,Z321,Z321⟩,⟨(R u56 Z1219 56),Z4892,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 Z2110 109),Z5712,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2995,Z7010,Z2995,Z2995⟩⟩,⟨⟨Z688,Z4327,Z688,Z688⟩,⟨Z1415,Z5190,Z1415,Z1415⟩,⟨(R u45 Z2332 45),(R Z6058 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (R Z7345 u75 75) u92 92),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z957,Z4546,Z957,Z957⟩,⟨(R u93 Z1593 93),Z5353,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R Z6450 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3527,(R Z7640 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z160,Z3852,Z160,Z160⟩,⟨Z1140,Z4806,Z1140,Z1140⟩,⟨Z1950,Z5572,Z1950,Z1950⟩,⟨(R u56 Z2846 56),(R Z6821 u68 68),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z359,Z4169,Z359,Z359⟩,⟨(R Z1252 u120 120),Z5083,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2176 108),Z5756,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3031 127),(R Z7084 u92 92),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4379,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1477 29),Z5225,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),Z6134,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3353,(R Z7390 u75 75),Z3353,Z3353⟩⟩,⟨⟨Z989,Z4611,Z989,Z989⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5419,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6514 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3577,(R Z7706 u92 92),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7771,(R u65 Z21 65)⟩,⟨Z1009,Z4700,Z1009,Z1009⟩,⟨Z1789,Z5470,Z1789,Z1789⟩,⟨(R Z2676 u120 120),Z6654,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z261,Z3990,Z261,Z261⟩,⟨Z1173,Z4835,Z1173,Z1173⟩,⟨(R u103 Z2019 103),Z5620,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2933 113),(R Z6853 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z406,Z4232,Z406,Z406⟩,⟨Z1342,Z5124,Z1342,Z1342⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5866,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3092 108),(R (R Z7180 u74 74) u75 75),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4451,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),Z5280,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R Z6258 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3428,Z7541,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),Z4762,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,Z5515,Z1834,Z1834⟩,⟨(R u56 Z2749 56),(R Z6742 u68 68),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z293,Z4026,Z293,Z293⟩,⟨Z1206,Z4863,Z1206,Z1206⟩,⟨(R u56 Z2050 56),Z5674,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2979,Z6946,Z2979,Z2979⟩⟩,⟨⟨Z531,Z4274,Z531,Z531⟩,⟨Z1380,Z5158,Z1380,Z1380⟩,⟨(R u45 Z2306 45),(R Z6006 u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7312 u75 75),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z926,Z4518,Z926,Z926⟩,⟨(R u29 Z1555 29),Z5327,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z6394,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,(R Z7585 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1122,Z4788,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5539,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,(R Z6798 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z333 103),Z4134,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1228,Z5058,Z1228,Z1228⟩,⟨(R u109 Z2122 109),Z5720,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R Z7054 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R Z695 u16 16),Z4347,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1422,Z5203,Z1422,Z1422⟩,⟨(R u45 Z2336 45),Z6078,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3321,(R Z7356 u75 75),Z3321,Z3321⟩⟩,⟨⟨Z968,Z4556,Z968,Z968⟩,⟨(R u64 Z1624 64),Z5363,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2557 113),Z6462,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3536,Z7661,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3860,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1145,Z4813,Z1145,Z1145⟩,⟨Z1963,Z5579,Z1963,Z1963⟩,⟨(R u56 Z2850 56),(R (R Z6829 u68 68) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z369,Z4179,Z369,Z369⟩,⟨(R u93 Z1281 93),Z5089,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2208,Z5780,Z2208,Z2208⟩,⟨(R u127 Z3042 127),(R Z7096 u92 92),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4399,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1486 93),Z5235,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z6154,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3373,Z7495,Z3373,Z3373⟩⟩,⟨⟨Z993,Z4616,Z993,Z993⟩,⟨Z1734,Z5426,Z1734,Z1734⟩,⟨(R u113 Z2605 113),Z6546,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3586,(R Z7719 u92 92),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,Z7784,(R u65 Z25 65)⟩,⟨Z1019,Z4722,Z1019,Z1019⟩,⟨Z1800,Z5478,Z1800,Z1800⟩,⟨(R Z2680 u120 120),Z6674,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z267,Z4001,Z267,Z267⟩,⟨Z1184,Z4844,Z1184,Z1184⟩,⟨(R (R u103 Z2027 103) u111 111),Z5644,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2953,(R Z6860 u68 68),Z2953,Z2953⟩⟩,⟨⟨Z465,Z4243,Z465,Z465⟩,⟨(R (R Z1356 u74 74) u92 92),Z5135,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5939,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3158,(R (R Z7216 u74 74) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z900,Z4470,Z900,Z900⟩,⟨(R u93 Z1527 93),Z5296,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),(R Z6278 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,Z7552,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),Z4769,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z5521,Z1847,Z1847⟩,⟨Z2769,(R (R Z6758 u68 68) u74 74),Z2769,Z2769⟩⟩,⟨⟨Z297,Z4032,Z297,Z297⟩,⟨(R u56 Z1210 56),Z4871,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u103 Z2063 103),Z5691,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2986,Z6959,Z2986,Z2986⟩⟩,⟨⟨Z618,Z4294,Z618,Z618⟩,⟨Z1386,Z5163,Z1386,Z1386⟩,⟨(R u109 Z2317 109),(R Z6022 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u56 Z3275 56) 64),(R (R Z7332 u75 75) u92 92),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨Z931,Z4531,Z931,Z931⟩,⟨(R u29 Z1567 29),Z5334,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),Z6410,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,Z7609,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1132,Z4796,Z1132,Z1132⟩,⟨Z1937,Z5548,Z1937,Z1937⟩,⟨(R u127 Z2828 127),(R Z6806 u68 68),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z343,Z4146,Z343,Z343⟩,⟨Z1238,Z5064,Z1238,Z1238⟩,⟨Z2156,Z5735,Z2156,Z2156⟩,⟨(R Z3022 u63 63),(R Z7058 u75 75),(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨Z741,Z4352,Z741,Z741⟩,⟨Z1431,Z5212,Z1431,Z1431⟩,⟨(R u109 Z2356 109),(R Z6102 u74 74),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R Z7365 u75 75),Z3327,Z3327⟩⟩,⟨⟨Z979,Z4579,Z979,Z979⟩,⟨(R (R Z1654 u92 92) u128 128),Z5385,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2577 49),Z6478,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3547,Z7680,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1154,Z4817,Z1154,Z1154⟩,⟨Z1971,Z5595,Z1971,Z1971⟩,⟨(R u56 Z2856 56),(R (R Z6834 u68 68) u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4194,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1307,Z5099,Z1307,Z1307⟩,⟨(R Z2212 u44 44),Z5799,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3052,(R Z7107 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z819 80),Z4403,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1491 93),Z5244,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6187 u74 74),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3385,Z7504,Z3385,Z3385⟩⟩,⟨⟨Z997,Z4655,Z997,Z997⟩,⟨Z1750,Z5434,Z1750,Z1750⟩,⟨(R u113 Z2615 113),Z6562,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3595,Z7735,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,Z7743,(R u1 Z8 1)⟩,⟨Z1002,Z4675,Z1002,Z1002⟩,⟨Z1760,Z5449,Z1760,Z1760⟩,⟨(R u56 Z2647 56),Z6590,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z249,Z3954,Z249,Z249⟩,⟨Z1164,Z4824,Z1164,Z1164⟩,⟨Z1976,Z5605,Z1976,Z1976⟩,⟨(R u56 Z2863 56),(R Z6842 u68 68),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u80 Z388 80),Z4210,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1321,Z5110,Z1321,Z1321⟩,⟨(R (R Z2241 u75 75) u111 111),Z5814,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨(R u64 Z3065 64),(R Z7122 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u80 Z827 80),Z4422,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1500,Z5259,Z1500,Z1500⟩,⟨(R u49 Z2494 49),(R Z6210 u74 74),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3397,(R Z7514 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,Z7806,(R u65 Z30 65)⟩,⟨(R Z1038 u68 68),Z4754,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1821,Z5496,Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R Z6719 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,Z4009,Z285,Z285⟩,⟨Z1196,Z4853,Z1196,Z1196⟩,⟨Z2043,Z5658,Z2043,Z2043⟩,⟨Z2965,(R Z6874 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z479,Z4254,Z479,Z479⟩,⟨Z1362,Z5142,Z1362,Z1362⟩,⟨(R u108 Z2289 108),(R Z5974 u68 68),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7257 u74 74),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z907,Z4494,Z907,Z907⟩,⟨(R u93 Z1532 93),Z5310,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),Z6366,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,Z7573,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,Z4775,Z1111,Z1111⟩,⟨Z1856,Z5527,Z1856,Z1856⟩,⟨Z2780,(R (R Z6770 u68 68) u75 75),Z2780,Z2780⟩⟩,⟨⟨Z305,Z4043,Z305,Z305⟩,⟨(R u56 Z1216 56),Z4887,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2083,Z5708,Z2083,Z2083⟩,⟨Z2991,(R Z6987 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4314,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5181,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨Z2329,Z6050,Z2329,Z2329⟩,⟨(R u64 (R u56 Z3281 56) 64),(R Z7341 u75 75),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨Z941,Z4542,Z941,Z941⟩,⟨(R u93 Z1590 93),Z5345,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z6434,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,(R Z7637 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3840,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1137,Z4802,Z1137,Z1137⟩,⟨Z1947,Z5567,Z1947,Z1947⟩,⟨(R u56 Z2843 56),(R Z6813 u68 68),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z354,Z4164,Z354,Z354⟩,⟨(R Z1249 u120 120),Z5071,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2164 108),Z5744,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3028,(R Z7065 u75 75),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4364,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1469 29),Z5220,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2361 109),Z6122,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,(R Z7373 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z985,Z4602,Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5409,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6502 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3572,(R Z7697 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7757,(R u1 Z18 1)⟩,⟨Z1006,Z4688,Z1006,Z1006⟩,⟨Z1765,Z5461,Z1765,Z1765⟩,⟨Z2670,Z6614,Z2670,Z2670⟩⟩,⟨⟨Z256,Z3984,Z256,Z256⟩,⟨Z1170,Z4829,Z1170,Z1170⟩,⟨(R u103 Z2013 103),Z5611,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2921 113),(R Z6848 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z395,Z4219,Z395,Z395⟩,⟨Z1329,Z5118,Z1329,Z1329⟩,⟨(R u108 Z2274 108),Z5854,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3080,Z7149,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4447,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1504 29),Z5266,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2499 49),(R Z6242 u75 75),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3418,Z7531,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7835,(R u1 Z36 1)⟩,⟨Z1042,Z4758,Z1042,Z1042⟩,⟨Z1828,Z5506,Z1828,Z1828⟩,⟨Z2743,(R Z6735 u68 68),Z2743,Z2743⟩⟩,⟨⟨Z290,Z4015,Z290,Z290⟩,⟨Z1203,Z4859,Z1203,Z1203⟩,⟨(R u56 Z2047 56),Z5667,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2975,Z6895,Z2975,Z2975⟩⟩,⟨⟨Z524,Z4262,Z524,Z524⟩,⟨Z1369,Z5148,Z1369,Z1369⟩,⟨(R u45 Z2300 45),(R Z5990 u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3209 u125 125),(R Z7269 u74 74),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z922,Z4507,Z922,Z922⟩,⟨(R u93 Z1536 93),Z5317,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2521 113),Z6378,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3467,(R Z7580 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1118,Z4782,Z1118,Z1118⟩,⟨(R Z1894 u39 39),Z5533,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2784 u120 120),(R Z6794 u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z322 u39 39),Z4126,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u56 Z1220 56),Z4895,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 Z2115 109),Z5714,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2996,Z7011,Z2996,Z2996⟩⟩,⟨⟨Z689,Z4332,Z689,Z689⟩,⟨Z1417,Z5193,Z1417,Z1417⟩,⟨(R u45 Z2333 45),Z6062,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,(R (R Z7350 u75 75) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z959,Z4547,Z959,Z959⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5356,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2554 113),(R Z6451 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3528,(R Z7641 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3854,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1142,Z4807,Z1142,Z1142⟩,⟨Z1956,Z5574,Z1956,Z1956⟩,⟨(R u56 Z2847 56),(R Z6823 u68 68),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z360,Z4170,Z360,Z360⟩,⟨(R Z1253 u120 120),Z5085,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2187 u74 74),Z5758,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u127 Z3032 127),Z7087,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u80 Z811 80),Z4381,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1483 29),Z5229,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),Z6138,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3355,Z7489,Z3355,Z3355⟩⟩,⟨⟨Z990,Z4612,Z990,Z990⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5420,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6518 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3581,(R Z7707 u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7773,(R u65 Z22 65)⟩,⟨Z1011,Z4702,Z1011,Z1011⟩,⟨(R Z1791 u39 39),Z5474,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2677 u120 120),Z6658,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z262,Z3991,Z262,Z262⟩,⟨Z1179,Z4836,Z1179,Z1179⟩,⟨(R u103 Z2022 103),Z5622,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2934 113),(R Z6854 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4234,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,Z5127,Z1351,Z1351⟩,⟨(R u108 Z2279 108),(R Z5875 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7203 u74 74),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4452,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z5282,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),(R Z6262 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3430,Z7542,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z4763,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z5516,Z1837,Z1837⟩,⟨(R u56 Z2750 56),(R Z6743 u68 68),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z294,Z4027,Z294,Z294⟩,⟨Z1207,Z4865,Z1207,Z1207⟩,⟨(R u103 Z2057 103),Z5675,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2983,Z6947,Z2983,Z2983⟩⟩,⟨⟨Z532,Z4276,Z532,Z532⟩,⟨Z1381,Z5159,Z1381,Z1381⟩,⟨(R u45 Z2312 45),(R Z6010 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7320 u75 75),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z927,Z4519,Z927,Z927⟩,⟨(R u29 Z1556 29),Z5328,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z6402,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3493,(R Z7586 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1124,Z4789,Z1124,Z1124⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨(R u56 Z2791 56),(R Z6800 u68 68),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u103 Z336 103),Z4138,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1229,Z5059,Z1229,Z1229⟩,⟨Z2133,Z5722,Z2133,Z2133⟩,⟨Z3009,(R Z7055 u75 75),Z3009,Z3009⟩⟩,⟨⟨Z696,Z4349,Z696,Z696⟩,⟨Z1424,Z5208,Z1424,Z1424⟩,⟨(R u45 Z2337 45),Z6082,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3324,(R Z7360 u75 75),Z3324,Z3324⟩⟩,⟨⟨Z969,Z4564,Z969,Z969⟩,⟨(R Z1627 u16 16),Z5368,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2558 113),Z6470,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3538,Z7662,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3861,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1146,Z4814,Z1146,Z1146⟩,⟨Z1966,Z5584,Z1966,Z1966⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (R Z6830 u68 68) u92 92),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z372,Z4180,Z372,Z372⟩,⟨(R u93 Z1286 93),Z5093,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z5781,Z2209,Z2209⟩,⟨(R u127 Z3043 127),Z7099,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4400,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1487 93),Z5236,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z6158,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,Z7496,Z3375,Z3375⟩⟩,⟨⟨Z994,Z4651,Z994,Z994⟩,⟨Z1735,Z5428,Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z6550,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3589,(R Z7721 u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,Z7785,(R u65 Z26 65)⟩,⟨Z1022,Z4723,Z1022,Z1022⟩,⟨(R u103 Z1809 103),Z5488,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),Z6678,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z268,Z4002,Z268,Z268⟩,⟨Z1187,Z4846,Z1187,Z1187⟩,⟨(R (R u103 Z2029 103) u111 111),Z5645,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2958,(R Z6861 u68 68),Z2958,Z2958⟩⟩,⟨⟨Z466,Z4244,Z466,Z466⟩,⟨(R (R Z1357 u74 74) u92 92),Z5136,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5954 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u64 Z3169 64),(R (R Z7227 u74 74) u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z901,Z4471,Z901,Z901⟩,⟨(R u93 Z1528 93),Z5300,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z6350,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,Z7559,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,Z4770,Z1091,Z1091⟩,⟨(R u108 Z1849 108),Z5522,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2770,(R (R Z6759 u68 68) u74 74),Z2770,Z2770⟩⟩,⟨⟨Z298,Z4038,Z298,Z298⟩,⟨(R u56 Z1211 56),Z4873,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u103 Z2065 103),Z5693,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2987,(R Z6971 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4296,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5173,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2322 109),Z6030,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3277 64),(R Z7333 u75 75),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z932,Z4532,Z932,Z932⟩,⟨(R u93 Z1580 93),Z5335,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),Z6414,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,Z7618,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,Z4797,Z1133,Z1133⟩,⟨Z1940,Z5553,Z1940,Z1940⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z6807 u68 68) u92 92),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u103 Z344 103),Z4147,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1239,Z5066,Z1239,Z1239⟩,⟨(R Z2157 u44 44),Z5736,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3023,(R Z7059 u75 75),Z3023,Z3023⟩⟩,⟨⟨(R Z745 u16 16),Z4358,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1434 u12 12),Z5215,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2357 109),(R Z6106 u75 75),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,(R Z7366 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z980,Z4580,Z980,Z980⟩,⟨Z1659,Z5387,Z1659,Z1659⟩,⟨(R u49 Z2578 49),Z6482,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3550,(R Z7689 u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z4819,Z1155,Z1155⟩,⟨Z1972,Z5596,Z1972,Z1972⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R Z6836 u68 68) u92 92),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u80 Z381 80),Z4196,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1309,Z5103,Z1309,Z1309⟩,⟨(R u108 Z2217 108),Z5802,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3056,Z7110,Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4404,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1493 93),Z5245,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2476 80),(R (R Z6190 u74 74) u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3392,Z7506,Z3392,Z3392⟩⟩,⟨⟨Z998,Z4656,Z998,Z998⟩,⟨Z1751,Z5438,Z1751,Z1751⟩,⟨(R u113 Z2616 113),Z6570,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,Z7736,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33994 ok33994)
