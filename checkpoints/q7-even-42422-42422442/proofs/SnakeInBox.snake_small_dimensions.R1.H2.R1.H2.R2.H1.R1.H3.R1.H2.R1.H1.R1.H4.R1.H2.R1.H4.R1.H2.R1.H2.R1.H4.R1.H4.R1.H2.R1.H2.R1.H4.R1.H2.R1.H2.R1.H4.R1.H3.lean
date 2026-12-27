import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s40559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 127550328602644) (lf 57349)) (node (lf 130304007577765) (lf 1008913531129298998) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078755344) (lf 9150485867354883948574) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1957999) (lf 8855446071655795523656) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3342711) (lf 8560172045895129923620) (lf 13624254603)) (node (lf 31339638464533) (lf 1135023665269669972) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040023) (lf 8855446054063609479208) (lf 2040023) (lf 2040023)) (node (lf 16309182643) (lf 96768030367780) (lf 16309182643) (lf 16309182643))) (node (node (lf 936845489248256140) (lf 878301993499017246) (lf 140753059053672) (lf 936845489248256140)) (node (lf 17248559281) (lf 6641611572038928285712) (lf 17248559281) (lf 17248559281)) (node (lf 1892581) (lf 7084360467899201519662) (lf 1892581) (lf 1892581)) (node (lf 17249018103) (lf 90163711868936) (lf 17249018103) (lf 17249018103))) (node (node (lf 8412526040113556504708) (lf 810743593928343587) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249747652) (lf 7084306415907579953182) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642341) (lf 8265042163909842763828) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227913) (lf 96766418944012) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3178833) (lf 114361021104150) (lf 1335431)) (node (lf 1360147563759845390) (lf 954870336271843392) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 132505178579089) (lf 9298122870339612098590) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194287) (lf 9298122900026426048596) (lf 16175194287) (lf 16175194287))) (node (node (lf 112709673787525) (lf 94568939282476) (lf 1153055656032239652) (lf 112709673787525)) (node (lf 65424767508519) (lf 1135030264486920288) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 7379508371979579588652) (lf 1810635) (lf 1810635)) (node (lf 139104664576181) (lf 129754184507500) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777044238822162438) (lf 1008913529518686238) (lf 1099005860212703288) (lf 10256777044238822162438)) (node (lf 117111747322053) (lf 8264952072126085890064) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 9150404811357684154414) (lf 1876069) (lf 1876069)) (node (lf 139104664527069) (lf 127555160834056) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8486322024707362447522) (lf 954870335063883822) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827939109294114947140) (lf 7895981169550786134046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 8855301946572114755638) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326229) (lf 1153035863212032012) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 1098987168514752534) (lf 2483200005)) (node (lf 97318524526737) (lf 1135014321366990912) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327135043605) (lf 7084333443002902364200) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921232) (lf 85221680726024) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 96216999387275) (lf 864780748316999696) (lf 8707800042780114944038) (lf 96216999387275)) (node (lf 66524816023605) (lf 7526983229984559317008) (lf 66524816023605) (lf 66524816023605)) (node (lf 1024093) (lf 7527136367765052981292) (lf 1024093) (lf 1024093)) (node (lf 2023543) (lf 936857584546742342) (lf 2023543) (lf 2023543))) (node (node (lf 15100797073) (lf 900812295390167080) (lf 1153049061109858372) (lf 15100797073)) (node (lf 12027736542807803314182) (lf 9150449830861283524624) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 8855355985369596788782) (lf 15906676933) (lf 15906676933)) (node (lf 17249050817) (lf 936857579513495560) (lf 17249050817) (lf 17249050817))) (node (node (lf 10920940896786378440712) (lf 864790095440904244) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8117504253868195217548) (lf 6715425577628246376478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930667) (lf 7896107289032050409536) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260709) (lf 1107963581577740302) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 96768029556772) (lf 4765048839)) (node (lf 132503030800529) (lf 1008918479804039244) (lf 132503030800529) (lf 132503030800529)) (node (lf 65426780905495) (lf 9150404808059149271080) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419314353) (lf 1044920335097200652) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 44531361898509) (lf 1134986279256350736) (lf 936856486444400708) (lf 44531361898509)) (node (lf 16980123837) (lf 8264898028930557345808) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818512) (lf 9298077842039919706156) (lf 193520556818512) (lf 193520556818512)) (node (lf 16577650871) (lf 76969572139016) (lf 16577650871) (lf 16577650871))) (node (node (lf 88255274378863047984037892) (lf 878301994438541356) (lf 9003083079038570184784) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 9150539902853831098384) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 9298239972726016966702) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 1044912086343385100) (lf 3187075) (lf 3187075))) (node (node (lf 15772016811) (lf 1080971125033140276) (lf 15772016811) (lf 15772016811)) (node (lf 130855844003982) (lf 8855256897381701435422) (lf 130855844003982) (lf 130855844003982)) (node (lf 139104396091621) (lf 8265105220901695832128) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178809) (lf 140747018272782) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 96768029392918) (lf 155655)) (node (lf 103915460010125) (lf 1116992774085738550) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206733) (lf 8265060166213724373022) (lf 15101206733) (lf 15101206733)) (node (lf 13503521126143666995246) (lf 9298239987019668127816) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1155085) (lf 3506553) (lf 7674737337554715590692) (lf 1155085)) (node (lf 1387172460663054372) (lf 1080981571400237142) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1745097) (lf 6715398563727063498796) (lf 1745097) (lf 1745097)) (node (lf 66528306159701) (lf 1098968479434702884) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5704425491) (lf 878307491057238046) (lf 140753461706862) (lf 5704425491)) (node (lf 614467) (lf 7822203192758487072784) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 7896017207143898185774) (lf 1876131) (lf 1876131)) (node (lf 16712114409) (lf 1062939679260966920) (lf 16712114409) (lf 16712114409))) (node (node (lf 88858040197222780681601030) (lf 819750794189783086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679563) (lf 7895963155152276619294) (lf 1679563) (lf 1679563)) (node (lf 66527500509225) (lf 8265096207105371308084) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195149) (lf 1098975075497836556) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3391829) (lf 108856349229078) (lf 1597579)) (node (lf 131403519221927) (lf 1008911876090232867) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 9150666011339979096094) (lf 5839167571) (lf 5839167571)) (node (lf 1958119) (lf 9150666041026793046100) (lf 1958119) (lf 1958119))) (node (node (lf 918813498284261508) (lf 756694357259911184) (lf 1044931881714122790) (lf 918813498284261508)) (node (lf 12282380454) (lf 1135039058432458864) (lf 12282380454) (lf 12282380454)) (node (lf 1663131) (lf 8264952087519248678956) (lf 1663131) (lf 1663131)) (node (lf 139104933028021) (lf 17181311131) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269899) (lf 1116979577060089886) (lf 140753326932024) (lf 1269899)) (node (lf 125908377247941) (lf 7084369458605781860368) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 7822284274044454305838) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609204125884) (lf 107756703383560) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1384489) (lf 1008901980485607470) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 9297933719155262193694) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063176) (lf 9150485880549023481910) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293463) (lf 1153055654421626892) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 1062963868517138454) (lf 13221601413)) (node (lf 132503030849705) (lf 954873085252239432) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726246480931749908) (lf 7895990182247599030312) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363561) (lf 10402332680) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671497359) (lf 918841536031588368) (lf 9076861025044543668262) (lf 10671497359)) (node (lf 11511308765289750364200) (lf 8855148803294062952464) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14832804045) (lf 8855301941074556616748) (lf 14832804045) (lf 14832804045)) (node (lf 16712130803) (lf 1044949473161969744) (lf 16712130803) (lf 16712130803))) (node (node (lf 15101075601) (lf 954870334661230632) (lf 1153052359644790852) (lf 15101075601)) (node (lf 15503794375) (lf 8265042144118633463824) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 8265096203806836424750) (lf 15369543845) (lf 15369543845)) (node (lf 17248952545) (lf 1044949469739221000) (lf 17248952545) (lf 17248952545))) (node (node (lf 128104984289447) (lf 900827139937992756) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898083468) (lf 7822230222052832739358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 9298059838636526469184) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211559) (lf 7674584203072756809742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 108862792384647) (lf 3211631) (lf 1044931881579905060) (lf 108862792384647)) (node (lf 8855234388183685070992) (lf 1117004870861127756) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134471) (lf 7896071247040891846696) (lf 14430134471) (lf 14430134471)) (node (lf 9445818464107210014896) (lf 747682759824424974) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1225023080250851340) (lf 878294296917508126) (lf 936857585956028486) (lf 1225023080250851340)) (node (lf 1135012671898681516) (lf 6420241635954756255760) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1843421) (lf 9298113870836938735660) (lf 1843421) (lf 1843421)) (node (lf 66528440393785) (lf 1044912086343319560) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 95119098552453) (lf 900827139401121836) (lf 9076861061328427384936) (lf 95119098552453)) (node (lf 12101532530700077023300) (lf 9150548910053085855760) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257831) (lf 7822239241346715402292) (lf 15638257831) (lf 15638257831)) (node (lf 3260675) (lf 96766418665484) (lf 3260675) (lf 3260675))) (node (node (lf 164929764360204) (lf 864791194952532022) (lf 164929764360204) (lf 164929764360204)) (node (lf 53331750395977) (lf 7527136360068471586846) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 8855446067257749012544) (lf 139104396091565) (lf 139104396091565)) (node (lf 3350935) (lf 9076861011850404134926) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 1044925280483049494) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 900825489529700416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948553) (lf 7896161313535881281566) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 9298113888429124780108) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957189) (lf 3375485) (lf 9002947946860493013028) (lf 1140957189)) (node (lf 103366241173668) (lf 1080987066810892384) (lf 103366241173668) (lf 103366241173668)) (node (lf 2040009) (lf 7822203208151649861676) (lf 2040009) (lf 2040009)) (node (lf 68727597867093) (lf 1044926383417786406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47830836371475) (lf 918821190502998046) (lf 140750642249784) (lf 47830836371475)) (node (lf 1663171) (lf 9150368766067990708240) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 9297969756748374245422) (lf 1892515) (lf 1892515)) (node (lf 208915598835820) (lf 91263223513096) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 96218610196615) (lf 878307492130979886) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663115) (lf 9297915704756752678942) (lf 1663115) (lf 1663115)) (node (lf 132506789404841) (lf 9150593965840568942644) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408145) (lf 1044912086343680012) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3359063) (lf 1044942872669356054) (lf 1089541)) (node (lf 131403384938639) (lf 1080969474624847936) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 6641602578033813061672) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 9298167937122211463254) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828891648401540) (lf 783715955024183312) (lf 936839987327336486) (lf 918828891648401540)) (node (lf 135252212596902) (lf 1135043458626453624) (lf 135252212596902) (lf 135252212596902)) (node (lf 6510321741) (lf 7084369473998944649260) (lf 6510321741) (lf 6510321741)) (node (lf 139104664330421) (lf 134150821412920) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 156136825323532) (lf 1134993975838007326) (lf 9002902928456405270596) (lf 156136825323532)) (node (lf 8412670172896167502018) (lf 9150404794865009737744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 9150449847353957941294) (lf 7852564549) (lf 7852564549)) (node (lf 17181884654) (lf 17180327944) (lf 17181884654) (lf 17181884654))) (node (node (lf 31338833174537) (lf 1116988373153112110) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 7379481342685233922078) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 9150539923744552026166) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440925) (lf 78069083848718) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 140751447654422) (lf 1006706695)) (node (lf 106114751766697) (lf 1080973874818842696) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804037) (lf 9297942731852075089960) (lf 14832804037) (lf 14832804037)) (node (lf 132507191877809) (lf 127553751547912) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11745222795) (lf 963849490866397200) (lf 114361021104184) (lf 11745222795)) (node (lf 1548459) (lf 6420223621556246741008) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 8265042159511796252716) (lf 6510338135) (lf 6510338135)) (node (lf 16712130743) (lf 1071984265065775208) (lf 16712130743) (lf 16712130743))) (node (node (lf 319523) (lf 1080971124227833896) (lf 9002947965552190685254) (lf 319523)) (node (lf 8486466154191170060422) (lf 7822338300747308433424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 8265105211006091182126) (lf 7986815079) (lf 7986815079)) (node (lf 141304224751809) (lf 1062977062656868360) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1044931881915957412) (lf 954870335466537012) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027382927) (lf 9150395795362336374814) (lf 14027382927) (lf 14027382927)) (node (lf 110016824881924623630630988) (lf 8855355995265201438784) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326247) (lf 1153012773601722382) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061023700435124228) (lf 3342703) (lf 1107982276363206692) (lf 9740061023700435124228)) (node (lf 12282405043) (lf 963886881576763476) (lf 12282405043) (lf 12282405043)) (node (lf 135254360342726) (lf 7527172394363048755240) (lf 135254360342726) (lf 135254360342726)) (node (lf 1990771) (lf 1062934733740933134) (lf 1990771) (lf 1990771))) (node (node (lf 97316511015053) (lf 783713201077731358) (lf 1062963873080770640) (lf 97316511015053)) (node (lf 450607) (lf 7379472327789397770256) (lf 450607) (lf 450607)) (node (lf 2105569) (lf 9298122878036193493036) (lf 2105569) (lf 2105569)) (node (lf 13872496543863466164280) (lf 96766552817672) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125905424130181) (lf 1008900885470511148) (lf 9076897092324469669996) (lf 125905424130181)) (node (lf 128106595147973) (lf 9298167898639304491024) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 7527136372163099492404) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 7231862344203410636812) (lf 3350935) (lf 3350935))) (node (node (lf 97318390292645) (lf 918834390481076278) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395921) (lf 8855301933377975222302) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307497500845) (lf 9298239982621621616704) (lf 130307497500845) (lf 130307497500845)) (node (lf 3506497) (lf 90163711868948) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 936839987327189014) (lf 1335429)) (node (lf 8707709976289488437388) (lf 918839882200670272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579145) (lf 9298113863140357341214) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 9150593979034708475980) (lf 16175194343) (lf 16175194343))) (node (node (lf 5167751181) (lf 3473789) (lf 1153049058962374692) (lf 5167751181)) (node (lf 1098981675319574692) (lf 1117015860944044099) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778315) (lf 9150368781461153497132) (lf 778315) (lf 778315)) (node (lf 68727329169461) (lf 107763951951940) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832446984199) (lf 963857187447791646) (lf 1098992666072973368) (lf 47832446984199)) (node (lf 97926090784102505085681668) (lf 7379508356586416799760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 7822239238048180518958) (lf 1990851) (lf 1990851)) (node (lf 141304224719085) (lf 11811618824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127004935774343) (lf 918829992434565166) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928820162629) (lf 7084324430306089467934) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 7527136373262611120182) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522833) (lf 8707745985290935238668) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 936857579513495574) (lf 4630585349)) (node (lf 1071953480082833550) (lf 1116998268757762112) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16309182611) (lf 7822194198753371848744) (lf 16309182611) (lf 16309182611)) (node (lf 13577312605488510992464) (lf 9150666047623862812768) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 25840603766799) (lf 878300893047848976) (lf 1098969576328593446) (lf 25840603766799)) (node (lf 35737953558569) (lf 6641539514444890226704) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369941) (lf 8264961094718503436332) (lf 8389369941) (lf 8389369941)) (node (lf 9298276040563618382004) (lf 1044942876092203076) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1302673) (lf 878297596123529256) (lf 9002947964452679057476) (lf 1302673)) (node (lf 8412670172895966150788) (lf 7822284257551779889168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 9298059828740921819182) (lf 16443580645) (lf 16443580645)) (node (lf 2015470) (lf 1062957271447273480) (lf 2015470) (lf 2015470))) (node (node (lf 57728185999397) (lf 1135014320159031342) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793800333) (lf 8264925058224903012382) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 9298167919530025418806) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 1044913185855029262) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3260777) (lf 7674593222366639472676) (lf 2617368583)) (node (lf 132504104607917) (lf 963882476215304259) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364932) (lf 7379517376979811090472) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419347153) (lf 738675560435449868) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11745353871) (lf 1008913528579162128) (lf 134152230699064) (lf 11745353871)) (node (lf 1400987) (lf 7379454313390888255504) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 7896125292435443646508) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16577880247) (lf 140753327317100) (lf 16577880247) (lf 16577880247))) (node (node (lf 1466531) (lf 878297596391964716) (lf 1153049061915164752) (lf 1466531)) (node (lf 40136939708425) (lf 9150503874056812068880) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 8855446057362144362542) (lf 7449927751) (lf 7449927751)) (node (lf 141303956250817) (lf 140753461166088) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11745468587) (lf 1008905283517022260) (lf 11745468587) (lf 11745468587)) (node (lf 16040681615) (lf 7527091324072197799966) (lf 16040681615) (lf 16040681615)) (node (lf 132507057873069) (lf 8265096213702441074752) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506477) (lf 1098975075632054286) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205152083120300038) (lf 3506545) (lf 1062939679261130788) (lf 9740205152083120300038)) (node (lf 16308953267) (lf 1080980466318344259) (lf 16308953267) (lf 16308953267)) (node (lf 16711950551) (lf 8265060171711282511912) (lf 16711950551) (lf 16711950551)) (node (lf 16443662547) (lf 134150821412884) (lf 16443662547) (lf 16443662547))) (node (node (lf 11879456909) (lf 810734798842003486) (lf 140751448440912) (lf 11879456909)) (node (lf 21475369016) (lf 8264916043329066860560) (lf 21475369016) (lf 21475369016)) (node (lf 876647) (lf 9150666019036560490540) (lf 876647) (lf 876647)) (node (lf 141303956300021) (lf 107756703088648) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 6641602578041397330052) (lf 1116987276527599660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 6346436652957855711262) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 8855301945472603127860) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 8707601870102859120652) (lf 3514795) (lf 3514795))) (node (node (lf 130303739125925) (lf 954870335600754742) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843385361) (lf 7822320294045380313118) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 8265096218100487585864) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3195205) (lf 114361021104148) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 1098992666072973332) (lf 90117)) (node (lf 103915728511117) (lf 1080963977066709046) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716473473078722576) (lf 9298059819944828796958) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856929839) (lf 9150593976835685220424) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11476787339) (lf 3408249) (lf 8707745998485074772004) (lf 11476787339)) (node (lf 64325255864357) (lf 1135023667417153620) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101239497) (lf 9150593959243499175976) (lf 15101239497) (lf 15101239497)) (node (lf 1108019665060905138) (lf 90170355810340) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1543675923) (lf 864777994168983582) (lf 1099008063262589036) (lf 1543675923)) (node (lf 140750441906352) (lf 6715398548333900709904) (lf 140750441906352) (lf 140750441906352)) (node (lf 1925349) (lf 7379508373079091216430) (lf 1925349) (lf 1925349)) (node (lf 16712130793) (lf 882795691481792520) (lf 16712130793) (lf 16712130793))) (node (node (lf 1368103) (lf 810743594935025710) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7379454321087469649950) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 8855337974269622157364) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260681) (lf 936845488912203788) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3211601) (lf 134152230699030) (lf 1597575)) (node (lf 97318524510375) (lf 963875879145439267) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178546321) (lf 8855446048566051340318) (lf 132505178546321) (lf 132505178546321)) (node (lf 1958123) (lf 8855446078252865290324) (lf 1958123) (lf 1958123))) (node (node (lf 112711552868493) (lf 734173610343907344) (lf 96768163774502) (lf 112711552868493)) (node (lf 65424767508503) (lf 1117024659922944112) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 7527082324569524437036) (lf 1810587) (lf 1810587)) (node (lf 134706483601589) (lf 130853696135278) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777044239291965446) (lf 1080950779504255006) (lf 140753058463800) (lf 10256777044239291965446)) (node (lf 125907840344261) (lf 8855247882485865283600) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 9297978763947629002798) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527037) (lf 130853695766536) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486285992611741450374) (lf 963865983540813870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344237589254090412032012) (lf 8264916051025648255006) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 9150449851752004452406) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162391) (lf 1153049057351761932) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 1107994367903711254) (lf 4630683653)) (node (lf 132503030849709) (lf 918844286085726280) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308438262509879364) (lf 7379481348182792060968) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107241) (lf 90170355646472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 864770297789153296) (lf 9002947947960004640806) (lf 9731956875)) (node (lf 66524279119913) (lf 7822131135164449013776) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305045) (lf 7822284272944942678060) (lf 15101305045) (lf 15101305045)) (node (lf 66528440377399) (lf 1044943975603830854) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1581201) (lf 900827139132686376) (lf 8781713136357328388164) (lf 1581201)) (node (lf 98531217821732469624815622) (lf 9298023783451228373008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 9150503890549486485550) (lf 15906676901) (lf 15906676901)) (node (lf 17249018097) (lf 1044943972181000200) (lf 17249018097) (lf 17249018097))) (node (node (lf 10920940896786378424328) (lf 864790088998453300) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8707800064226900869260) (lf 7084360459103108497438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722712141) (lf 8265042170506912530496) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309861) (lf 140747017994254) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 882802294994272292) (lf 11208351879)) (node (lf 132504104607889) (lf 1080976071694614604) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104422856248672326) (lf 9297978760649094119464) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132506789224625) (lf 1062934733606715404) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 44531361898505) (lf 1134996725959720976) (lf 1044942877501489220) (lf 44531361898505)) (node (lf 12685058221) (lf 8855193839290336739344) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802128) (lf 8265096202707324796972) (lf 193520556802128) (lf 193520556802128)) (node (lf 9150697582724241866934) (lf 882782497342062600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274414891845003001860) (lf 864785697394393132) (lf 9076897076931306881104) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 9298113855443775946768) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 9298276001523035996206) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 1062926485121302540) (lf 3195139) (lf 3195139))) (node (node (lf 8633859947400709554314) (lf 1116991674574110772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130855843971214) (lf 9150404802561591132190) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507057823949) (lf 8855401031261475225664) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211577) (lf 1153029266276384782) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286727) (lf 3293511) (lf 882795691481792534) (lf 286727)) (node (lf 130304812884133) (lf 1135007172595253302) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948557) (lf 8855355976573503766558) (lf 16174948557) (lf 16174948557)) (node (lf 1648379043718709294) (lf 8265096220299510841420) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 1140957195) (lf 3539321) (lf 8560226089090658467876) (lf 1140957195)) (node (lf 1387172460663054356) (lf 1135024764781297750) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 2040021) (lf 7084333445201925619756) (lf 2040021) (lf 2040021)) (node (lf 68727329415253) (lf 140748495478820) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3556941829) (lf 900806791725080606) (lf 140753864360052) (lf 3556941829)) (node (lf 680003) (lf 7895990169053459496976) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 8264952088618760306734) (lf 1925351) (lf 1925351)) (node (lf 17249018089) (lf 1071946878649925640) (lf 17249018089) (lf 17249018089))) (node (node (lf 88859811084653856798556166) (lf 878301994572759086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772262603) (lf 8264898036627138740254) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 8265105214304626065460) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244301) (lf 140749300662284) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3424597) (lf 114354578456598) (lf 1335443)) (node (lf 131403519221903) (lf 1008911880586788928) (lf 131403519221903) (lf 131403519221903)) (node (lf 7718215763) (lf 9298239963929923944478) (lf 7718215763) (lf 7718215763)) (node (lf 16040911023) (lf 9298276022413756923988) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 878294295977984016) (lf 1098975077242667046) (lf 7527046280383705464964)) (node (lf 135252212596902) (lf 1135039055815114819) (lf 135252212596902) (lf 135252212596902)) (node (lf 120960373571738) (lf 8855247897879028072492) (lf 120960373571738) (lf 120960373571738)) (node (lf 136905641205941) (lf 107762541953080) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 19059081228) (lf 1116999920575774750) (lf 140753863868472) (lf 19059081228)) (node (lf 117111747289221) (lf 7822239221555506102288) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 7896071250339426730030) (lf 7852630117) (lf 7852630117)) (node (lf 1153060608667254972) (lf 127550328602632) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 31338833174565) (lf 1008913530592428078) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 6641611579735509680158) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063144) (lf 8265060179407863906358) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326231) (lf 738668406630432782) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 1071971067906097174) (lf 13221798021)) (node (lf 106114751783057) (lf 963880284506996808) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295916741) (lf 8264925063722461151272) (lf 14295916741) (lf 14295916741)) (node (lf 132507192074449) (lf 107762541953032) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745239183) (lf 954852740864573456) (lf 1153051258119880742) (lf 11745239183)) (node (lf 11511308769138242404392) (lf 9150296708473952649232) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353237) (lf 9150449846254446313516) (lf 16980353237) (lf 16980353237)) (node (lf 136905775538359) (lf 1062963871671484496) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 123158188507280) (lf 1008898686447255592) (lf 1153055658179723332) (lf 123158188507280)) (node (lf 13490512007) (lf 8855337954478412857360) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 8855392014166615818286) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248952513) (lf 1062963868517138440) (lf 17248952513) (lf 17248952513))) (node (node (lf 128104984289445) (lf 918833290969448500) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027415751) (lf 7896017198347805163550) (lf 14027415751) (lf 14027415751)) (node (lf 68727060930605) (lf 7822338327135587500096) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227943) (lf 8560027918612425900046) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541129293831) (lf 3244399) (lf 1062946280089419812) (lf 22541129293831)) (node (lf 8855301943827497320592) (lf 1135019267223158860) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16577650899) (lf 8265006128515753967656) (lf 16577650899) (lf 16577650899)) (node (lf 8892402629997261095088) (lf 96767426281486) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1225023080250851336) (lf 774708756708950046) (lf 1044943977013116998) (lf 1225023080250851336)) (node (lf 532535) (lf 6641602564839673528336) (lf 532535) (lf 532535)) (node (lf 15101305041) (lf 8265105209906579554348) (lf 15101305041) (lf 15101305041)) (node (lf 66528440295481) (lf 1062926485121237000) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125905692598437) (lf 918828892922937388) (lf 1153051262549065832) (lf 125905692598437)) (node (lf 12101532530700077006856) (lf 9298122862643030704144) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577847527) (lf 8264961099116549947444) (lf 16577847527) (lf 16577847527)) (node (lf 3285391) (lf 882782497342144524) (lf 3285391) (lf 3285391))) (node (node (lf 164933992292388) (lf 864791188510081078) (lf 164933992292388) (lf 164933992292388)) (node (lf 62127843418185) (lf 7822284265248361283614) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 9150593972437638709312) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408193) (lf 1153051256509267982) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1071946878649925654) (lf 1106053)) (node (lf 8707655931444491223180) (lf 900825483422752832) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399313) (lf 8265096195010743402526) (lf 14027399313) (lf 14027399313)) (node (lf 16175194347) (lf 8265105227498765598796) (lf 16175194347) (lf 16175194347))) (node (node (lf 3020038157) (lf 3391869) (lf 9076734923155465437220) (lf 3020038157)) (node (lf 1098981675319574692) (lf 1080987063388209219) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1117015867253227720) (lf 7895990184446622285868) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 68727597867061) (lf 1062940781927301158) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832446984211) (lf 918841536971112478) (lf 140750776483896) (lf 47832446984211)) (node (lf 1728707) (lf 9297942718657935556624) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 7084369475098456277038) (lf 1990891) (lf 1990891)) (node (lf 208915598835804) (lf 1044926379994693640) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 127005338443943) (lf 900815593925050414) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 6420241643651337650206) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 9298167918430513791028) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440913) (lf 1062926485121597452) (lf 3440913) (lf 3440913)))) (node (node (node (lf 872488965) (lf 3408215) (lf 1062957271447273494) (lf 872488965)) (node (lf 792729753094504590) (lf 1080969471201927232) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14295916691) (lf 6715389554328785485864) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 9150666042126304673878) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 878297594512916496) (lf 1044926379994841126) (lf 1171471)) (node (lf 35737953558581) (lf 6198817656675055681552) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 7527091331768779194412) (lf 8389402717) (lf 8389402717)) (node (lf 134705544077493) (lf 17181139000) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1153030369411907652) (lf 1302559)) (node (lf 7822338331541218279556) (lf 9297978747454954586128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 9298023799943902789678) (lf 7852564517) (lf 7852564517)) (node (lf 17181884654) (lf 891820483057057800) (lf 17181884654) (lf 17181884654))) (node (node (lf 57728185999399) (lf 1116999921649516590) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510062301325) (lf 7527055295275178770462) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052578913616040) (lf 9298113876334496874550) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473693) (lf 882783596853772302) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 1108015258624950294) (lf 1543577607)) (node (lf 97318390276241) (lf 1117002671837872200) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443482325) (lf 7527082322370501181480) (lf 16443482325) (lf 16443482325)) (node (lf 141303419347177) (lf 129752774836232) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938911367) (lf 963877532305375248) (lf 127555160834104) (lf 96217938911367)) (node (lf 1548443) (lf 6641584550441164013584) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 9150485875051465343020) (lf 6510338079) (lf 6510338079)) (node (lf 136905775440055) (lf 140753058881640) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1351843) (lf 1134999476013858856) (lf 1153035867104346182) (lf 1351843)) (node (lf 1646665) (lf 7896125277042280857616) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 8855401021365870575662) (lf 7047274567) (lf 7047274567)) (node (lf 141304224686305) (lf 140753058463752) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 127554691580068) (lf 963869282075697204) (lf 127554691580068) (lf 127554691580068)) (node (lf 16040730767) (lf 9297969747952281223198) (lf 16040730767) (lf 16040730767)) (node (lf 110016382146554406048989228) (lf 9150503900445091135552) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457321) (lf 96766553161742) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740205138888510980100) (lf 3408241) (lf 140749300858916) (lf 9740205138888510980100)) (node (lf 12148170899) (lf 1008922875703066708) (lf 12148170899) (lf 12148170899)) (node (lf 14430150857) (lf 8265042157312772997160) (lf 14430150857) (lf 14430150857)) (node (lf 7986913395) (lf 140747891392526) (lf 7986913395) (lf 7986913395))) (node (node (lf 11879456911) (lf 878297595452440606) (lf 1071971072335528016) (lf 11879456911)) (node (lf 450591) (lf 7527046280379342618640) (lf 450591) (lf 450591)) (node (lf 17248821457) (lf 8855446056262632734764) (lf 17248821457) (lf 17248821457)) (node (lf 1693419988264583224) (lf 78069083783176) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 99517413499013) (lf 1008900880973979692) (lf 1153055660864077932) (lf 99517413499013)) (node (lf 14027399367) (lf 9150666003643397701648) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 7822284277342989189172) (lf 16577781927) (lf 16577781927)) (node (lf 3416479) (lf 7305649320498383061004) (lf 3416479) (lf 3416479))) (node (node (lf 97318390292621) (lf 918834384642531382) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418129) (lf 9150449838557864919070) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127393965) (lf 9298276011418640646208) (lf 139104127393965) (lf 139104127393965)) (node (lf 3522881) (lf 936838887815544852) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 11811618838) (lf 1597573)) (node (lf 1433647) (lf 918841539252813888) (lf 1433647) (lf 1433647)) (node (lf 114912724066449) (lf 8265105202209998159902) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192058031) (lf 9298167931624653324364) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 9076861023945032040484) (lf 81000834017446539126980612)) (node (lf 134153036538020) (lf 1117015865977405536) (lf 134153036538020) (lf 134153036538020)) (node (lf 680011) (lf 9297942734051098345516) (lf 680011) (lf 680011)) (node (lf 139104933028083) (lf 108863463579718) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10256632915856606773254) (lf 963877533244899358) (lf 140751447654456) (lf 10256632915856606773254)) (node (lf 97926681079912863791333380) (lf 7527082309176361648144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 7896026214343152943150) (lf 1990819) (lf 1990819)) (node (lf 141304224719069) (lf 107763951239176) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 100617059360903) (lf 918841538044854318) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 7379472335485979164702) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 7822284278442500816950) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178773) (lf 1153029266142167052) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1044943972181000214) (lf 1409392645)) (node (lf 1071952929991475342) (lf 1116999922857476160) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929188018558074372242) (lf 8264916056523206393896) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171752) (lf 9298240000213807661152) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 25840603750411) (lf 819744752043212816) (lf 140748628885542) (lf 25840603750411)) (node (lf 66524816023607) (lf 6715326490739862650896) (lf 66524816023607) (lf 66524816023607)) (node (lf 761941) (lf 9150404810258172526636) (lf 761941) (lf 761941)) (node (lf 9150688575524852891828) (lf 1062957274601717828) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1581215) (lf 810740302842593320) (lf 9076734940747651481668) (lf 1581215)) (node (lf 1630279) (lf 7896071233846752313360) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 7822338317239982850094) (lf 15638241477) (lf 15638241477)) (node (lf 17249050873) (lf 1071964470836232200) (lf 17249050873) (lf 17249050873))) (node (node (lf 57727112224777) (lf 819754099167117364) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 8855220868584682405918) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 9298239977124063477814) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 1062927584632946702) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3309929) (lf 8560036937906308562980) (lf 4764852231)) (node (lf 132503030833297) (lf 963882483530252364) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 7822239234749645635624) (lf 1761367) (lf 1761367)) (node (lf 141303419347121) (lf 96767426265100) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6420178585566483398790) (lf 1080971122617221136) (lf 135251742343224) (lf 6420178585566483398790)) (node (lf 103366039781530) (lf 7527028265980833103888) (lf 103366039781530) (lf 103366039781530)) (node (lf 1585320401457348688) (lf 8265060173910305767468) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 135805995245751) (lf 76967156219912) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 810742501865848876) (lf 9003074071839315427408) (lf 1351717)) (node (lf 57729796874311) (lf 9298077826646756917264) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 9150593962542034059310) (lf 7449927719) (lf 7449927719)) (node (lf 141303419248833) (lf 792711609138135052) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11611234443) (lf 1008905279020490804) (lf 11611234443) (lf 11611234443)) (node (lf 16040648847) (lf 7822239229252087496734) (lf 16040648847) (lf 16040648847)) (node (lf 139104127639757) (lf 8855392024062220468288) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359023) (lf 882783596854050830) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152083120300036) (lf 3506547) (lf 1098968476816965668) (lf 9740205152083120300036)) (node (lf 16308920467) (lf 1080980471888609364) (lf 16308920467) (lf 16308920467)) (node (lf 1843415) (lf 9150503887250951602216) (lf 1843415) (lf 1843415)) (node (lf 16443662515) (lf 11812429846) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026940557) (lf 878300893987373086) (lf 1071984266475061352) (lf 14026940557)) (node (lf 12953559217) (lf 8855211853688846254096) (lf 12953559217) (lf 12953559217)) (node (lf 843843) (lf 9298239971626505338924) (lf 843843) (lf 843843)) (node (lf 136905775554793) (lf 130849265844232) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412526040113757855906) (lf 1116999921515298860) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 6420223629252828135454) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642343) (lf 9150449850652492824628) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 1153011673955860492) (lf 3547567) (lf 3547567))) (node (node (lf 130303739125901) (lf 963870381587324982) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192721) (lf 7896107270340352737310) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368015970476) (lf 8265105225299742343240) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3227973) (lf 134152230699028) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 140751447654420) (lf 155653)) (node (lf 130304812916909) (lf 1080963973643788342) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553901350691461164236816) (lf 7822338308443889827870) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856897071) (lf 9298167929425630068808) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13624270987) (lf 3424633) (lf 8781532974780047196196) (lf 13624270987)) (node (lf 64325255864341) (lf 1008923970718318659) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711950549) (lf 9298167911833444024360) (lf 16711950549) (lf 16711950549)) (node (lf 2007157) (lf 1044925283906158628) (lf 2007157) (lf 2007157))) (node (node (lf 115460667555987) (lf 864780749256523806) (lf 1108015262517346412) (lf 115460667555987)) (node (lf 565315) (lf 7084333429808762830864) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 7527082325669036064814) (lf 1990885) (lf 1990885)) (node (lf 141303956283625) (lf 936838887815544840) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 30239724216359) (lf 878300895061114926) (lf 30239724216359) (lf 30239724216359)) (node (lf 7181279307) (lf 7527028273677414498334) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642281) (lf 9150485879449511854132) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293449) (lf 1062946278478807052) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3244369) (lf 135251742343190) (lf 1204363)) (node (lf 97318524510351) (lf 963875879145463872) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609772716176) (lf 9150593953745941037086) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040943791) (lf 9150593983432754987092) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835717) (lf 711647910458277904) (lf 882802295128490022) (lf 112711552835717)) (node (lf 65424633159703) (lf 1117024657037197379) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 7822230229749414133804) (lf 1728715) (lf 1728715)) (node (lf 139104933028069) (lf 134152231018612) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302683) (lf 1080971123556745246) (lf 1099008059235991608) (lf 1302683)) (node (lf 112713432342661) (lf 9150395787665754980368) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 7379562416274619760686) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609204256988) (lf 134152230699016) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8486322021408760414342) (lf 1008901980485435427) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947084) (lf 8855211861385427648542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 9298023804341949300790) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227927) (lf 9076861010750892507148) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 140750776483862) (lf 4630814725)) (node (lf 106114751783081) (lf 918844280247222339) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544200348022960848916) (lf 7527055300772736909352) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419363565) (lf 91269867290632) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96216999387271) (lf 878307490117713936) (lf 1153035864956862502) (lf 96216999387271)) (node (lf 66524816023593) (lf 7895918111459421437968) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305037) (lf 7896071249239915102252) (lf 15101305037) (lf 15101305037)) (node (lf 66528440148023) (lf 1062958374113345606) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1843345) (lf 918826693899681832) (lf 9076861041537218084932) (lf 1843345)) (node (lf 12027736550504384708614) (lf 7527172381168909221904) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 9298077843139431333934) (lf 16443547845) (lf 16443547845)) (node (lf 17249018081) (lf 1098987168514752520) (lf 17249018081) (lf 17249018081))) (node (node (lf 97318121824421) (lf 878307492533633076) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898132620) (lf 7379508364282998194206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930661) (lf 8855337980866691924032) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326245) (lf 792723703900438542) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 891809494249029668) (lf 13355835527)) (node (lf 7084346957107568115856) (lf 1080976073842098252) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12617996332616565440534) (lf 7379562412976084877352) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303419117745) (lf 140747891376140) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 44531361882121) (lf 1135014318145765392) (lf 1098986073030033476) (lf 44531361882121)) (node (lf 16980091061) (lf 9150341744470226436112) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 8855392013067104190508) (lf 15101305041) (lf 15101305041)) (node (lf 2039929) (lf 891789696731021320) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414894044026257412) (lf 878307491996762156) (lf 1153055658985029712) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 8265105194513416765456) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 7084369478396991160372) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 140746883760140) (lf 3219847) (lf 3219847))) (node (node (lf 1417261) (lf 1135006073083625524) (lf 1417261) (lf 1417261)) (node (lf 130855441318030) (lf 9297978755151535980574) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057823917) (lf 9150548936441364922432) (lf 132507057823917) (lf 132507057823917)) (node (lf 3277113) (lf 1153035863346249742) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 891802890870751254) (lf 548871)) (node (lf 130303739076749) (lf 1135007169977540662) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432081) (lf 9150503881753393463326) (lf 14027432081) (lf 14027432081)) (node (lf 1648379043718676526) (lf 8855392030659290234956) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 3020005387) (lf 3187075) (lf 8707800041680603316260) (lf 3020005387)) (node (lf 134702322573477) (lf 1135024762163740739) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843401) (lf 7379481350381815316524) (lf 1843401) (lf 1843401)) (node (lf 68727329415221) (lf 96768164585510) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5704687637) (lf 900827138461597726) (lf 936856480001851448) (lf 5704687637)) (node (lf 1614019) (lf 8264925050528321617936) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 8855247898978539700270) (lf 1990887) (lf 1990887)) (node (lf 2072701) (lf 140748494503944) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120682653817520134) (lf 864786796906020910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 8855193846986918133790) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 9298122882434240004148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162383) (lf 882782497342423052) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3490133) (lf 891820483057057814) (lf 1597587)) (node (lf 96218744414351) (lf 1008911876090257472) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151123) (lf 9298275992726942973982) (lf 5839151123) (lf 5839151123)) (node (lf 1958063) (lf 8855446079352376918102) (lf 1958063) (lf 1958063))) (node (node (lf 918828891648401546) (lf 774708755769425936) (lf 1107982276497424422) (lf 918828891648401546)) (node (lf 16510279858) (lf 1135039060579942512) (lf 16510279858) (lf 16510279858)) (node (lf 1810525) (lf 9150395803058917769260) (lf 1810525) (lf 1810525)) (node (lf 139104664461525) (lf 127553751547960) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 19059671060) (lf 1134993975837745182) (lf 7674737355146901635140) (lf 19059671060)) (node (lf 125907840311429) (lf 8264961079325340647440) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 8265006131814288850990) (lf 7315693637) (lf 7315693637)) (node (lf 1139544861982818492) (lf 129749620293640) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 22542605918217) (lf 1080959575597277230) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 6715398556030482104350) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855486620552901755048) (lf 9150503894947532996662) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375389) (lf 747675606019391502) (lf 3375389) (lf 3375389)))) (node (node (node (lf 107763146522757) (lf 3162467) (lf 1098992666072973334) (lf 107763146522757)) (node (lf 132504104607919) (lf 1008916280780783688) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443416787) (lf 8855220874082240544808) (lf 16443416787) (lf 16443416787)) (node (lf 132507192074417) (lf 108862053597192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 96217938911371) (lf 954842291477438480) (lf 1153052357631524902) (lf 96217938911371)) (node (lf 11511308769138242388008) (lf 9297870661063897497616) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16980353229) (lf 9298023798844391161900) (lf 16980353229) (lf 16980353229)) (node (lf 16712130791) (lf 140751448268880) (lf 16712130791) (lf 16712130791))) (node (node (lf 1335331) (lf 1008913530189774888) (lf 8560226107782356140102) (lf 1335331)) (node (lf 15503909063) (lf 9150485859658302554128) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 9150539919346505515054) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 1098992666072973320) (lf 17248821441) (lf 17248821441))) (node (node (lf 96768366002340) (lf 918841538447507508) (lf 96768366002340) (lf 96768366002340)) (node (lf 14027415695) (lf 8264952079822667284510) (lf 14027415695) (lf 14027415695)) (node (lf 62129722466349) (lf 7896125303430559924288) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260711) (lf 1153011674090078222) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133315338247) (lf 3285391) (lf 1071953479344177188) (lf 40133315338247)) (node (lf 8855301943827497287824) (lf 1135019269370642508) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16577650887) (lf 8855301938875533361192) (lf 16577650887) (lf 16577650887)) (node (lf 9445818464107209818288) (lf 936833944174329870) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1225023080250834952) (lf 878296495940796446) (lf 140750777352262) (lf 1225023080250834952)) (node (lf 532527) (lf 6715389541134645952528) (lf 532527) (lf 532527)) (node (lf 17248821457) (lf 8855401020266358947884) (lf 17248821457) (lf 17248821457)) (node (lf 66528306077753) (lf 140746883694600) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99517145063557) (lf 918841537910636588) (lf 1153055660595642472) (lf 99517145063557)) (node (lf 114912455614661) (lf 8855446040869469945872) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 9297978767246163886132) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 792723703766220812) (lf 3293443) (lf 3293443))) (node (node (lf 164933992292364) (lf 878307492667850806) (lf 164933992292364) (lf 164933992292364)) (node (lf 44535388905489) (lf 7896071241543333707806) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590605) (lf 9298167925027583557696) (lf 139104127590605) (lf 139104127590605)) (node (lf 3440961) (lf 114354578178068) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 96768163627030) (lf 1138821)) (node (lf 8707709976289488486540) (lf 900827140743299136) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206673) (lf 8855392005370522796062) (lf 15101206673) (lf 15101206673)) (node (lf 132507192090799) (lf 8855401037858544992332) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5167521805) (lf 3416479) (lf 1153035864822644772) (lf 5167521805)) (node (lf 134153036538034) (lf 1080987068958376032) (lf 134153036538034) (lf 134153036538034)) (node (lf 778333) (lf 8264925065921484406828) (lf 778333) (lf 778333)) (node (lf 66528305913909) (lf 140748629696550) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836371463) (lf 954849988058832926) (lf 1044949469739221048) (lf 47830836371463)) (node (lf 1613893) (lf 6715425569931664982032) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 7379517380278345973806) (lf 1925315) (lf 1925315)) (node (lf 208915598770268) (lf 1062940778772611080) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 100616656707719) (lf 900815587818102830) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535388921925) (lf 6641602572536254922782) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608430249) (lf 9298276004821570879540) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457297) (lf 140746884055052) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1071964470836232214) (lf 1409359877)) (node (lf 1071953480082866342) (lf 1080971125838446656) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16309215443) (lf 7084324435803647606824) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 9298239994716249522262) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 17043571204103) (lf 810737552788455440) (lf 1062940778772758566) (lf 17043571204103)) (node (lf 31339772813353) (lf 6346391609265000529936) (lf 31339772813353) (lf 31339772813353)) (node (lf 794717) (lf 7822239236948668891180) (lf 794717) (lf 794717)) (node (lf 9298276040563618513108) (lf 891820488761327684) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1288081172555022350) (lf 774711505823563816) (lf 8560226106682844512324) (lf 1288081172555022350)) (node (lf 8412634141899923931268) (lf 7379562399781945344016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 8265042160611307880494) (lf 6778560549) (lf 6778560549)) (node (lf 2097398) (lf 936856480001851400) (lf 2097398) (lf 2097398))) (node (node (lf 57727112241161) (lf 1135002774548742190) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323533) (lf 7822203200455068467230) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 8855446061760190873654) (lf 7449976939) (lf 7449976939)) (node (lf 3490077) (lf 891790796242731022) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 792724804888477732) (lf 2617319431)) (node (lf 132503030833321) (lf 1135017070347386952) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416773) (lf 8264952085320225423400) (lf 16443416773) (lf 16443416773)) (node (lf 132507057856721) (lf 17181138952) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671480967) (lf 1008895936393117712) (lf 129754184122424) (lf 10671480967)) (node (lf 1466539) (lf 6715371526736136437776) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 9298059827641410191404) (lf 6376054815) (lf 6376054815)) (node (lf 136905775308983) (lf 1071986464089030764) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368227) (lf 1135014319756378152) (lf 1153049061244076102) (lf 1368227)) (node (lf 44535120453701) (lf 8265060158517142978576) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 9150548926545760272430) (lf 7047274535) (lf 7047274535)) (node (lf 141304224686273) (lf 1108015258624950280) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 127555161366694) (lf 963877534721294388) (lf 127555161366694) (lf 127555161366694)) (node (lf 16040681671) (lf 7084369466302363254814) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091627) (lf 9298077853035035983936) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391789) (lf 936845489046421518) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 936838887815708708) (lf 79791760605864921497911300)) (node (lf 16308936883) (lf 1008922871206674499) (lf 16308936883) (lf 16308936883)) (node (lf 16711868629) (lf 8855337967672552390696) (lf 16711868629) (lf 16711868629)) (node (lf 1666396741098692690) (lf 11812429844) (lf 1666396741098692690) (lf 1666396741098692690))) (node (node (lf 14026940559) (lf 810734797835231262) (lf 1098992670099800144) (lf 14026940559)) (node (lf 385055) (lf 7822194185559232315408) (lf 385055) (lf 385055)) (node (lf 843877) (lf 9150593961442522431532) (lf 843877) (lf 843877)) (node (lf 1693419988264484920) (lf 1044913185854963720) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 125906229502117) (lf 1008913530458210348) (lf 1153056760375722092) (lf 125906229502117)) (node (lf 128107132035271) (lf 9298239956233342550032) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 7896071253637961613364) (lf 15503777959) (lf 15503777959)) (node (lf 3449251) (lf 7674584201973245181964) (lf 3449251) (lf 3449251))) (node (node (lf 130304007577771) (lf 954863187500105782) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192777) (lf 9298023791147809767454) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 8855355999663247949896) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3547567) (lf 91263223513108) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 107763951239190) (lf 1138823)) (node (lf 3154436111) (lf 954868685058244672) (lf 3154436111) (lf 3154436111)) (node (lf 132506252353741) (lf 8855401012569777553438) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974511) (lf 8265105231896812109908) (lf 1974511) (lf 1974511))) (node (node (lf 112709673787531) (lf 3539325) (lf 1153051257985663012) (lf 112709673787531)) (node (lf 1499191) (lf 1135030262339436640) (lf 1499191) (lf 1499191)) (node (lf 1558297154291384394) (lf 6715425585324827770924) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 136905641320661) (lf 114361021718608) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10256777031044682629126) (lf 1008895937332641822) (lf 1062977062656868408) (lf 10256777031044682629126)) (node (lf 97926681115941660810297348) (lf 7822230214356251344912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 8264961095818015064110) (lf 1597603) (lf 1597603)) (node (lf 141304224653501) (lf 108863462883336) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 127005875364007) (lf 954858784151683107) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 7527046288075924013086) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 7896071254737473241142) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195157) (lf 7674737324360576057356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 1062958370958917654) (lf 2483134469)) (node (lf 97318524526761) (lf 1135012670153392192) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 6641611585233067819048) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171728) (lf 9298276029010826690656) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9961376916589078724614) (lf 819734301515366416) (lf 1153029267886997542) (lf 9961376916589078724614)) (node (lf 66524279136297) (lf 7084261372214724771856) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369933) (lf 9297978762848117375020) (lf 8389369933) (lf 8389369933)) (node (lf 9298262528114529304756) (lf 1098986071620747332) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1843359) (lf 819747502097350696) (lf 1153035866970128452) (lf 1843359)) (node (lf 56630687899719) (lf 8265006115321614434320) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241445) (lf 7896125293534955274286) (lf 15638241445) (lf 15638241445)) (node (lf 17249050865) (lf 1098986069003108360) (lf 17249050865) (lf 17249050865))) (node (node (lf 57728185999369) (lf 819754092724666420) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629901) (lf 9150368773764572102686) (lf 130306960629901) (lf 130306960629901)) (node (lf 1071986469458493610) (lf 7527172407557188288576) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3195173) (lf 1071934784021905422) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3342697) (lf 8707610890496253411364) (lf 2617434119)) (node (lf 106114751733905) (lf 1008918477656555596) (lf 106114751733905) (lf 106114751733905)) (node (lf 65426781003799) (lf 8264961092519480180776) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507057660081) (lf 85221546852364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187857) (lf 1116982327450206224) (lf 17181311032) (lf 1187857)) (node (lf 12953559221) (lf 7822176171160722800656) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818524) (lf 8855355984270085161004) (lf 193520556818524) (lf 193520556818524)) (node (lf 16577781975) (lf 738667307118723080) (lf 16577781975) (lf 16577781975))) (node (node (lf 29140078370853) (lf 878300894926897196) (lf 9076861048134287851600) (lf 29140078370853)) (node (lf 44535120453641) (lf 7896161305839299887120) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 9298167915131978907694) (lf 7986798663) (lf 7986798663)) (node (lf 9482761497348356702400) (lf 1152999579327774732) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15772000427) (lf 1008913530995081268) (lf 15772000427) (lf 15772000427)) (node (lf 130855844004038) (lf 7896026205547059920926) (lf 130855844004038) (lf 130855844004038)) (node (lf 139104127639725) (lf 9150539929242110165056) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424565) (lf 1044913185855307790) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006739467) (lf 3211639) (lf 140748494667812) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 1117009266760155220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711868617) (lf 8265096200508301541416) (lf 16711868617) (lf 16711868617)) (node (lf 16577880275) (lf 129752774836246) (lf 16577880275) (lf 16577880275))) (node (node (lf 114910844559501) (lf 819741997224189982) (lf 1099005864239333480) (lf 114910844559501)) (node (lf 141300197728433) (lf 9150359758868735950864) (lf 141300197728433) (lf 141300197728433)) (node (lf 843811) (lf 9298276000423524368428) (lf 843811) (lf 843811)) (node (lf 16712130805) (lf 747687700647411720) (lf 16712130805) (lf 16712130805))) (node (node (lf 8412490009117514285188) (lf 1135001675037114412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 6641584558137745408030) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 9298023803242437673012) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178761) (lf 792724803277864972) (lf 3178761) (lf 3178761))) (node (node (lf 103915728511141) (lf 1008906383028650038) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716473473078755400) (lf 8265042151815214858270) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298226494919463764140) (lf 8855401035659521736776) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3260741) (lf 17181310996) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 1108015258624950292) (lf 90119)) (node (lf 130304007577741) (lf 1080971125167358006) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432137) (lf 7896125284738862252062) (lf 14027432137) (lf 14027432137)) (node (lf 1648379043718709350) (lf 9150666034429723279432) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 1153029267752779812) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 1008923977362178134) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843413) (lf 6641611587432091074604) (lf 1843413) (lf 1843413)) (node (lf 68727597867123) (lf 1062939682415673380) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3556941843) (lf 864777994370547742) (lf 140753327489132) (lf 3556941843)) (node (lf 581699) (lf 7527055287578597376016) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 7822230230848925761582) (lf 1876163) (lf 1876163)) (node (lf 17249018101) (lf 1044925280483049480) (lf 17249018101) (lf 17249018101))) (node (node (lf 56628003266567) (lf 819750800632234030) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175328511995280900106) (lf 7822176178857304195102) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129453998121) (lf 8265060178308352278580) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326217) (lf 1071953477733564428) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3375445) (lf 17181310998) (lf 1335435)) (node (lf 97318524477583) (lf 963877535526600768) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 9298167906335885885470) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 9298167936022699835476) (lf 16040943791) (lf 16040943791))) (node (node (lf 774698310208405636) (lf 878288798419763216) (lf 936845490657034278) (lf 774698310208405636)) (node (lf 135801968418983) (lf 1117024662070427760) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 7896017206044386557996) (lf 1728667) (lf 1728667)) (node (lf 139104933028053) (lf 135251742646390) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269907) (lf 1116982328389730334) (lf 1108015258624950328) (lf 1269907)) (node (lf 125908377215173) (lf 9297969740255699828752) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 7527136368864564609070) (lf 7047258181) (lf 7047258181)) (node (lf 1153060609204256956) (lf 17181310984) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 8486322024707295297670) (lf 1008901984982138926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939107644646129676) (lf 9150359766565317345310) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835670185) (lf 8265042165009354391606) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277079) (lf 1153051256375050252) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 1044949469739221014) (lf 11074117765)) (node (lf 97318524493969) (lf 918844288233209928) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308438262509879316) (lf 7822203205952626606120) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107185) (lf 11812429832) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9731956871) (lf 900827137522073616) (lf 1153049059096592422) (lf 9731956871)) (node (lf 11511056563710617616424) (lf 8264852992934283558928) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16980386013) (lf 8265006130714777223212) (lf 16980386013) (lf 16980386013)) (node (lf 113038991888536552793096246) (lf 140750777180230) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1843393) (lf 918841537642201128) (lf 1153051260133146692) (lf 1843393)) (node (lf 14430052551) (lf 7822320286348798918672) (lf 14430052551) (lf 14430052551)) (node (lf 16443547813) (lf 7896161322331974303790) (lf 16443547813) (lf 16443547813)) (node (lf 17249018049) (lf 140750776483848) (lf 17249018049) (lf 17249018049))) (node (node (lf 128104447402149) (lf 900818886352986164) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 7527082316872943042590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722662989) (lf 9150485886046581620800) (lf 62129722662989) (lf 62129722662989)) (node (lf 3162407) (lf 738668407972724750) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 936845490522816548) (lf 13356032135)) (node (lf 8855301943827497320616) (lf 1117004868713644108) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12618104422856248672278) (lf 7527136365566029725736) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445818464107210014928) (lf 85221680791566) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1224988445433233416) (lf 756694358199435294) (lf 140750643134532) (lf 1224988445433233416)) (node (lf 16980091053) (lf 9297915697060171284496) (lf 16980091053) (lf 16980091053)) (node (lf 17248821469) (lf 9150539918246993887276) (lf 17248821469) (lf 17248821469)) (node (lf 66528440393833) (lf 936825693675814920) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99517413531813) (lf 900814494413422636) (lf 1153056758496673872) (lf 99517413531813)) (node (lf 57729796874249) (lf 8855401004873196158992) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 7379517383576880857140) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 738667307118805004) (lf 3227907) (lf 3227907))) (node (node (lf 59926403915789) (lf 1135014320561684532) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 7379562407478526738462) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 9298122889031309770816) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309881) (lf 1153049057485979662) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3424585) (lf 936838887815544854) (lf 286739)) (node (lf 6936768500368374268044) (lf 1135014320695902262) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206729) (lf 9298077834343338311710) (lf 15101206729) (lf 15101206729)) (node (lf 1648378493627318318) (lf 9150539935839179931724) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5167489035) (lf 3219847) (lf 8781587017975575740452) (lf 5167489035)) (node (lf 134702859460773) (lf 1135024766928781398) (lf 134702859460773) (lf 134702859460773)) (node (lf 2040033) (lf 7527055302971760164908) (lf 2040033) (lf 2040033)) (node (lf 68727597867109) (lf 91269867438118) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981059645083369476) (lf 918823944785068062) (lf 1098986069003108408) (lf 10182981059645083369476)) (node (lf 1630403) (lf 8855220860888101011472) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 9150395804158429397038) (lf 1892547) (lf 1892547)) (node (lf 1711436585663037532) (lf 96768163627016) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 100617059377319) (lf 864786790463569966) (lf 100617059377319) (lf 100617059377319)) (node (lf 1925323) (lf 9150341752166807830558) (lf 1925323) (lf 1925323)) (node (lf 132506789404873) (lf 8855446060660679245876) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244303) (lf 891789696731381772) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 936856480001851414) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 1008913531800387648) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430150867) (lf 6420241649148895789096) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 9150593984532266614870) (lf 1974385) (lf 1974385))) (node (node (lf 918828891447050372) (lf 878296495001272336) (lf 140749300875302) (lf 918828891447050372)) (node (lf 16510279846) (lf 1135043456478969976) (lf 16510279846) (lf 16510279846)) (node (lf 6510321749) (lf 9297969755648862617644) (lf 6510321749) (lf 6510321749)) (node (lf 139104664461493) (lf 129752774836280) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 19059671052) (lf 1134996726899245086) (lf 8560181070686570725444) (lf 19059671052)) (node (lf 125908377182341) (lf 8855256889685120040976) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 8855301942174068244526) (lf 7315693605) (lf 7315693605)) (node (lf 17249001711) (lf 130849266139144) (lf 17249001711) (lf 17249001711))) (node (node (lf 57727112241189) (lf 1080971124630487086) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 7084333437505344225310) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 8265096208204882935862) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391773) (lf 96766552883214) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3195235) (lf 1107999865461932054) (lf 1105927)) (node (lf 132503030849681) (lf 1080973869248479299) (lf 132503030849681) (lf 132503030849681)) (node (lf 134704470319301) (lf 9150368779262130241576) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363505) (lf 114359611817992) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671480971) (lf 954870333050617872) (lf 107763951239224) (lf 10671480971)) (node (lf 1548467) (lf 6346436645261274316816) (lf 1548467) (lf 1548467)) (node (lf 1135030266232471756) (lf 7527172396562072010796) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16712130775) (lf 1062977065811017832) (lf 16712130775) (lf 16712130775))) (node (node (lf 303139) (lf 1080956280485314600) (lf 8707800060372300988486) (lf 303139)) (node (lf 14430036103) (lf 9298059812248247402512) (lf 14430036103) (lf 14430036103)) (node (lf 7449944167) (lf 9298113871936450363438) (lf 7449944167) (lf 7449944167)) (node (lf 141304224751857) (lf 140751447654408) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1044931881915957412) (lf 954862087988478004) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040730823) (lf 8855247890182446678046) (lf 16040730823) (lf 16040730823)) (node (lf 68726792233005) (lf 8265060184905422045248) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309863) (lf 747675607227482126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3309935) (lf 1098975077108449316) (lf 40134926016521)) (node (lf 8855301943827363070096) (lf 963886874261880899) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 135804116164807) (lf 9298023796645367906344) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445818463007429755056) (lf 1044920335231418382) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 9731956877) (lf 783715955963707422) (lf 1044949474571255888) (lf 9731956877)) (node (lf 532511) (lf 7084324422609508073488) (lf 532511) (lf 532511)) (node (lf 1843409) (lf 9150548925446248644652) (lf 1843409) (lf 1843409)) (node (lf 1693419988264583272) (lf 738668406630367240) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 125906229469349) (lf 954870334929666092) (lf 9076870070726705397868) (lf 125906229469349)) (node (lf 13490512069) (lf 9150593946049359642640) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 7379562419573154644020) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 738667308461096972) (lf 3326211) (lf 3326211))) (node (node (lf 1351139264859242508) (lf 900827140072210486) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 62128917192781) (lf 8265006123018195828766) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 9150666030031676768320) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473729) (lf 96768029392916) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 891803990382395414) (lf 1204357)) (node (lf 8707709974640019669132) (lf 918839888039215168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948497) (lf 9150539910550412492830) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 8855446073854818779212) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217707533) (lf 3441021) (lf 8707908128071660404772) (lf 42334217707533)) (node (lf 134152566751396) (lf 1117015860944044067) (lf 134152566751396) (lf 134152566751396)) (node (lf 778323) (lf 8855220876281263800364) (lf 778323) (lf 778323)) (node (lf 68727329300533) (lf 11812429880) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832447049751) (lf 954870333990141982) (lf 1062963868517138488) (lf 47832447049751)) (node (lf 46734412161093) (lf 7084360451406527102992) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 7527091332868290822190) (lf 1925283) (lf 1925283)) (node (lf 1711436585663037532) (lf 140748628738056) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 127005875314855) (lf 900827139535339566) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551710733) (lf 6715389548831227346974) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 7379562420672666271798) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490065) (lf 8560172032700990390284) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 140750642249750) (lf 2483101701)) (node (lf 1071953480082866318) (lf 1116998271643877440) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14430134419) (lf 7527046293573482151976) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 9298276023513268551766) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 25839664226311) (lf 810727102260609040) (lf 1071947978161717286) (lf 25839664226311)) (node (lf 66524279136309) (lf 6420178585559972954128) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241820749) (lf 7896026213243641315372) (lf 6241820749) (lf 6241820749)) (node (lf 9298276040563618513076) (lf 936856485035114564) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671571086) (lf 783718705078321192) (lf 8707800059272789360708) (lf 10671571086)) (node (lf 8412670170696942895236) (lf 7527136352371890192400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 9150485876150976970798) (lf 15906709733) (lf 15906709733)) (node (lf 2097390) (lf 1044942872669356040) (lf 2097390) (lf 2097390))) (node (node (lf 31338833158153) (lf 1135002771931029550) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629957) (lf 7895990176750040891422) (lf 130306960629957) (lf 130306960629957)) (node (lf 1630363545496281162) (lf 9150593966940080570422) (lf 1630363545496281162) (lf 1630363545496281162)) (node (lf 3522845) (lf 936826793187524622) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 747687701855387684) (lf 4764803079)) (node (lf 106114751766673) (lf 954875284275494988) (lf 106114751766673) (lf 106114751766673)) (node (lf 134705007206597) (lf 7084369471799921393704) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856689) (lf 698136016963354636) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11745222791) (lf 1008885487811190800) (lf 130853695766584) (lf 11745222791)) (node (lf 1466523) (lf 7084306408210998558736) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 7822338316140471222316) (lf 1843297) (lf 1843297)) (node (lf 16577880279) (lf 1108015261108060268) (lf 16577880279) (lf 16577880279))) (node (node (lf 1400995) (lf 783720904101576748) (lf 9076861042636729712710) (lf 1400995)) (node (lf 57729259987013) (lf 8855355968876922372112) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 9298122879135705120814) (lf 7986864231) (lf 7986864231)) (node (lf 141304224555201) (lf 140753326931976) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 127555161366692) (lf 1008905279020367907) (lf 127555161366692) (lf 127555161366692)) (node (lf 13624729743) (lf 7379517371482252951582) (lf 13624729743) (lf 13624729743)) (node (lf 132507057873101) (lf 7896161332227578953792) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457325) (lf 1044931880103510030) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205152082650513412) (lf 3482023) (lf 1044925280483213348) (lf 9740205152082650513412)) (node (lf 12282388627) (lf 1008922877850550356) (lf 12282388627) (lf 12282388627)) (node (lf 1761493) (lf 9150485872852442087464) (lf 1761493) (lf 1761493)) (node (lf 16577896691) (lf 129752774836244) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559503) (lf 810737553727979550) (lf 1107999869354557520) (lf 114910844559503)) (node (lf 1581121) (lf 7895981161854204739600) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 9298167914032467279916) (lf 942181) (lf 942181)) (node (lf 1693419988130267192) (lf 140747017928712) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 125905692565637) (lf 1080971124496269356) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012103) (lf 9298275985030361579536) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 8265006135112823734324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 8560027917512914272268) (lf 3482023) (lf 3482023))) (node (node (lf 95119232770189) (lf 954863182198366262) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 7527172388865490616350) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 9298077857433082495048) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3178821) (lf 11811618836) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 108863462883350) (lf 1204359)) (node (lf 61026049777679) (lf 954868679756505152) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556881) (lf 9150548917749667250206) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194287) (lf 8855401042256591503444) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552835723) (lf 3383707) (lf 1153052357497307172) (lf 112711552835723)) (node (lf 31339772698647) (lf 1135030259721961539) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 7084360466799689891884) (lf 1810643) (lf 1810643)) (node (lf 139104664576213) (lf 127555161251944) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256777044239291965458) (lf 1008893184392585246) (lf 1071984262045827128) (lf 10256777044239291965458)) (node (lf 97926681115943859833552900) (lf 7896017190651223769104) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 8855256906177794457646) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224522429) (lf 114361021104136) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6715398561535624495238) (lf 954858784151855150) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551661581) (lf 7822194193255813709854) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 8265006136212335362102) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277077) (lf 9002947933666353479692) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 1071965570347876374) (lf 4630618117)) (node (lf 106114751783085) (lf 1135012667535679552) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135158293) (lf 6715398561528040243240) (lf 64327135158293) (lf 64327135158293)) (node (lf 1657386792662138960) (lf 85221546491912) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9961448974183116652550) (lf 878301992559493136) (lf 8560226090190170095654) (lf 9961448974183116652550)) (node (lf 35737953542185) (lf 7379409277394614468624) (lf 35737953542185) (lf 35737953542185)) (node (lf 761933) (lf 7379562415175108132908) (lf 761933) (lf 761933)) (node (lf 9298276040562678857908) (lf 140750642962500) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12953313425) (lf 864783498371137576) (lf 8707908145663846449220) (lf 12953313425)) (node (lf 12027664485213765386246) (lf 8855301925681393827856) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 8265060175009817395246) (lf 16443613413) (lf 16443613413)) (node (lf 17249050849) (lf 140750642249736) (lf 17249050849) (lf 17249050849))) (node (node (lf 10920940896786378440740) (lf 864790088797028387) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8707854109071898132676) (lf 9297942726354516951070) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 7822320312737077985344) (lf 1941613) (lf 1941613)) (node (lf 3227941) (lf 1098956382188781582) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3359083) (lf 1153012775078117412) (lf 4764917767)) (node (lf 132504104607913) (lf 1008918473160097859) (lf 132504104607913) (lf 132504104607913)) (node (lf 65427317907479) (lf 8855256902879259574312) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303419314385) (lf 936833944040112140) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9346855575561) (lf 1116999919636250640) (lf 891820490170613828) (lf 9346855575561)) (node (lf 12953559213) (lf 7895963147455695224848) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 9150503889449974857772) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16577781943) (lf 96766418583560) (lf 16577781943) (lf 16577781943))) (node (node (lf 88253503491431971867082756) (lf 819749701120606252) (lf 1153051260938453072) (lf 88253503491431971867082756)) (node (lf 57729259986953) (lf 8855391997673941401616) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 9150666020136072118318) (lf 7986798631) (lf 7986798631)) (node (lf 3162371) (lf 882782497342128140) (lf 3162371) (lf 3162371))) (node (node (lf 11745452171) (lf 1080962877555081268) (lf 11745452171) (lf 11745452171)) (node (lf 114362766901390) (lf 8264961087021922041886) (lf 114362766901390) (lf 114362766901390)) (node (lf 130307900154029) (lf 9298113881832055013440) (lf 130307900154029) (lf 130307900154029)) (node (lf 3522869) (lf 1098956382189060110) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597722763) (lf 3252619) (lf 7674728330355460833316) (lf 9597722763)) (node (lf 1482805) (lf 1117009268907638868) (lf 1482805) (lf 1482805)) (node (lf 1761481) (lf 9150539916047970631720) (lf 1761481) (lf 1761481)) (node (lf 16577880243) (lf 747687708499165220) (lf 16577880243) (lf 16577880243))) (node (node (lf 14027202705) (lf 819741998096760862) (lf 1108013063494090856) (lf 14027202705)) (node (lf 17248559293) (lf 9297933711458680799248) (lf 17248559293) (lf 17248559293)) (node (lf 106994141370981130044981282) (lf 6715425586424339398702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956300009) (lf 96768029392904) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8412526037914533249156) (lf 1135014320024813612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 6715371534432717832222) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243881) (lf 7896107282434980642868) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211529) (lf 1153012773467504652) (lf 3211529) (lf 3211529))) (node (node (lf 97318390243469) (lf 1008906378532118582) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226405969936) (lf 8855337962174994251806) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9298240007367613317292) (lf 9298122893429356281928) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3293509) (lf 114354578456596) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p40559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b629e81c70b590036294816080170394029805700a213ac81c8fb500160f4c81f400b80a613ac02b804f00aa405c80f80511f6a089c91c903b02aa039481c806d01ba022400586e520521bb4375800d2082411482184ef060219943ae8573084a1c640d383cd0dc2475422a8492801b1b940298057009e015480b80511f6a089c91c903b0dda410482284ef06f20c04332875d205a1c3438c903d073e16d4318800c8017014c2758057009e015480b901f00a23ed411392392076153c072903901ba002c82282cb86021994136400b80a613ac02b804f00aa405c80f80511f6a089c91c903b01ca40e4733806b00da03740058001038a403481485290b1a215c42c87650ed61ef43f28161059607940f382f704d6197481e44eb81ca01ac036805300aa014402784eb20423edc80c921902aa15d491c81a3208e0714807902b1f561f141ed904a9f570c3c02786eb209e11b41a8836f205e48d47f647c5a08e153c294902b001600042c688570eca1ef40b182811fd913ae029805500a23eb4275805300a20f441e78fbc89d715d40298051009e3ebc27592390f8a0f447df47c59f5e013c0aa857509d6068c0e292391cce01ac03680dd00a60144005800107a23ee47d58fb10a9e14a42c6885710b21d943b587bd0fca058416581e503ce0bdc135865d1f7513ae7d7857500a60144027822709d61b943e2818f1f823efe7dc8fbf1f613f0633183750b613efe18786eb1f820dcc63bc46d06a11f16372857502aa06940e48fb91f7e3ec2275cfaf044e15d4035806d009e13ac0c7830f06e60d442408c7689d73ebc2ba815500d601b406e805300a2013c27581a5039207147dc87c51f553ebe029805700a23eba22bc44f08ae12aa91dc4d7029548e60aa85690392068a91bc1c503fa099291ac281012a4762919c083045a036a27bc6c709ee1632918c27905b548be26483c4a45709c415547e3a4421f8a8e7c1e504d53ece43687e49ccf0a74072806b00da014c02a805700a2013c0058001239e399c81c8fb5205a407c80b822702aa069c0cf85010a1615342b98569038a410c81d900d205214a4375858d10ae1d943de816103ca079c915903c9ccf0a74029805500a2013c7339021203248648fa4e67853a0374029805500a23eb4275c30f00a6015c028804f02aa15d48fa81a51f660db41a883cb07a23ebc733824909d6407623484aa9f673ecc80e5229861a48a2916c30d02a6012c017522b875e19742fc52298672101c19b5227899212aa433c88d10cd489616e814a89d713ac1d68424a437152402583348fff20f43ff51cfa39e0a74072805300aa015c027921b207247d480c521ba39e0a74035806d00a6015402b804f244a407c80b8155034e067c2b9856f0ad20714821903f2076403490d9028a44b0a748e7805300aa014402791f51f5b0f447d6522389e6052a910c88f0f79486e37587c4a42719dc37151cf853a0394035806d00a6015402b8051009e484c90c921b07a20f3c7d68fbd02aa15d40d281c9038a3ee47d58fb10f8a1b947dfc6eb0dda3f047df867708da1b8a3e2c54f0a4e002c00091cf0b1a025c42e81610ee31dc43e2521f8ee21e82043c129010d487606e814a8447088c16d521381ca014c02b80512425486e7da8227202d48667db82272031485e262838908120f0290ac169005d48461e89210a42740847d7d01f07a23eba908c3cf046d3ece1138fb2a41f069c2b7920d8ae61ce2905c155034d482634887731126464a903c67f0a3d481644987732407210424a52018c5a47fe06c8236a3fb3a741e88e9aa3f7076411b51f9a3c2137a8fbc62d0e6d47d60aa8575034d47ce2f991d4a3e31cf43a58deca3df1d143a3873b1bd91e2e43f878aa39f153c8e7479f8f3e043a432c5270a5a19022e8c86d0f3d003600680010a5a0c6c43285d0a3db19dc35a47df8fbe38ec2f58cf68fbf179c2f98cf28ef71dec3ef51eb8cb2196c32990eea3d3223c3fc51e78aea0692432c86510fe1fea8f2c83f1063227c41851e38f2e21023eac8950fa947868c38840a3bf1cf43a18df2a3bb17b428f51db848a0c0a8ecc00d0016000429a831b02c6475e3ff883d0f85475626683c6a3a70b7c8de51d18fba221c3d851cf801a0004293831b0b1a47363fc888f10ad472e2dc85f6a393076411a51c78aca16a22d9c1d90be205ac10845b18b6214042d951c5841e056c14451c38f6a226a8e0c0890b7e46f243ad1a50b96226431e87778eee21d28dfc15702b20b6a8dec1d9042946ee1688234a3730b9c2f9872ca36f161431f51b5898246ce34987128f5f1fac3cbc8950f5d1de63bc8796a3630b8c0ec823d02ce46bc1da8210a35f059c171820ea35b0c4418984aaa35710a422351a98852119a8c4d1890c81469e2e581eca34b13048d1c5cb0e294686138919f83b20b8c16d519d898204b28cdd1870fd5466610a919782ce09b28cac2ed05d634528c9c4c10e2546463dd918f911a1f1a426c08901d11fce3bd87f28ec31d8442684fe8fb7227c3ed518d82da074a8c5c63d0e2a46264399187912a224a3dcc89f0f71461616782aaa3070b8c10847b58ef21ed28c0c093025e45fe074917d8f5e22543c8517ba2f6337c04a8afca2f7024c04c8b5889c712d409644e187160efa24ac4e3092a13828bcc5bd05b212aa8bbc38f07b9) (ReplayFast.packedGroup 6 0x17e23fec4f524911e7e7829089201e35fc83a804f25820df4248847f091241fc94b92c120ea0c1c02785691fe6040c3cf909308c20a8c94a479f9fe641d497f92a90ffa4244436828508821e7a97fcff325524244298844106394aa629c86770d761ad4371827105ca0a426bfd00f1e0a42249549075009e4b046bf9297a0b206c403b924125f935fe83a8569251642448338ff3052e0a1494b87030902424c2308d7ea55306a48078f0520ea013c96080770f0a20f43e792a925fb0a7c96440b181623c128f3c15523cd4b7603c86730d8e4b743e852fb85be083a97cc30d066d4bd605f9285100d1e8e3fb8341911a1e8a058d08b01620d02971c5670a42072497192d925e94bde14f818ca5d70c3402492eaa5eb4234296907ea5e70e241f040b1a49e02c203cc15100f14ba602b92eca5af0a7c80752cd8b6a174a965c88f0ec621be0458010816302c443792d6a57f040c090486f816201ac0d4906710de0ddc94b486fa57a423c2b481550352068c10d9089259a4ba42ac886f211902c6058805500a24afc82c52978f1e16c2058d2c101624a5c84452bfa0ce200c7e45297a59601da401c227247102c606e92bf100600c401c929720fe419c1dd820701614bc62878511005d4afe02b92bf212642349799059201e4a4e18382a525264b24405d2b11015200e95f909300ae200c97852f3a57e424c2ae805720ce48e495e821b25d2423c437c80b0b6a20f4437860ea5e3157492452ef861e14dc024837125d70eec19a52bfa57e4bba969c53b25a54afe975905900aa4afc97652b5a496200e95a8802a5d74bac977d08918ef0c3c2b2837718ed4bae02b92eb25db4b0403b52eb80ae1e1c3f4880d20ce4ba695e908f25cf156492452e58d92147a971c1c90cae16aa970c2a705b54b0e27a904ea0771c6435b903b04fe0bdc16352a9a55241621a0d08b06824b0a96fc3710b594b763f48880a5b7223c42784fea0771c6481d86b4a59b14dc0d492cc834b05540d24341a49e0d0296cc56706e214ec2d74341868206a41bb85b10f1e419a96bd059036241d2001c003017d493e385909486830d0483a478f8cc242521a0d08900ae0c1c0d481b120b2419c0aa856903464af4113821b211e3f242ac83411006201c446887f0efa1e3c05f800300e501ee0a8805500f3157c927400180f2000403d52d58e3217fa969c3710b514b46182803906394b3696685aaa59f19dc38c86b4a59b194c84a52c3a1164b34961521983c20b6a3fcd2190ff14b36807805300f24b2e3be888d0f46159c187837706a211b4849900f25960a8c83a52cb8ace0c3c1bb8351201e014c22d812102063fca961d2c321114b260a8856103194b0e96092c321264b1e2ae904ea5874b0c2ac92c5a546423a961d04f258300d47f9524382a20a7c921807886870c1c0a88561031a0d0c14e845b0dc54afe3c387e9101a492a95ec22924714aee14f86ed050a3fb494052b98026008c2a28455066d4ade9538076a56b22343be807683e7080c0f982daa56747a440252b1907a1f3a957d25b0fed4ab68178854a55717dc28986b4a553072483352a78f0e1fa44069248a54b0a1408752a38e5e425219fc307067d4a862a881bd0d8e0b24338827f0d754a7e33b85450a3d4a569499295024100160298121000a01da94ec03900ed4a6e1529280a5330d4c1b7858d0a4e41fa94bc03700663dd294ad27b10114a4e2ae846106854a46934805710b64a3e03b928d907a1e12945c5390e1216ba806c14f20194a2635a82750bfd4a060a89280a50f1f2c942c87f0f1d4a0e0a881b10316490403b52818aaa01740c6527f82a2040c14f818d24fb04843e6927b90da1e9a14dc16d052f0a6c1678296a3cf019c8f352798c3a1cc293bc37b0a7616a293ac6d10e651afe0a9804702f11ae61c483de8bff1afc28286b88bf717fc28185faa4e71cfc39b5271897a025c7da85cf24df07b4936c8990faf21dc3eb526b8d261a546ef408587c60f7404280daa4d3154c2c652678a920602932c07f014d498e33b86b6a4c3146c017525f8fd2217292ec5412395496e4468803249105860a7803d03ce058292cc07f01b502ae03f80aaa4af19dc35d41a782aa15cc0d3525580fe02a2929c12901514946218868283b7055c0ed802ea09f015c827524f85420632926c0210a3d492e2b09249860e0d02923c27105b549160aa856f0a3d490e0c69241a31e1df291fd23f164e1a4458e523f8d261a545b1523d82a6147a91ac0750f7b1ef490cc88f0efd413e183834100ea412e401888d0ef9411e22188971057221c41550458c5a036c1ef50438a3e19f4255504186fa16a281fc5630b5540ee241875c9127130481d877391261dcc81ec84109b940ee260870e910b225c37987758eea221218dc305063540e601e80451ebd40be4468802a05b128c25483c0a053053c0b0501f860a149c1b0831aa0331e2c3df50178cf212aa806c2810a5201040b14fed85921f1c44687e09f7f076404180da9f7b1ac439440ad815a00540584fbb89920c841e04fb98dc21cd27dbc6ad0d3e147a7dac5cf0e293ec63a687350ad60b84263872b0b721f927d7c1d9047e08da7d6c4bd0b92462a7d5c74d0e6d399e266872a90b3188c39b47e58e521cac33b853f0a3d1f163bf876580221d943b1476b8d921cd2275c53b0661)) (q (ReplayFast.packedGroup 6 0x1f463e89058a1131674381870920831a0c28f4fb1894a0f7a44fd1872349225605f928703151f4640687d10315223e114888d8ade068a443c57506a122062b38350817702ec3b2434380c20d0a43fc4b509b921f602a928290f70d7c94848778362490a42fc155241d214e186888090a30c3494f484980c24a4a006c14f0019211e25991a2907b3ec47d5483b8a764102165c0ff059520e63a591de8feb1d248f84165829e05920afc14f02bd058e0a7816286330c1418c431f860a0c7a0c4c1510311062e0a8818a8b6708f42d94345860e0d1237cc6f910f91ede3fa87b68f331fd43cc481590922052416c849108d2076424882c8fd3212440e476f8fd21dba3c3c7e90f0d1da641e87688edb20f43b647a9907a1ea240dc8771035204643b88108fa721dc3e9479590ee1e52407c887101d1f7644387dc902722544094817912a205a2dbc89f0b6d20d644f8834870f21fc1c3482590fe20923c4c88f0f111d7e446875e8ceb21ec33a45b790be16da27fc85309fd20de42884fe893b20e424e4835906a127240ac83b0939204e41b849c870f204c1c34769902a0e1a008c76900211d9e3b380108ebf1d7c008476d8eda00423b7c76f002141fe38c853f2555016e02d92e6a0eb0184964506782a6499a0b0c52f02c14166030924aa073010481c500d83724032275c30d09d501b62b4806ca01f018c9194105824e04120f1c15703c5068e0aa81a2834305540d0418182a606020bfc15302fd05ee0a9817a82fb054c0be419f82aa067a199c30d06650ce6186833886a30c3c1a8427d82b209f221dc313087505e60a98178826f049409b4335861a0cd2198c30d0661200e03188029fe7019c8fa4f05861a486a62dc4cd237122061d8833484330b54155421384260b4410c487189420f8242ec07d017d213e2a092ea8fa31fa43e847ab8366419a3d0c38907891e3e2b585b90a3d1d8e0d992ba8d8f4ab42c5400f894a11c2002c00f1e0a00140de907488bf086c05f445d87120f72002cf0510ba41d47828ff3006a00141a9800f06ca41fc1af908910e2403c081845d08b611b4849855105461e8409087ab0f521fa441e88810fce1b1c33990910a8a425438392a088bb00141a9800f1e0a0d7c84490751fe60d9483f900f0ec60c342bc83510a9a15c42ba9093055e41640e982a3109e49fc3c7845d08be123c2458c5d18b612bc26d903b88862104414c895105121c6186800f0dda1bac8489093257211b42b883508f0b03cc06d44f78266052a002cf05001e21c43c2845b08da424c80790750dd60a8c002855109ed31860a8821f03150c76182831c8f0b1e1442e8f048f0b41d43c292ed1e091e16782878510bb014c807418d82a206323c2c785107a1f3c3c387e910ba21c4187800f201e3184833905900ce15d481d83512126154494c506782a2155497b503b90e215c48078c610f0e1fa442e830f001e019c1a892990a9e4b12630c785107a1f9c3e787870fd22174187800f0dca1bb43759091212642542b8867718c24a8c14e908f2502153c82c806706a20dbc83f85270b1618bc318908d0a7e40ea7e4c2e505b521c68448f0500ae21c43f4878725d13dd606f807498c3003c37286ed0dc619dc848487d8a7e4b3a438c80d001e21be2a9924889ef217444084f6800b1fa43c387ab000921ae068802e8f1f41d4187800f201e1d8c1a885710aea424c15786eb054631823b1c00f00ce4ae482c92bb2121182604084aa8abf1e1c92f858a8aaf497c3c343378c5a1ce2001c00300e102c602e927e801f422c927800f20b241d47828055066e422c2ab8065016214e4848855f2126213c7f9455fa11614dc8469075201e003c82c829f1f9206c402a92c502a2156c10f85b5031a1d8c30740b1a0ea3c1419b8557201e003c82c829f00ca3f240d8805502a2422c2b380b106a616bc2d481cd0c5e193432b908f211a156c10f85b50c1206322abc00f20b241d4782908b066e159c18780b106a60d4422d92d70aae42442af8c772125157e0d880550abe1ba496e4557866e02c41a9908b0ace003c29c85af0b521e3c0e6400f90d63c14845833700ce41d42b380b106a60c3c1a8845b18ee424c80782a300a6419c97181c9257a4b642d8928b211e41fc32b9091060a423433986e90aae003a427c2850dd2213a431c88f10c521b61c484aa866f0cdc435d24f2115213e0d882a11fda01e23e3c0bf0f1b22343c6479f8c0e21fc435479d80ae040c152846124fa4b2219bc3371e09182630487638fa21fa44384337a112213c82c900f211602c41ac907f0a760c3483a81b1258201840a8830706a64bf43e487c7111e22343b1879d0efa1e7c038833700923fcc7ba810310dd213e845856901620d4c83381c90b5e14ec83f83591e09003e2da86c710fa220444787e9109e1eac27f800f02411e9e3d3886d0f051e8615184550f3e42443d086730dd21fa444086c68f3f10f422a8ff32122040c95240b1a11602c43cf806720b201947e48f05009e004c00e907525ea06c4960870300ee424c3c292b100f14bd682c9075201e4bd42af855b258a424a969c56725a54bd60d8829f20ce05442b39243031a037406f87c71eea22343be8077007241fc29d92d906e216a412a80a68f3f02c43cf908aa55303e410b52978a1616aa94ad2f525cd35fe29b85b90c86) (q (ReplayFast.packedGroup 6 0x14cc0b140fd81fa4bfa1bac359249103f607e909b06ea0d4c7aa80031f4a00cc98787c722de039403a877f23d23164990914498b314d484a40fd9eaa000c7d280330f8e3f0407e854d0ace455c98792b71ea903f629e80fd22ba198c2d680fd06eb45747e08f5500063e94019930f0f8e45bc1ba91570ab24ada07ecc59228a3f0407e853d1eaa000c7d28033261e1f1c1f380e507360f0c03a8adb0efe096c8f485ab063614c48ba870522e131667e080fd0a7a000c7d287c722de3d5462c931322ba039498e932186e2455c98fc55926014c762d6825b15b14c4e331930d86f616b262ccfc100063e943e38f550a9a159c2b4915721924c048ae837b18b14c0601980e5209d3f061a992fe8fc70e2c2de42c98ace16b207ec53d02fa05ec00980fd219215a497b81a481fb14f40be804b22de156c8a280031f4a4c3c3e38f5501fa1df48c7818b0436087c7f482c922ba0f0c07287cd873603cc56d42c98cc603de07b826881fb3d54019807700e20d8c1ac80df22ba48e48ab40039eaa4c340018031006e4c0484d400380064c3433180fd261e1f1c8b78f55059243242ad87e30efa01dc1a992dd22ae159c1e885ad1fd214f410f909b0f9a062a3f1d16f0ab6000c98787c7231e40bc0c5821f1fd20f448ab92dd24910b268938003261a198c98787c722de3d542b488031fd21f8c03b877d0f0640bc7d9805b22ae0dd47e091e700da16b4372829d213614e4164828322e11f8e2b4835325ba16c403685ad22ae1b9484d85210a72479c8b8829d0506058c3f182c8a61f3d5402a80512192200c7f452bba576043a986d16f039243242ad8f5500aa072c84d80370006198c07e87c70f9a062c10f8fe907a2455c96e92b48f9b3d5401b87c90f9e4884946807706a64b743e69156a5bb3d5496e8359009245123e6cf55006e3b5c277842507960ecc1d884ab228a11a429a88812052007400981e5014d000e3e3916f1eaa457400181cb0392426c89390c9006e156c986835306c64514024853b25f2401c21e905302060a0402e810f0ba21f32986d16f00060724864855b1eaa01540e5909b006e449c3e3931ca39f473c0af4003a2ba3d5400190c910063fa4071930d1eaa200c7f480510ad21f1c8b7930f228a00e403a877d205e016c8ab837725fd4c3e024853b06fa4be424585aea61b3d541a9836306ba45148ab80490a764be496c80672619000e3e3916f1eaa01542ad930f1fd2038c10f818b0f961f3c942928d00054c3e8b7855b1eaa015489387c7261e3164989915706e2451401c931d80ee4c6e3be9319a31e017482953138f8e47d48294c598306449c82982af053e3162987cf5506a60d8c1ae914522ae012429d92f9261e0194986c47511014c2629d9144a60f156c02a80e3260b087c03a924103154bfe8dc91748f8f3d5497f930522d24c1c3e38fa5008e4c22983c013002e00547aa9105261a45141b193070cc64572986cf55245a4c22983c35303523d541ac91570ace16b4893853d036e426a3e3d105260a45a401880131eaa1f1c986523987a23fa23e3cf55100648e47f4821b00a201f406f80730f8e1df2982d3131ea94bfe8b78f55260a3e9497f9315260e426c1a981a91eaa3b5c89381b1220a432496b806d00ce198c8ab835d22b94c1e9838f54a61f3d5496c8fc1228a0d8c8ae52ff9eaa00cc97f9157261e3fa402880df00e61dfc3be87890f1a4c547aa80df00fa014498c909b035a4324882806708be48e298cc5671eaa00cc0d4853d02fa079404d8393262e45141cd915d06ea16b43319104a62f0dc419a530f9eaa4c5c9879168a62f01940d48f55036a43248828227262315d40d152ff9eaa4bfc7f49311262b45a4989c1bd224d4c467aa930fa20a200c986d0c9261706c489352ff8066037c97f504ba0964922982cf55260a4c2684d9307836e449a96ecf5506a60d741ac92dca5ff014497f5305a24e4c0e0d48f55037a44148b4930183fe4baa97fc05b2097412c03952b387264924959831a8087010c140816280bb017414f818ca5fb151c0bf52f784e20ab297ac2e323794bb605183c2a5d714f40be52e9885e12aa973c4c90f414b8e400877102c50b36140900d0fc60b3296ed15d228a14ec42951f18ac647c296bc5690a7a4b3e0d281a302fe46840be52c98a9205fa962c54902f94b0618091748c9f193c8ba52bb8ba21f02958c1ff014d4ab61d88424a5570d4c1b78373228a457431a9090879315540da818a87870f0c25083c8a54b15d406581a2a54717ac335488d84622232849d09321154a8621c867f0209046e081811aa53f0c040a552998d36147a411c7b7025d0ffe01f839b07fd1ff626e881310810ffe1ff8823104247a481787fca52718d4836529184e20a42943c57303454a0e13c9250a503078428f527f894a0f8293ec4a907bd499e2b185370c8616aa92fc5370b55493e29c85650df616aa925c389077d490e2638724822304443b246c7a49218d43635233898a0efa90dc5250dda1632845c03f2115483e298831ca3731c2c8dc51f5853e202a8f8c6490b51477e1c483c08ff720943fd51cd8a821e828dcc6610b61468e1c68086a30b461415e82b517a146165f182c3178142561cd831a8ffb1ff418d5093a39a4246293858aa11f15b41a8480ba0b2202c83a508da30a0c0a845c39b203d) (ReplayFast.packedGroup 6 0x3f4001864f1eaa4c4c7aa916906be154c95383b900ee3d52328c77d231e0f2202dc05b00ed0f262aa805507920bc40c6464f87b6455a27ec441241d0ee607e8003035213d41dc90c889eb018c44643b9a6163d5210ec29f058d06261e783c481fb13f48648f551fd201448038035224e06c407e80dd00e202ec829415f80920ee419a411b808e05f205dc77d0682463c3bf815100ba0a7c08184fb031202ec08d40fd81fa4b0488240fda00e3d5489384fd219206c401a8fe900a21eac27a80fd22ba038c038877f0efa48848c7818b220a086c327826b03ca08740af909a8c9f193c001421d9eaa401c01a84fd2192449c0d88fe900a2038c038877d205e1dfc3c481e503fe3e9403e809b07260e6c8a28f0506a641641b7915681fb1eac27a90071eaa449c27e90c9006a3fa407e821d10f9057e140815e81fb441480386510f5614847aa912709fa43240d880351fd2000c1a9916f22d2158c07e85ad0efe1df40e59221231e426c98482810436473a8b7c3530a42149c2948525228a426c8ba91708f57401c7aa912709fa43240d880351fd20144980915d0ca245bc8b487ab00e201dc06f83651f4a451427792ac8f5713f4864916f22d23d548938fe900a21df48c787ab20a545be980915d220a401c3288f55224e13f486481b1006a3fa407e877f0efa48848c7930304364c2207ecf5500a2000c07e807701be3e9496e916ea61313f48648f5503623fa40288003031615848b74651800619448825301a00e3d5489384fd219206c401a8fe900a2000c0718071251a216c980862f220a19348b4855506ce162a980d105260245a47aa9007006a13f4864912703623fa402880e300e21df48c7877f24424c0c10d8189053e414a981c26d04d6072c0f2902921354c067aa9007006a13f4864912703623fa402880e300e24a3442d877d231e1dfc9108555201a0d9c1e4818d213644142c6821b04da09ac15b82bb02ce2c5a956c3792559117e2a4845ea57b05fc0d191a103494aae024833289fb13f488252398dda00d443d4f758a92012c19c4ed78066413a27ec0031fd23d5476b84fd0c9a4c5227ec003045215bc0d481a300ce004c7aa931522ae0c1c82981a91eaa014491c9127036e426c9818fa5006601f406f811180e61dfc3be902f0f1a492419f80bd09fa044276bc0030ade3fa476b9169257a0724326806722ae48e47ba877f24424c049558491207d4aae7aa85210a7a14e4955909aa603000c2b781c90c9a3d5403685ad2136148429c92ab806e4c840b152399eaa0d4c1ac93090b593b5e0018fe91eaa3b5c7ba836706be45748b7c3cf22ad3dd67aa80510f8e3e947ba909b006e01da7bacf55038a07fc023817d0a924a748a24ed7800608a42b78f551fd201443be902f1eea426c0e28ed69eeb1dfc9109127201a401a76bc1a300ce455c1af886e8007000c82940f7844e03da3e3c03300a23dd205fc0f3060209b202dc00b0001000e76b8f55261e3e9401987c700a601dc05f909b1eaa014c76b930f1f4a45bc00191690a9e1f1c3bf928d23d2216c02d915d2602157c84591570a4214948a2917100964aac22a92f880b7016c882517588aa117e02592f880b71df43c6902f231e02fc84d8f5500a63b5c9878fa50f8e45bc8ba8fe900b601f406f909522ae432498d8575038a117c0d151758efa40bc76b916f000645a42a783d12492455a05fcf5500a63b5c9878fa522de000c8b4854f0f8e14a42af915d017e455c95387c71dae3d549878fa500a600cc03b455f8066153c07286350abe01d205fcf55261e3e9491c800322d214a47aa80531dae4c3c7d2803322de153c3e380750efe1df494692210f1a216c006858b03ca4414317917507a23fa403e80bf043603fc180826a9daf000c8b490531dae426c29493189daf3d541a9800322d20d9c8ae8365228a3b5c2a48f0500964c8e1d483ad25f24c7622584aaa6334c3c7d2800322d23d541b3915d06be455c98c80330f8e014c0388f55000645a41b2914506be455c1b3915d06a64c3c7d280330f8e3b5c3bf877d2442463c0b1931b263a4c8c1e5901ca6470eb422883310a8a4c86803828722e14c6e001916922de3d54033806526354c767aa800322d20d7c8ab836722ba0d4c8b7888707a24c6e864931d1fd14c667aa923981be48e2987c00322d21f1c7aa930f06a60d9c1af836522ba455c8a280490762214c78283330a42151484d843d22e200dc8039053050e040c95dd2bb02c54c3e7aa930f00a6414a987c00322d24c3c84d852926321f1c7aa80770efe48840b191270502401a987d3190f8e3d549878fe900a201dc9878fe926364412987c0ef008e4c3a98dcf5500a2011c001916922de1df4946918f10b64c6c864931d843e0f22429c36d10a54c6e8b7800322d2153c3e381ff038a05f42908547224e16343769170a6333d54989c035200d4c3e93281ff22091b1e2a786c68007000c88240ab8a6a0c6c814839303ca02aa92dd25b0f754c1629d837b10a7012442952d7838e4b5a97fc53b262d3f061eb84aa8f0320943c0460d85063f02305c5390e0a16a227cc60b09f2183207ec0711ea9000e3e3916f00063e9407e81cb0392426c89390c90ab63d54019930f200e4bfc98d8070a5ff0a0498c8f5500661eec049815ea56f14d418d50958ab600cc06f93049f83)))) (q (q (ReplayFast.packedGroup 6 0x31dc73d845b1d4e040c9de82a50f4e0482338ce751c8e15a42b385651d1a19c474d464b8252049406e80df01b639aa039c5ad00c3194c754400780c201cc74c804b1d02391c003814f836e3a5a003c0611d42396c0398e9900963a040f38e47006205843df87c30f164a340a78e9f0c963a741ce80e506ce026c00380748c973a7c74081610f864a3472392111d360d7c667414f80963a047508e5b02c21f0c9468e751c8e00c400c801b0c9648440a78e9b0ad2159474686719d4e1e7473d464b86fa396c7508e8103ce39d416982d9042a12a425182d7078a3a74275839d08aa3a9414c82871945053e29d8e811d4205843e1928d0f7614bc0a792111d3619c4325927727671c2c7544671860e3a8425484a3094e45e4751851f0b6a1564338521187a239ec73580df2779333e9da816080e7396c750806105a60b6410a84a909460c54296839f078e333c0f38e811c8e00c49d9807305b20b5c1b2835906c63a7c74d8e9d10fa0f3c63b83d1038e48447518ea7056239ac74b8e8d043e0a8468b53b39c8e0b4c16b816d27660d941ac8e9f1d36159c9e08294a767391c0188073863620043c3809300e64ebe0298e7a999f128c2548315078e396c750839f0a5a018401882d305b208549df8e47275e3a5c9d98ca302da30dc0de81b11d3e3a342b493c1199e0c6c400878706ee0dfc74d8e9d00ae039403953c186a64a2a9d9ce75276604346678cd706ca0d6423b8e9f11023a6a9d7ce75062a128c2538ea508b24eba9dfc315009a01829dec05300e14eee29c87090b514ed63e1928d00b54ece086848919ad4ebe2208cd68ce319c43b052bf80a64afa9d6c46d055901869d78060a61b0c3c1f24189825204940c4406180c20b4c16c82150952049c2518129024a3a8472d8ea31d024ecc0f383c5078e0c340178155046a3a349d6821f1cd6062620680da80c30b4c16c82150952049c25181291d42396c9d78e8103ce4ecc1e283c7061a00bc0aa85091d1a4c340d4818902c23a6c3dd856100c2463c0c5812511d60f4c2068e6b017222b2986c1551d1a14442848935035e3a7c325930ca7673a040f3812702524ecc1ce839f1d3a3a64186802f02aa1424746833506f6391c0e881ad12694ebe72d8ea105a60b6410a84a9024e128c0948153245a4ed401783c71d3206a4187839f0a5a00fc74d896d01264ee418d88011c8e1e1c9d753b986b2391a9dac12702524ed29dbc5a507014ed60be81530a0e00ba9d9c127025225ac4b6802e831312a425193b303120cd29d9c37103a14ec61ac904ea75f015c03a53ad824e04a44ac8957005d3ef626582e51f794eae04c812ea753063c0ea53a78bae178c28f53a583be08da9d1c30d06220efa9d0c5e10baa147a9cfc6a10d5e147a9cec6c30d121bca9cdc50d0a021aea9ccc249031e0aa40ea82d50c9208d29cbc4b5270d4e5625a93872727478c26e5391896a4e1c9c7d1e309bd4e3624a80e90f331e64425538b801e0f929c4c40b25e54e1e049812ea70b0e241e34f49a26a3d241ac914ca7070d8c1b08f52a70344f479f836722814dfe2fe866aa6fb4a24148537b8a8e06029bcc6cf0e694dde0658621049e08da9bac7430d9e49e29b9c6cf066d4dc60328350a6df063c157536d8e9236a630f87369b0b1b841564d679b52361415d8d669b530b041598da8a6d7063c10c8234a6d315e43775357898e4d5a9b3c57303414d9625991b2a6c70574161858520ed4d86170872aa6bf018c0cf535d8b9a02640f6535ba3ce0f8a99ad335112d4d662c2910085131f7414440878722021a99fc54302f912de25b86990f6e227499f53578eae1caa9aac4bd0e294d4e33e843aa6a322148c9534fa0e6441c9a6c54302f54d2e3688734a693470c0985347874a126426c5345856e0a229a1c46d06a14cf62e591a501264cf29a0c7d90f6a04c299fc5cf097a1c5a7dac4bd1f694cf693681ee832306440175339882e4ce299dc7430c3e49d299cc62101960f8299bc6a90e514cd64158446a667066c15453318db21b7c997c5e50bb2147a996c6852325447e2c2829d030a0af48599303223d4cae34c8712911313644168888a653059c13982908ea70b9c3a9532783b20904065862d046d4c9627a82aea64309c498dc16705214c66129931582ce0732989c27105290e561ca8442a61f150497c477b85161dec417530b832a0aa27e4c4c70e510e867e483a08ea7131c3a9530983423fcc31483e2a60715bc0d053018c3e08d40318236a28b056c8a252df8866041296ec1ad21514b063db882e91171fcc44547538ea645a295ac5850c814ab68c4870ea41f13042df8714a39f059c8ba8719042145d60b38292a2e31a1414a516f80c600ba7d6c3f31f5945a62f4872aa2bb125c221515785aa08428a2c0890425449e24c83a4a20b1a448c950c99056110a84dc44d0955401e80383a2896f12dc04c810d0261414e2b481a0a00f206c3d94fe9a36632aa7e4c7e911353e962a3817a9eab1b04156488d831e08ca43ec53d02f51eae0bd81790a02004c0d147898b123d4a1dcc53b25bd03f602187bd0001000e7aa9313000603f41ed91571eaa0f4c8ae835d0771193e35d86b504e23f221dcd1050f1203f440190c90c9e0ee40018f5507b64ad48ab464f800603f43278f548f1303f40018f550f12193e02b864e8f13) (q (ReplayFast.packedGroup 6 0x4102567ce5300aa14ec01980e5022239c41f384a9094602241e280750efa40bc567833515e2004c0798006959f0dc482c8ec4912b394c01980e5022239c41b18c591d42200440187871d26015427dc1ad00e9054661b8ace8223394c05983e7095202240a88111007e08a603383de822302cc1f384a907c23abc0a8803301c201f4044818d022206a40e281c90f8e3a1c767877f2442403473b4111845201447208ec51cfa0c1c08841519d26054423ac1b11d5d0546749805101c201f404488951daa06343e3924102a106361f384a909460f141a9835d06ce0d8c7628ecf1d7614ec98b84eb0026001c847864d08ea4b4a0a8c07d00a23a4c73e815100661f1c3bf9311031a13ec3b281031ced4c4614f8eae912b087c2ad8894986f024c61b47fb8ff60c6a736c57106a1397e2548e4107b9395e26087149c9f3a7c1af8e9a9c83019c9884e3f9c8238fc06f80e11c9d38fe71f80e31cbd39067208e5701ca39b29dfc12502954ee617b814aa76b3a4c73e8ec51d5e3b2c2b0835d10ed1e9e29b802100460b5c25385630f4d488e092922298a7314c72852f18a6e16b2965c03f1cb64b2c73580df1c8d4b2e027806500c6391c74d8e8d1cf615840a88307006639d474b81030362017496587c89d6b0d6c1b08eb4a5870c3c1ee52af8daa0ab293bc73b0e5149861aa8eb895e32d1404c8af0959f2b6c04c8acea48b188411a521b85b204a409280db07b608d2908ca610a3d19c633885a8a32301d43bf91e925860c6a3c5c3790f15406629b82d3094616b42d8850b0e121c2c39485f49cb31564827409ba032026a726d191031519c616984a30ce1392e01b80331cb1192e1e78c5306ca0d7c3254c539c9a0d5c725487b90f60d941b38eb690f7393c1b08e4a90170264574479d8efe01c23c5c4550661192e1e78eb480b700cc02d43c98b724912039ce991d3a01b62a0807280c316e439b403f80c23a7c01f88551c8d00fe0308e9f007e14a403680311cb6001c1e483531c8e0d941b3835f1d323a7474d804b075e3a04198878b02c61f0c94692108793018474f803f0062396c0038e4700b60f2474b45298a4e14a474c804b1d010f26946885b0efe48848f4803107923a64293831d211610f474e879d0b1a192c3758ea68f3b153c2a98ea3079e3a6a325d21b1d4a1be475443c980963a048068e7480db00fc00385410a86013201fc12702521e7401785070252049c3ce802f061e3a6c03680611d3e001c1e48e9906ae391c02b85530a4e396c01f864b087a4abc18e464b80da018474f800707923a6409481270f3a00bc72386511cb6192c752880b10ab06f474b480b861e3a6c1ab8e47007e39d462984fc8f3b001c03683c91d32018474f8e5b05b20b4c0a9820f0f3a0d94723479d9d3e054c74081551d1a06bc0e88941126a024c04c88a908362512325ce9f07923a642938e5b007e0c3c74d864b0dca3a5c72381bd10f5192e32586b48ca3049c094851924c10f262a0837900e70ebc19a406d80c23a7c09381291d3a01b4017815302aa3a0474685290aaa06bc03986510b1621548c783c91c8d1e2e22a8e75050e3a92328c3671c8d01ce00380611d3e04a4093806d005e142428b82d305b2054c10781551d1a155474081af00e63a7409082d70c5e17dc75487191d4a19441a9835b0b064be474d83511cea0a6423a828713c5194674e8e9f02a63a040aa8e8d035e396c01e8e4701ca0ffe02a865100e901ce74e8e5b0952128c74c83c106c2424c31785f880db3a740308e9f1cb612a4251830d061e3a641e0836107360e0452340619cb6001c2548127094604a429b807302420184017830d061e3a6474d806d1d3a0f041cd8355148e391c07280570f1616941ff478b9cb60c3474c839b0a2a14dc16c82d30bf2083c754812512260c3474c830f1d360d5438585ab0352071c74682f3101501b6094812700e601840178121000e19541878e9b061a3a6428a853705b20b4c25182d706fe42249dd870b0e061ca47538e970bee083c03693b91d1a0aac15089ee80c301cc09080070a6e0b6416984a302a6145c10780610caa0dfc84485f70ce34eec3c5406185a60b640a9820f0a2e01cc00385371cb612a42518e9d0ce20f0403085f88ce3054c740803d02aa3a3416982d706fa39d497c84551d4a0a64143895b012619c449d81ab1d2d19c60aa8e8d03521e747234121824e04a497840739c8e04840d486711d32396c00384a924ee3a74072836300e60ddc74d80572762158c1ee53b18a6e0ffe1ff862f276616aa039ce47000e048493b81a90a6e01cc25485630ace0f7293bc1a90a6e19541bf85ad199f3a5c2b481b11d19314e400878700b5192e38c8ea8824319c474c80311cb60b64090854d0ac615a42b382351d36391c32593b08f7f0d4c1bb837f1d364c7c74e41218ce23a6401880070a6e396c73a81210c8616e43df835306ee0dfc74d8e9d205a391c026805701ca0e6c2fc807502e605a43bf8c5323d2043418c41219cea19c474c8031000e14dc72d8ea3199e391c9d990891d3a03941b1931f1d360ddc2d78121038e3a32844c5370caa0dfc2d44ccf809a19c6003853700963a04723814f06fa19c403093b30b511efe00c801b0a6e0b5c25387a78c8616e42d490890b591e760908e9b0ac20d74827478b8e161ca2090c0551102) (ReplayFast.packedGroup 6 0x1b1c74e83b51cc302b40f2925b0019397e0f280ae8f8f053c07b800702521f1c0c6c0310319397674d815500c6413c0938129006200e4017830d1d31063601c80371d323a041dd820d015d053e0a7818d1d35393e16b84a70d061c6439a418d807e013c96580f71d3e0d7c2a98ed70aa60d7c953818d1cb9392e293831a8f8f393c74d8e9f1d46153c827436d8dc211c20a7c7c7007e019c0a78065002603dc00383cf06da392c746436d86da01b2725cea31c9600fc02792cb03161f3c94680751c933a7c1b28e988317156c0c58ccf843e39aa0a7c03f00ca019c02780f7000e1f1c1e7814f1d463a647468e6b1d3e396c1b29094829f0db40a747c7807e019403380f71d1a39ac74f8e5b1cf63a740198367260e1f1c751877d231e4a6c7538c378e5e3aa242ad1f90e29053e1d78f0481ef001c07b8e47029e176642a8e9e829f06a425482d3094614dc0a78c37007e391c2ec85651c92019c0318ccf0b72190c93392f10dfe1bec39485f5080e0f7a667cea30352053c61b8e47007e39240338e9b0bb2333c2b2853706a6394638185ae999f15640d4814f186e391c72d8033007e013c965904a8bb3391c66785d89c933a340d88e968bb3053c0d48c37007e004c9758537004612a42ec92670b5e42241bb83dc8bb3054c29b82d7094e1c24341851f0bb212449784c37808e397a0a7ce47029e3a02401c4070b6103de07b80068f0b3a4c7248e771ca103de0d484a905a6128c16b80f71cc2150c2998201008e012c0bd83c1052a30dc72288030f0930de32b8c370e124a5a722ce7d1ca239140d98e488f0b12a407b8e61035214cc00987849cc303dc0d484a91c86200c7318e491cee39847284e6381ee06a472188030952398c7308e909cc703dc0d48e43100612a47388e619cc60ddc1ef4e439d06390c72281ab1c9115d607c83c085631b8415840f781fe03dc09284ef02960c0472a40f78cba06a474785430a660804023801302f606a4134821b04de0b4c16b82951d4239f407b888f0aea0c047594575837a39847378ed101be01f4028857506a60dcc94a8ec28aeb12a42ba83e49cfb39f47434ea186fe1c242d84e8f83523a4c1bf8e631d073a0c0db81b11cfd3a0e74781ad1d053a4e7388e919d5a06ec7414e71837a39c2743cead036a3a3a2bac1a905ae06f40d88e910aea479c03393ad06a13a1676183591d7139f60de81b11d2139de0dc81bd1c8539c672881b71d0939367268ec89cc7195c2b492f09cbf150c106817c9ca70ed49294e4da4c23b0a61bc6570a6e17e2578c2d3094617ec2fc853f0e51225609381290a2a145c017453384024cfa088c533050e4aea003cea1000e3b2c09280ff022121de04989568f7b1ef4806478b8a8a1e2a3e6c2d905a604a405480ad008e08421dcc0a7081a02ba088c4ef02960c0476c40bb88aa1aea003ceaf0f9a0c340038e63009222545678e931ca621dc1dc8e7100a2038c0888e87006e39f473b80bb00e12b3e093812902aa019c01747cd8f9a22561dc84a907ce0f7a3e6c1111d0e3aec29a87cd01ba394c1b188771cee03f4757487783520ee40888e8707ce12a40d68ea11d26019c3c247cd87ce128c25483bf1d760ee473881111d0e001c73182d905a608a492981e50422004c72980e306c6014423a81a9035a3a4c3c2c88f07c111d629a8045246a40a21dcc1111d0e001c73183e70252049475080f10452079423a80650772036c75d821b0456089c02285351daa3a4c2ad8e53035a0154726902888eb001c7318ea101e2044474383e707fe394c0318e93035a3b14729835d1cfa47d475743ff895204a409280db04560f721dcc0071cc6012418683e71d4203c411481111d0e049c094812500ca036c01781210456089c121823d1daa3a4c1dc8ecf035e18d44a742298952128c09480ad014e01241df4111800e398c1f384a9024e128c0948047022248b4114411182220f9c25483df000e398c02381291d4203c49584229877e08a4057411180ca394c02780071cc60f9c08883ff045307fc75041119ce2038c73e822902223a4c23a8ecf0aaa21dc757447583963a82114c1111d26001c731804706a608a40278e5306ba0d9c1b18ec51d9e3aec73e8065257239c473b80e3006a11d40d493bd01763aba23ac53d05a60b5c14a817e8453001c731804702a6049c094922d005e0c3c75d83551d8904461f384a90222018c11443ff808e12a42518129015e4b141df418d837a0002088c0071cc6011c0a983e70952049c094802f061e0f7c0038e630252011c1f384a30952049c91683bf01de494a003c3e701120444738818d08ea0ffc7498063000e07144014475831a394c1f384a9094602241e2835306c63c1475d43ff9ca611d40c68e5301ca044473883e70952128c04483c5024e04a41ff8ecf0f0a001c91681cb0f9a3aea3c2c055030601949da43ff9ca60394019805500ea1dfc8f4818d07ce12a42518089078a422c75d8f0509123dd20c6ce5300660394743818d1d9e0d9c0dd878507fe3a4a3c2c1111ce20224094812500c6001c11387849007089c031888f1cbd06360888e7101120634749880300c600fa0c6ce87112a3aec0c682d901120b4c10b8e53035a2b3a0c6c53b061a394c1f384a9094602241e282d7094e0d4c1ae818d066a13ac7629179002600642b38c7708aa))) (q (ReplayFast.packedGroup 6 0x12ac741c57108de0d4273fd1cd078139f61398e529cf71d2c39b4e77819204da73ad3731ce31d748fb4e6f89a221fa735c61f0e861cda734c27105c646848cb82909cc71ce499281369cc309348dd83029cbf1aa43934e5d8c3a1cda72dc2d5059e059c1084e53846a08dc03f916e9ca30b8c724d157052535fe171816722ae45d2667c4c1025d30de31486cd0e612b3e2f58214912b0e2420483c490bb0fcc074485b825e214e3db889d0e29069e03181a6909311ec6e047a78f4e0f823e8c4b509bd1f3e2f98e668f97188c28f47c788161e823dfc095025d1e9e92c806507b91b1e30f87328cab1b3497243b78e6e1cd430b92e487570eac1db84aa8ca314fc1e446358a86082c0be431d808a14d418e452989920e2497444fd8aca3942027c1270252013a23ac57126850eee20386b8876b1a9c394437b8e0616a2006c00d1c8d063629a818c86873ad476083571d6d063602283428317049c0948937127200ba07ec5eb015102ae032921a80f3008c92640738b720b4c2518e4f0e5e1f92036c4070be900361dd80f7000e062c74d807300da3a7403c80ab1d46003401f8c3706f50036003800d00f20eec0c58e9b00e601b4254884f1d3203f407783de81fb03dc00381290152029c1c981e5041a3a0429a83428157001c03c800d00da3a741dd818b1d3601cc02b80f70252156498f904f2492396c06e80e3100a213c0538e6b23d2488474c820d01563a0203cc033031a396a006c06d1d3a001c1dd818b1d3601cc00680f706fa3a6401c80790aca0dec090407980f200341be8e99007201b400383bb03163a6c03984a9076a03f41ee80210046001c29b80f705a6128c2dc86430e5e147c3f286770bea17dc752839303ca08342988e8106870c6c8eb902881fb00341da870300f20df474c803900da001c1dd818b1d3601cc02b80f70952194407e80750efa463c81783431d1a0f7c1dd80f70316001c74d807300da03f423a8ea30ab2397223ac129024a08c407780da81fb3a7474d80570952049406e80e31cd649641ee821b046203f474643b580da062c25483dd01ee062c74d8007077601cc0368e9d001a0df474c803906f60ed4753855d00f2413c09280dd01c639ac1189258876b0ed4753437b9d4e0dec0718e6b00c60ed674688491cf50dee9638ea680f300341be8e99007201b474e80070776062c74d807300ae14dc07b84a905b20b4c251803f2596396c1e08023004201d43df839b0efe1df475191e9231e16e42b18d7f0636147c9d8820f0a62071c7528e971d1a19dc03c8ea680db00341bf8007001a0eec0368e990072062c74d807300ae03dc1bd8393076a4b2c8c8437b800e062c0068655095213bc21280fb01ea00fc3d383e480db0dec036407386a60d641ae8072831713f41a9847500ca39ac18783bb159e3a3402a800d01ee001c3d38ea30316087c3e592850a524b2c42e8e5a8a530d4c1878acf02524bbc74c83631d3a19541da9019015e08340e644fd88ea0194735830f07762b3c7468055001a03dc00383770f4e3a8c84a818b1cb61f3c0c6928d260e01d474e80dd1ca511d618783bb159e3a3402a800d0ace03dc0038127025200fc0178895031a4bbc0a98e991d0214d423a80770efe47a491092b720520e4c72f44758a6e0d4c1b18e9d0caa0ed433885f4877700340038013007e012474c83bb06b20d8c74d8e9d0ace4ecc84443bb802600fc73a80471d02012474c803101ee3a5c9d780438086053e94787c281fb15843e840518a6a03f2021c53500850036003814f001a0d4c4278e48801b003474f404f82a6011c017400d829e13f4006804f000e3a6474e854110a5013e006814f01ee001c09480510026013c74e83b51ca602bc06e81e5041a11d2028c00d09fa0eec028800d09fa0c3c0a780f705b208d47468e9d1d460154294804703a20dcc1e88ccf188514a600383b501ee049c0948e53005e02bc06e815303ca11d623a8e8080a313f40a7800d00a20eee1e78e9c80a30c3c567804705b2014411b81d71c81014619d91fc801b053c27e86c7001a0124028804701ee3a0474c85291cea03f474b405181ee001c06e80e31d3239ac1ed8ea30a9e18d4848885723d248841dd8e610159003636384fd061e053c07b8007159e003473480510f8e216c03a47c7824e04a40278055005e054c73f4051829e1b1c0068e6909fa0c3c56780f702b60744731807500a21f1a734c007025203740538e6123ae0eea3e3c7c700e9398e003885b8efe47a41dd47c7824e04a40278055005e39a407788a8801b13f41878acf0d8e053c07b8129015e494c0f280dd0f8e00343e1928d00ea015402880ef1cd11f1e0038129015e083474046c7829e063400344fd829e001c36385b901ee001c0948e9b00ae154c3e3818d00ea1dfc94691e92442216c73083bb015e01242948e991cea162c934831d09fa18bc372843d1d4a41fc57843bb87260ed41dd8e9d203e3a62730c0f7000e0794106800d1d010636094818c8f8f015c003812901ba1f1c018803901520eec74c47c781ba03dc00381290f8e02a472980a707260eec74e81e5041a3a6480f8e8110021dc400647c781ba154c07b80471d0239840248e990a52154c95946c7829e001c3e380dd1d363a8c02b8e6300621b1a731c4a91ca60f72363c55301ee001c02385291d02) (q (ReplayFast.packedGroup 6 0x7a4a28c15b052d513e06c9388a89b05649d6544b8486076430f86c7260e15cc8e454499902424463c5447833a4722a22c0dd279d510e044885aa86303740a58e8d2861510644d87b50f7d4f769ee8d58a333461c3cb82e309823a8c66791930e2a0b540448685233150fe0ee82daa86f0b8c0ba86ab052550c6a1b9431287550f661191a7174550ee9ed82ed27b950e62bc81d4a867172c0f55431a5764fb413882e3055250cc2b79430a7d74fac6ac51998b7e4662a1bc61d286d4ec60ba93b0a86f0374386827f276a4aeca1b93ed04e236141548887026e02cc1768c9524e213048c093ff07ce1172a1bd2bb28664872a1ac74324e950ce17182710e721b7ca18d31b216d50be8278c94a85b413c65c542b826e4f9606a93e4a8530bd45c54e87a7120e2406a8e86a84f49347385425998e508e8258de890d7035c4355421824e09cc8cf541f89825064096541d84ea19dc76253c781a64f1aa0dc173052d4fbe8629051053e446a9aac16703a546467e9935f2145148e9da8523092237ac9aa8cc6a0ff056c1484523a76a41fc8c8852304e24fbc696861d0e721b7c85b930985ea2fba85bc2a914534f840d14523a76a28ac517907f0822187429185a10e8649e461b86670d924cba291d19118d637ac431852317dd218e1798d9e8ba74d7c98445239b3e0af430e81e50c5e28b451487371d1a4f8c6968185214642dc32d8661216a42cc29185b50a9e181c434886325b6174c34387bf2833470c8c9541783da501e3eb87b2a76b4f3c83f93b5280e4aeaa0ac0b3026d4fe6a0a93f91905505616282b91b6d504e3df8daaa8231efc69f52a388324a8aa07c17324a9503699793f10a3d502e10b865b041d501ea0393eca8131e9c7dd5407892209c41548137055a018c36f81a30b4a3b3c9fe940105da12246a49405a09e500e8e19104a8030bb464a53ff85da34fa9fec2ed1ab54fee35a8294a7f30aec62e53f785aa08d29fac4c906414fce3f582f8a7e3166433553ef84e2187c12181d9233e4724251800d2596055439c85bf0f9a104430d93a3237648d29dad07f279e12443ae93b50e6d4fb617682ef17714ed695d93e90eba1b649ed93ed04d60bb464a92710b96441c1a985fb239614842a183230a6e4ed29f6c271277e0b8c8df82db03ba39a42b590dd27da0bb44d58d5b0a3e0b1429c905918954fb61718294a7d702e461153e98eba1cd29f3c4c923594f96067802ea7c7217c9f0c063026d4f7e0b38296a7bb412c64a53db85da35629ebd3d727b30b5475153d7a45a08529eac2711d454f4e3818734a333466414b53d19c72412c67a53cf9d1a052a9e6c1550a3d4f2e16a82d105b243ca9e4c2d505a20a4a9e3c0cd005d4c36188930ca78b0b541688294a78709d434153c192e225d428f53b5a0e6437487391011d8201140dc92e295232a4454a851ea767172c66d53b18d560a5a9d7c38f0b794eb6139802ea75718943158125235a4d5e171919f237e09d428f48538982214c8275355a09e1edc44e91050912376299fc4bd0b9e1c54995c89b0f6a3a92992c685053148d636f9234a63f0e241ee8349068e12ac39c93178cfa1b8a988c0890f2e333a983c235258a08da978c38b071a078a977c5710dc54ba639c84ab0ae219f423786e2a5cb128c254822907894a0636f86d921e746fc94082da9f0f0bbc1758bde9e4743cc79180e51f0d4b1e0239264a5770bb495d52c580c606923d7c7af05f14b0e30e93310e714aee1758d1ca56f09d416d52b38f7e382a958cd5b01723092282c5050a021b8a76cced905314a9e16d91bf03ba147a952c31125854a6e3df8c78a52f05d4109528f811203b2190c321077d4a1604181e2a48318ac28f507f9b2635dc2488d9120fe4a1490d8d77241e22743f982f9058a4a5462a85a50492075291ac6d90a3d41fe6c984911b224a3c6bb921b246a32a49388d870832490462a82c520fd48d630f824323924a5417c87eb0f2e461c8828d890f7e48d294ac2c5057635ac0c78c54a51f1244942c75d1aee47dc90d526983ba1f8a930c4070785496e3688e630da24dba926c6d1066d41fe83f82f8a483187c2d282490cd548d66c3841906420f0c916c089199d486e1768d0aa3fb1e5c3df51f5880e3eea8e6c4070f4146ee31287e2a32f396c14851918b4a3b3a8bac271055145be2e483f32312424284ac2711d39424e25283bea12317249aa507f8fd61e5c827506781121e8282cc16f03ad35fe12a8d7ea09f13049c3504ba34a410626091c3270d406628f86d3033a0aaa76cc2d5042d3b5e2e591069dab056c0f746d38d961b4c28f4ed1812e07b2309c6130c32147a767c25510f7059c0eb461b85c6090c0ba81d90421185630a861b0a3d157e1b3855e8c97192c43d421d83620872765c361212539fe02c90949c9b0e2473f4343868639321bac05706e93b2601a93bc9d8b0b8c8ba4ec380ce4a9262cc03d18b10e1e18483868ed30c243b44ead847a3ab272fc2e51cbd225626288949d83011495b4ebb89724caa75cc04b25893ad61709356910f019c4434eaf8096419a3c7c7370f1e1cd2756c62b03264722753c4b107de137a752c4bf275513ce27984249d47461c8b891929d430b9435882949d3b063c1544e93894a1162748c38908120f82747c4bb270d1efe25f87be9d1b036409b4e8787ba) (ReplayFast.packedGroup 6 0x39a48be930326ce533c39954c59dee3f9c0de8fe0a8df51bc7ca517da2ea45f2a43c185217545f6a62917d2892148c12c8e69294e533ca6482f11ab2356c15e85852176448c2d894d30a7244ac2448691290d534e2d5903f0aca1ccaa01d403233953463009468a99f0c0429154cd87f2532e2c1863ea993530468e54c3887612aa8bec52306021daca61876b05e245f2a63c6010e6d530e4d389ab298545f650089fd2985039e667917d01cd531673494b8a9874ec43e5cc370f961cdaa60c2f517bd52e662582f118b9512609d8522a5374a6c8e1944894534f9413982da8a474874734852304e228a415445239cd252e4a518e6918d634b46cf80dd04da0614291531fa1763c5c0db905e8a47528c5158a2f294e09fc06e85231b8601bc78882bd1bd61d0c98f5441898216fc2f587172882373a514c2ad0ae628a2a5cd35f026d50dea1b86d29cd30374128814b29720374092825504a239a49f154bf84e21b4415554b9a2ea528c12894b79a5a52c61788d9ea94f529c5508a9d296252dca5c94b5033652f606e91a1284204a400692cb005e16fc05287cca96b52d461354bb9d2e3f4c80782daa97345d4a5854b7a94e309ca518ded047e52d617a8d5ca96705d472854b1a94e52be61394ad85e636e2a55d30326ce1ccaa54d2350559529ea51813b1bd952963828296a9470bdc04154a18b7e19028ffc24303b247fa30dc5e50c3550d630e9434a93f1b84a4a549d897a0e7438a549b9e1a06bc7a954998e863972992d325232551b6a368db8a92f1b8439c54958c3a1ce2a49c23b038a08da8ffc62123fd5246354948f85ca4c4aa46c5e90e9e397aa45c797025952262eb87e2a9073ae414b546f81be3cc2a18c16704aa084a041c08328de50c4a40c73b23ed50c6041946b286251d61758db88c4b18ac3129356a8df020c95d946b84e24f1aa33c2e505294f6e39d934aa78f1b441564061852e150c03085f88d571aac9d5c16f052d4c7e9d883b69da317ac10943b78e6e18441db4e1387120f1c8e6845e8e370fcc70945bd880e4c7a270c38f0c4616f2112cfe126be42ea041c22504e251d40418e7105ca03740a5822d824a0aa416d822d026d020e11294751da2138406e808289c351d41128ed109c2037438d814aa5d3356417a8c228e370b9413882a90e6e04dc98d84f489c3037438d8083829609c475082e5024a0b6c09b80830166078c2dd80dd27b60bb46a48c95097646041f383f31a7e13343d084e10092029a38dc0dd0e36052a83fcd5b05ea30927edd42918951c6e1728271024a0aa48df82db055a15cc0ee90b71d8a1c6c8d6939e9da350c4a394533a35a1f92112d475257614cc8fb875d044a520c1728ed11fb63a841758cb92916024c3d987d720fe07a2906c16d0521477604981e89da33b44a0982bb28cd3b463d987d705d636ac65c85cd1da13f6e13982d702b24fe42668fdb0e3218b41c491ad25d20f9414d886a9fb71334139827505ae0b540ac82e50e5a46ec3588337071246b4255939f0dba10ea76ac5bf0e3207ac0ad8292844b0be43f587970eba03749df94891daa089490693ab235a0b948df82d504ea3f7c7ed85db23b93f6e16a82e51fb61cb2906d1ad05f21fac3cb82e5237e48349d5cea105d6522a906c2e505aa09d47ef93070c4a147c9cf85ed0e593f7e315920d046908963ae82f90fd61e5c76a82e501ba09bc1128fdf0e320a5276ac79729121efc3ea82e528de336c35880931da93f7e17c87eb0f2e522417280dd277e46fc11287190bb617b414b827304ea0b549df816d038a052c8d6851f278e18ac11d4225a9120b9406e93bf1fbe0b6c1129211826e052a7efc2e50e5a4efc16a8fdb851a46ec17291bf235a4e7c31581930e7215940e94533a8ea4aec29991f68fbf1b0419b45338eba076417180dd0a661f7c9fc8ead235e473c72d815904ea17cc2ee87190bde147ca0d802901511f7ea10875d03b20b8ca1880dd05f23a5c3f5814b233e46fc3cb82750f7e1f7c7ef8fdb1d5a396c2f985dd0bde48427efc2e3237e508435884cb28360a5c8d693c702ea4eac8fd4533a8421d740ec82e32862037411e93f905f21fac3cb87bf277e467c8df87df1fb61ac4265941b052e14cc3964fdb85f21fac3cb81d905c63f6ca338e2518b617cc25d828d025e022410b4fdb85f21fac3cb87bf0fda1dd43f787d303b20374a358c7914c24acc2c284bb025e04b40448fdf1fb6052a7efc2e329013f6e0ad8173051a3dd40e193c701be3f7c2208fdaa8d707641718c5b0be61a1414691bb042e022409784bb18fa29dc2c2939f0de218aca3447df85c6079470b87df18b61ac41468e2328d6085aa45ccb91d1e36baa44c4cd099651ba76ac72d052e16fc76a54879a9206146d75485812a45faa41cdb5057638e2a40c21728ff1c6414b547d85c6085ca3dc2d50521181e30387baa8f34b641e154759cba50c4a3a873d1d1a51de1778c26a8eb50c439e947385da3572a38c73d23ed51be95987bf1d1e336a433c5e71ccd181e4338606a8db32140c28d5ca8d7022425d812ea8d31b0439c5067999e17ac20584c920cd519e3df8e18a8cb312c05c8b8aa8c72e8ca30d04b1845517e8258db4a8bb0d1c1f14e7d85aa39f2a27c621289d516e22f9459893e12941e346698b4619a2a2bd3a5005d515613992dea8a7))))) (q (q (q (ReplayFast.packedGroup 6 0x32e2a9ec2dd2a1554eea278dcea2e30b748b89418aa730bcca315537808e0a5aa4dd49b19ed54d6a0c8c84aa6708dc119856f034949de17286a924ed3bc6049809519b503860708ef101be038c7c15531899a399c2ed94d69d0f3a1c39c552f8f2e4e1aa96c4370955549e52e8a61005d046ea90811b0521548614885470529514e30e838908161e9a38bc1ed24da1c5a978c0970b9e07ba2ded2f105b50186a2982e50b7a0184a93829505da5482a95c4cd2a55549e0309526aa57179c3964061a8a61d0429194f928a60b942de87270e521334030552586023e12959c093282e4acaa51c5432395514ea519452a5cf102c97355038e8e4d2aa29c5bd0a46540c6f68cc7209e024c3d987d728a5548613894b0aa07148ca7c93dd02765412a30c2f528c14f769ee8d5c8b7b540ca90952b2a4a020c6968de92612020c0498d2d0d62376474787b30fae07b42e68dcf099a1eb43ed84bb145628bc3548125282a46041fc86331b860884a7885bd030645d2a95d5212a531cf472e5527810634b2a92c5230106331aa90d5032a41548e92c801324c954863428523010637b4a0c8cc6aa3f0e64760551d89920efaa8cc5830c81540e09d95032a320bd448e89212a2d546e2df8e66a5673a3c9595519934e26aca8bc74129e21cdaa8acba305ea3252a89c2711b091f163e28076aa2314e40eb550f85ea2e8aa86c2dd04be542aa0cd419209d542e3a58302aa13060c0e6466f8b4619baa83d40703d1540e09d9502a8bf517c65c5191830a0af48c84fd58f6e3f52a81c52329f21a14a81950585ea518ea318c26aa073574a0c942e9e274a1416d4f11812633da77ecf111dfa06e478954898c225222a6cd4d922e9540613494f98e963972a46cd5d192a50bc8cbc09322fb1ecc3eb81ee8e43158c8be4523a91a059c14b80dd232e052c09280830a4628ac17194f90bba1c6439094d6a9f352340b382e30522465c041948d04e2396c6cf823d05e234b2a78c62329e153ce92c801324a94b76a79906925ba3c82a79d4f9036a06ec82a53e1824a0aa48cf93e0a91b52348cb9444a91b465c041948d145628bc06e814b277e5404a0d94f304e650aaa80d1970106148c06e948d04da28ac517873d0e6a1cdc2b58611273d52368cb9445291953fe16a828d0421535e39a87370ad614caa46d1970a4603740418c6b1a5a535c8ba8d9f030a428c15e8deb0d52523462d8de91b9e0fcc85394fd89221092a63d47f0421465e29194c705c60944181816728fe059c1719196a9f73c9c85781ad20e553e677f81af1e1d531e29182e3298e08fca7bc741060553d62c28e9ea9e70b8c16d81f10521531e09d8fdb0a461d04a7794c729e6247449094e517bd53ce291874129de531c17a89a713563474a72c7370e6a188c91a54c78a461d04a7782e3060609641798bb91846531ca7294d3223e3092a78c629273d53be17186af0bde1c9aa76c5690b5553963548e5f29c3080414b54bd8eaa0c0a2eccccf0bb2504aa53c5eb2887102c3364acfa65e4ebc28f45d981122b3a11dc62d0475148e2ec921d1d1a148a2ecc523294e176411f94428bb3148c171823f06061d2ca72852329da06740cd94e1047e0554a53862d234252f47d792cb0a0e253405980890b56176407354eda9ca148c11f81d929d718b419b94e98ae64c1aa70c2e329c2148a962d2c5026d539e1ab8f40a9cb148c11f94e38c5a4722a70c23f29bb1d1c181485b8982216aa60c1851e1d526ea0c8cce9fab227438b4f5b9cba320207ec0fd041d148e29194a301ba3d6ca4d94d71faa065c0a582e304e20494a1f8ec502ce528c5158a2f03ae53041564fd59eb603740a594a31eb6148ca4d94d702ce3f52a6bc0dd29ae052c9f0d3e104e25366a6c81a2a9af34b463581a126be15a47eb80b9026e2fbaa4dd4a31eb6526c8ba8d9ea937148c98a94a31eb631ac69681850a46526c29190aea937528c635818521460af46f59015054642b4a518c6b21461bfca14d0a9037a3c3a7adc523294e510c7ad4fd583ae15a49f0920a9eb7526c29194a7027650a2778cef11eb603947ea543789420f92a14ce4105c60c0ca148271055a15cc0d180631fb650dc3a587470e5e35646ad858522de531469f543785c60c0ca148271055a3f6c2b981a300c6008c7208155286e5374a6b85ab29bf197c32483e2a9af0b8ca6b54dd9fae02e483f872f0e964faca62858522de30227ebcef11fae3f4aa1bc27105c650dc37f943f1fb6536e2ec8e46a8533904981936726be50a43a38d5b1896347415e90db0d8a4e2c6a854d98ae60ab2070cef11dbe038478f54cf8d6a0a4aa62c38907c93f5e0de8fd6a98319dc29c851ea887059c171829109820b5472d91af0b7e510a2c8c5910a3d526e8ba94498276512468e82f31771512609d942985e2530281fd03f0b5645f62b287389deb3efc92c82149de7061415e90a29cd30d1c1ee46fba9363c5a291ce690a4609648be8155299e09c4a14944906020ab42b981a30046018c37d4eef9dde3bcc0dc8ef48df709c417194c50df616aca6bc1750a720a4a37dd4c504e20b8ca1b86fb287e0a4c0ff94d71ce5531613882e329b250fca1b94c505b64fac95881f10b0a3d4c89181b7213150de1389436a9b31e140ff94c529af395406f8e64a853312ca1483010e6e535627a8136a99f) (q (ReplayFast.packedGroup 6 0x31541818fdb03b2542c3a3929b190646d444d87b5199e022496591bd05b617c42ef82790c4e511c28f4fd7833608ca073d03f00c253a4aa682ff0602039c6c98fd72a720b0c3a38e3c9faf38ec0308d9305ee47bc71e82c30b0a434c7eb853724ce53b48e44fd783b246f4374c211008e14f40bf469d8d3a494231bc0a5013e00bc2a4c27725bd039eaa6830129d2018407382250e8e4f44161869321b23e94830815d19e61614a5690d281cf553418082ff29d240fc0cf81d90e8e55d403086e901ce13040ec80f70e2a46fc16d889b04f21ed46678089237a083c2a1817f0036189c11a92e1066d039e2ec87910982076403085bf237a08440448047199e05fc3db853d0a9222748d990fd01ce03a403783e70c6e18cc7eb8e0307020f6c87d50fd81663a7e31691fa8dd327744ec8d910b0a45bc6c386e90bbe17c491a83368dd30764aac91bd042202940bf853d21a63a7c87e82db0dd209dc87f872f1ca555d60308d8f1c720b0cab0d1b50d26225c44d87dd0f6a333c04491c4aab73e2c35f9072aa9b47dc81f54e9a07e521e3a591f6a07f04eca5a819f29f240fc1809561290e53a497483012ac2018439a86d920fe1a4c2c2912b2ada448aa82c7b7113a46cc83f54e986024d2aa43c2c3269641fa81fc13b29f240fca5a9505192a521c2e58d58a07f53e40cf82f700c2037416f8303207e364c6ae8e3b184e02e48f78e3d058616147e990d30e4216ac29e853704220b5480782a8a07f0b7c18194f900c2558481f874705ea308c612858529730b0c34990d321b252b629c85ab0a1a1ada81fd4f92ac20b7c18187471ab60b0c81f54438a7a084aa16c5bf07853f2e0db8fcaa3bb1edc44e91b4a32f05748ee4e618bd64b9a0cfd19718ba55dc8cb8c8500c231540cf82d105be0bfc17d8c3b2972024c7308c810b963f54a16828705063fda8cbd19701ba052c746954ca32f067c03082df05f655d40cf82fb05fe0b7caa694ad29d232e40ae9197285a16fc2e78dab0c42510aa74c19f05fe0becaad94ac9cc31b1c30f94e91cc152b603094ad1ad55536aa69562aaf7467483e9579850e464aaa6c19f00c20b7c17d954d2aeb364c6dc82b52a71556e15a90dcaa9b067c16f82fb05fe43740308e5d0276556c8cb419f833e5534aba557785d631aaaa6d5771d1a2e2aa9acc8500c23154a9a954d0d261d64641557785e63172abac19f297155ce25d810d025955ae3cb91872ad555c6044942fa82a03a20cfc19f288a50ba8e0ccc729c637aa2ecc4c10f2e461c8e0419fa85e067c03083010bb2364c6dc82b5299254e66c98cf71e2205747c086bf20c117660cf8301285e54e42ec94c928bd17660308d6b0eb236dc34991b52832226c65c87b503b21762a9cc19f060250bc09d874b2a7253260ec94c8aadf1efc8e19090aad7413c8da8cf4a9c71a4ca0c54c9a9d6538aa56c13b05e62f328e0cccf23821c52a17d563285e52b409d8c26a85f50bc09d819f29920c043a595610e8e40fc0c290a32ad34d9c9818738a07f356c6ac86930b0a43648698539207d558603086bca99304ecab094c8aacf0b0c6db556180c2556e15a86bc833f067c642955b288a553c181823f2a9a30eaaadc19f2971523639b822b026d067e8fb819ea85b024c8be904e844b0184112519780c235ac6da8cb9285a172c0ae9196844b32a48258d8e833f08940cf9566a90f0184a438d0a833f0894ab08185044a0184aaf90bb2abe06840cf85690a02004c0bf907d1e624b260dd91228097012c9644225844a55a2a43cc9502ba5232112c225285f04eca6442898f2e461c8ce828523250896144942f044a1a6434994ab290e35242458d5a844b04ec112546d802e09f2112c0611a1606145e680b904490a26144912b285f018415a813b0d7b342c17a8bcc851347dcaad868500c20374a5c942f04ca557c35e90a328da559c03081850512342aa17d55b01ba0c0c72e826885133254a17815d05121ec2aadc0dd2ab6052c746956aaadb14e435b556baab6558aab4cd5d05e236e2ab1d5632acf4aec6cf556581120f0aab1c2f12ac34aec69646bd8342143428086bd09161adaaafd55f1ad60afc6cf555f856a0ae46bb555d857e4372aadd44923a308fc181428ba3a20a2a7eac4c11faa333aaacc2150422011c97e5547804e00640544083808e0a42030c0dd00c2551c0a5406180c2020caabc74123ed5556014801b014d47362668389239a4be48ea555385ca1ac4265872caaa31d54172954f849a0c0a749c4c91d260f1aaa6d04b1901552e29c86b50a1a16aaaa4d04b19d5020e04195479d1a0182aa1c1b31e2d020e06e814b00c2020caa0c30123ed54f62e78e16aa7714f429c8296a6b74d6c11c45138a26142c37154638a7e17da920c5730dc545c60ab81550469148e0dd8f1883230a44a90817c810f21ac11980870321020e8b8852301ba020c6638ded209e1edc44e80610296412c7da953b1bd145c6920827105ba0c0c8b8872f055945c603082dd248245c4550946305b22a8413895212a85518e1388235033654f28b8d24104e245c4aa052418276518a313c62724815516a9b9264aa7b0b7416d92cb009e0a42a31c5232a7a518ca56852305e6517aaa0c52300c2550484a82dd04e225d4148952102fa011c9659543a5020cdaaa0c13b0a4654f4a31953f85e6) (ReplayFast.packedGroup 6 0x4948df93e70a0e17c4a3046bd824a08b412a808726961af4388cd5d05da37b235ec06123861af434991b511361ed4667919d01121c44756c7bf28220bb46e74711ab1a44ac16082811bd2376485084890396370c2c1916c8d7b356c1768dea810f1af4aab822d0d7a3d6c7ed944900c2517ca2482df047e542ca6e81d9010e52bc7568693236a226c3da9413199e022415b87109d5b38e4ab78e18810f51940438e3d056e36e2043c5b31d5a0764030943d11361ed46678089259646f410791bf05b6177c0b4957d010e147aa1ed1b528795196a5781d92ac250f2a24c62d2b053d6e11686bd03b208fc90046bd845a0b7c35e87410f9e04ec8e28c7928ca12fc04a812f0f661e5442e8f5aa38b0b7c1288302a07f1774a6b46bd827640fc35e94488e23471410a87dd0b7e225c38854b5824a563488552e98d2a389a83fc5bf04251af6030813b0d7a08b409d907f296a0b7c12883030e96537403091c325d255bcac38ccf233a02241428281259646fca82958903ba0b54965958d20de05ac9f386d90559541616f825101124b2c8df8215041e0b6c0b582792a0a562660482f51a7d54162ef93e7a9764f9c53b54bb8a3e48d43148738a0ff04ec116825105be0374ac482d520fe357461380b929760aa283fc2d905be0944a6e83030e964ba42609505025e0224ab7806120fe356c69f86932b1a436283fc08900c241fc34990d92b1a0bd4604558d8bfe0e2426484ab202e113c35b853f078d5626116813b2b1252d2ac5c1830c020882ac4c25105be537412882df00c23a5c16d82792b0e333c044820f02d61adc86c869320fd561e3db889d236a41faa54c1dd05aa05aca5454e9814a083a340c681086e09f2a4dd49b1aee53a46b5549bab0e53a4a4d55879bd60adc6cf558584f20aaaa20d4411bd9560e11e818f239156068e18dd8887310e40824087810e55fe13d82daaafb1464016827ca1fb009400b80a88cf719ec87e4123855e0ab40ca82d50c6e085208fc6850de500260918009023d55de8df9508aaeb1e5cab955359bda54d48e1d57323863aeaa30d461042d55ae6f48dcf2a9b02543df83f328ea1ecaa9cc16903ad54d62458dd8aa2b054c0aa81ceaa1f0f4c09b43b589960ed2145c10d0515542609284cd071212ac8d68c5b0be610cc22791d528c30294a15463384ee0ab2116c0dd045a18ccaab9460a9d30acc15d8d90a9370b046db54758f2a50baa11c0e928461e42a36c65528771334a1d546182963a34319545f979a511e1798d6aa87b30941798db6923b16fc9b04633923a3254319950e923b18cc06e891d029550ee2f686a50e494a662668e670e52176c2f69298923b08b448e87551cb950963aa92b385c20c0a846c197055d247648e8d591356269c3198bb9012608b4170874105e6347484681ed0fb21ed4a088e670bda539248ec633045a0b843a087370e6a18a431192b305ea24744908c230fca12b4266918107e63022959c0b927d6247449087e5099a132c60485cd256518ce09d8633192a0bb466347c7899a179c3e346a78d4e1c92319c6332a5208b2a11c7970faa04ac14081e88c6704ec319806127f918ce09d80dd04d608b43198d2d280e024c09280dd1f0202b4266813724ca011c8308ff707120a1c08684ab21b211346a4540785820acc6ad93db1a3918ce049813b01ba09ac11682ed18d637a4a038137016618cc747812b1bb20a040f487d90ef203a41fc84891b8518ce04987ad0f661f6c3ca87d701d207a40f6863302b654241105407824a3e0405684cd026e499402390611fee0e24143810d095643642268dd8a7fb486c6bb53f38aca0aba9eec1ed24a3501c75250fd89961aea846c5bf0b9a399c69f422d845a03740a5908d045a43f4a578c2705ea3574122818f27e618b411a50ffa7e62232846c22d21fe2e8ca9f822d01ba4ee487f90fd24a2331c122818f12e225d40308ca9211a33d434991b52936226c0448ef10f6a4b2cab993dd19c54fde9b78e9d0e5e4fda9eec4c9031e0cdc316838909561b7c36c8235047210cc9e5886b065205c4026508d8e8e1b448465251a1fe08b4a8a50ff845a43fc8e0c0dd277143fe11691c121fe53e4431c86317dd43fea11904f0f6e227492891fb21fe47da928d46127b94706116806124a253e46bb943523814fce16a8e9ca4a3509482787b7113a540c87f925123ee4f7294ac7470e69494682787b30fae024c17a943c845b43f409d822d1bda4944a3a8ded05da4e646ae5251845a04ec6f680611b2643f406e92511c7a1d741609294a7a319fca3652958e6e43741158136a4a351d436882ed26de3572116c13b21fa494403082e929324f446bb8ca91b22413c3cb82ed0fd6342c17c8249252a0aec30f822d1ad54f469e8949927e6470416082b31b6d4fce9e8949923820b049fe9399a73236a29e8d49927a2331cab593f2845b4fdc11653d1a09e1e5c3f582f923814a6e13b8e9ca4a304ec92890fc845708ac1355251844a130492891c127a20b048d9919b05f25092928d251284a0baca2f52518da24dbca1d9424a1ff43fc11251fb8e8e47da8b7c10702161dba87fc74b236a4f42731c6d11cc543f606e90fd207e052a87ec13b18d63a3487dc2ed189540fe0738fdb833e321481f8c3b2a6a47dc7ed503f827640fc11f8fdaa07f0b7c4a6894b00c2))) (q (ReplayFast.packedGroup 6 0x6a403091ab26c21c9c265854724ae1cd2299c0dd1fea14cc0a546bd857e0b0c6f545338e6a3fd40738087035246ac11f822500c23f2c29981a929563c4439b860121663f3c15a95668a67039c11f808703523f2ca55822505be46ac788870d1fea018406e916d0e6e18042b586230a66128c8598fdd0e4e17bc0fa82db0d7a481a7eec4cb010e01843428fdd230a0ad417a8d1c9fbb021c0d494ab00c23fc48008fdca16706a46c78d6b1b22447c6855001821a0bd46a44fdd979a0a2c6094fcb810e06a407391ab0dbe08947fa823f0f9e3c447ee80dd200201847e58fce8a674d8429985bf01ee46fa7e7cfcf27d64ac42c290771e5742cc0d68f2aa0031b7c36c87cf05be45b4a7987370c46400410b85ef237a01e603c802901b5400616a82a88a67390c2994fdd810e06a403080dd03460074009806301523f747e5ceef25620b0c5e680b91a153bbe77781bd1f953f767e393eb256216147c880df1e553f1e7e38fdd03763bba7fac0870352037409d948d04d93fc67fa9001035e3fc27e7cfcf1f8e06bc7ee5411803605fa112c0dd010e06a4112940784da52340a5422581ce0b7c04381a900c246ac9a586a5044a08040f8817f26c21c9c00b84a30d364cf613e82da844b1cd407382df010e06a48d586a5047e04ec9a594ab0d92390c8df82250f951a962f786a50e4d089649082f51355039e043822500c2039caaf80dd035209bc86e4ef1835a3c62073c22501ba052c39a86df26961cdc11280870352039c7788fad059e42dc1548231026d3eb609291bf2a613bc606e8087035209bc0308ef1015a3e04ab582c5057e3642788c2e129a614e429b8726844b039c170830301ba021c0d491f704d1039e07380dd280e09bc0308087044a38ec67b8f111b2508960738061010e0374a03826f044a331caae8ca8844b501c0cf80e700c2021c06e940704de4d2c112933d21ba3eb46f454078352021a9f3c16d03994f1e33f827c81cf021c0d480e6a76b132c39553b382ba31aa99ec15d26794d3e16f8302a6633e949a686bf1d5e3a4a788c15d269e556c2e58f109b131a446c4530b9c9a17da900cfa5269a1c9a8d5c0e7010d0ed617083b49f5b363c1608e3880d30d3c034422d8ae2410a091c1231c3633dc2e68e3a8247048c2e493b2824754f46794087810e08b4635812305de2e2a3e7c2e70f9d048e7468122845b021c06e814b045a048c0ec823d24013d6e0b494e88f5b46fc1738a9c8d7b2a84abe863785ce0b6a091c0870246082687d8c6a839f0f4c3d04123810e0374091814a830755e48ce4123810e01849fe8087039e08b409182e7059e1af410492bb010e073c3a1822d02460b9c12a8ded1bd646ac8e186931b9e3764a2084c90305082698582a9055a055431b874304aa51cc3d687eb05da082417c47ad89821e5c8c387bf199e46cc72b80891c322a6c2df821302d644aa31bc255145e37b47ad9331238644ac6ec816b0c6e084a35ec123010e073c11682e70eba1af495d95350eb91af616793c6839f08b409182e7010e018406e86bd039e35dc6c993b51cba01846c087371b1e0fe4a8790f88e2305ac10941cf845a021c09186bd039e504c95d42098582356a0e7c7370c02073c6e78e5d05ce37b47d68de8839f0b9c9f393e305ce37b4696873500c2073c6f58693296a1c4491641cf945628bc36481cf041217c43e542098d9228ac517821302d61f2a0e7c209039e16743e546bd810e01849fe86bd25761eb235ec22d02460b9c35e47ad824608b417380871a5a1af4a584183824a102c30e866b0b4a3a1a091c08701ba052c3d680610246486c0c182ed2822501c3d7418385da504469f8d5d0f6e22740c1943d0e8655bc6ac543da6964aea0c1cd5d236a356a091c7ad00c2486c3d692bb024a46fc3d68183045a0bb44d5943d280e0be43f58797024655cc6a4543d85da26ac6ae91c31a9250f436086d11ab60b043499350a87b04948df8739055e0ab40ca82d504f218dc10a85f10791504e9a582ed1ab60b0486e47ad810e03740a580870f5a3d6a8d5c0611aee1efc3db889d2ade46d46f487431bd53d6e0308d771b9e1efc3db889d2ad639743a18deb236a1fd23d6c08701ba052c0438183045a52dca098a2b145e01846bb8d2d18b61a140918dd92ae6043425d87ad0f621f6c4158f5b23561b846f0412398b617cc3e786ad2256048aa09c0611aee37b49f391c31bb2122c6f684c1145628bc3ae8deb0bd646cc44d87b5199e022410994a904294f9e6f680611aee1cd49a586d91bd61a4c88586b702d654420c1c08701ba060c0a5428b851655ca8b6c0270042036a7edd4bb0c461ce22bdc6050af618fa0c1c08700c24ff40c1822d1fb60bb4a0382f90fd61e5cab9941122da35228dec5dd0bde48d27adc13701663d6a81fc125237e40fc3954fdb810e34b4a588087045a09546968125237e060cab5916d1bb23f6cab9516d824a55da895c72f24d248d27edc1370166316c34287ad0f621f6c41595091bb2043425d91ab1bc21b847adc7392b160aba0c1c08701ba060c0a54ead8da21ce20c1c183010e558a388c7b7113a0bb48da8dea8307021c03093fd010e1c441168255010e1af43ae86d10e7218048e18137055e0ab40598183038a0b5413b82790c463d6c75687ad0f6e1f6c44e82211cae35642e48d3e9eb7) (q (ReplayFast.packedGroup 6 0xa5c0d490f10d0a2144290804300b6000424a883f108220c48c392fd0e262daa000c07701ce01447718f8d1ee23d7c3de800080a30e647bc8f631dd601447c940e79eee3d847748f9700a23e4203bc39d0736450c819913f1e72014c2af405b966e0bb45834043808612549c68005108a40e40b187950f8603ac946805a80870fc4073804300ee3b8c7b58f8d1ee23d7c029900d006e053a03bc0771dd63b6c7708edd201a475ca8f40778072407c40087870ee201dc0b180531ecd010e7bb8f611dd23e5c7c8803723b2010a073c0e501ce394477c8f291e063ce479d900d0b6a153c3034e519d96422c2a788011e163cbc77d87712019039e79b8f5101ce3c1a1d5c74b075648ea31ac61d293e0d4436f873889f305d429c8e50877b194c2cd92f907850eae30e84f907120f7439c846d0c3a13e41c483dd0e7215c40928065254a1d0c1a893f107560b8c2f591bf24ae44ac37192ef04ea19dc0fb82988757187427c838907ba019439c857106a24fc406c8125254a1cf43a587430c5e4cac9f185130dc64a1428d867d25de43c4a0e865307560ef40ea85710dc619dc032835106a650a414b8635006240847918f69202a42948548f0f1efa429c02985270abd3da6791855b1ed23c8476f8f1b1d963c7a7b4c05500ee51bc3be918f1ed1408656b82ed15a13da6791855b00ba40840728f68a8df434c86890d71f024364292855ea85351bca1490a2a8df51bc79081b31e3151be0da81b121a550761bb866aa81b1e5c097532ba7e21ce42b886d926554fc62f193f0a65709c435a954524ae4e9c0aa82a8a4af19ac1e185a525b113e63a584f9247539261a8850d087520e60328571007e11bc1a840ab81563f0227cc4d70e7a133c30e92a5024a1ce492b82e3237e13e436e86d708de4cbc8bb866b0a3e14f429c8e4889f3049492b82e3237e20e427c80d5019e187439c84d70e7a133c95287430a26141487883dd094a049417191bf0e721d0c995866b0df2506ca02c02f26a309cc082532b8a0a1c84371941d0b5d4b46348935098e351bc6385257907213e406c861d0e720354067812509ae1cf426792a50e86495c36e86d708de45dc944953b0cd61be4958c543052d4a2628f86b502a60a5a237c46f1f81495e9f187390a2614142fe866b0e4216bc371851b04ea19f49f38105005d20e630e8739024a13e4952883905c646fc92b83470dba1b5c8bb940ca4af049417191bf0c3a1ce439e92a50e861414171941104e64a24a0d942aa1e30f5c116483988fe13e406c861d0e861ce4289873d0a0a17f4335874b0b4a02cc1be90f110722c0c1758b0490730bb43a5873d24ae20e48c88ad6a1e31cf43a190f12562323c6a28d43280a34ea878c3f128de43c41cf90e0a5631d2c39e82ed24ae20e48c88c6689f31d2c27c923aa3d7018c8ba44f98c3a1ce436f86d904e24a9409284f9015a4954aa382e3287e05cc9979235296a0a6227cc1250c3a1ce436f86d904e24a9427c82e3287e46fc9979235288619aa27cc0d90c3a1ce436f8271293e4a9485b917502aa13e44439177246a166c82c44f98e96036430e87390dbe09c485b873d01661d0c1a985a503ae19ac7ba86f909f141fe04c86911fa913e62df84f920fe4ac4577932b166d41fe83f809528dd41fe66088531ba913e62df8e110c5e0bb483f8f2329ae13e48f58ff91e3e438487a88690a4a11048f492d0a0ff2c245888b1315d22c1c348907ea9af0fc464788531a89535625984b116b637dc1fb938ca99f12cc38941fb83f64bbaa5bc4b309623752977c739256e4bba9d6d3ad05b5466e8cd82f8a96b14e433554b18a1a140435a546d82a60564a3654af89420f72a54cbaf17e62f548c88b80a91b0b54a08547385de0bd41798d12a8df0fc49c6546d8a361424a6754659822307c8828c20a8c30b1415c8be2a8bf2dec15c8baca8932e045f982bd17a951062088e6925de0f72a1ec84b28271fcc17c4e11896612c42578e10a8230a5433b93faa80f51549f253fbaa424fea9f5c82d09294f7613993e4a7a3379c6628fb51b994bf6268846290731d2c3a1883919962d049388dd2a5d329044b28a1b24e22312962c5190a1e1b8a958cb431682441459c52579b4a2ca46cc92711961481e1c480a3081a48ba8e5c3eb2a3146ae28c85070d75461626588590e4a3edc31487368d4f132c353517d813217348be8ea4a23f2164a368734a16702642e693dca0ff026438b50438d7e0f0a48ec4a3123a03da800c40d23bd3fc60a18ff09feb1e5c8c38ccf1cae022483f4ff1a3ee021c7f88b0c85171a541454ff182760bd4563419b83360aba153c089078d088e15382229fc314dc8e54d899b124ba46c94d898d2636227e7d00f25c13f2e1c48407077d01e68b680790a3d07f60c782191119067e06f8fa0831b51bc7f040e783ce0632043c0dd1f9e052c04381a903fa1cdc07394d5033d1eb697e817f0a861c9a0cfd0af21ba06a40d581b320e63f7488040e78e6e1cd42b58125010e06a47e781fd00c2039c9a5955f258a067c38682e70d4a1eb47e58ef1a1463bc4830419fa696021c0d4819e9f973f2ca0886549fbb14f4a694fcf83fa4d3c0734fcb8a0650fc9e8817e9e23009400f80da8a6746b482142258712101c1df83c3094607ca0fec225010e06a407380dd0a6607f41009407010e) (ReplayFast.packedGroup 6 0x4a1c02d829682a3114c84d405b82a602cc092942920424e3402d808905c6085416a8173052a501c22991ac80b74e3404a8150808704dc30e87430e961cf4000834908720f741c49177077a035406c87a501664a9439c812528aa010c782805b05c646fca15804928f6502a514c3f11b7906ce5a783f11bed016e1328a290a8219aa021d45507ba0e2425084a522ee4a9422c86850d661a8c23b91750dc61444a158a2902e601dc026808929aa06cc02d8495271a21040218ae6945309949bf44398c3a035423a8738877b035439c87210b5e1acc29d8c7707ba1294250845886931224000405185c64a9a021d1870e250006000861d00a24e2406383892672105c1ee80430f7a03cc077834927ce0ef40ea434980021874028938901de03cc063841707120f74021863526721ef4064874b0e860d24329834ba8e61e1ca148f1921a643441b38b82869351e433540438c3a000420b805107120f741a4873d096a4e2406180c726724a943a5874301e603bc9f892570ca6175c02181d703aa54540b68ff3005e147c13884388087187420b938901e60e241ee834701924ce4761917528e650a43c380431701014630e8001082e01441a583e30e8628a25bfc2ef05da2dea514c4d709261e8e23687388f3f374c7528cca86971874000841700a20f841c7873d069609842d2866b1d9e41642fe434b8c3a1ce4000861d082e01441f1834706960cec39e874b0e861b043cf824f04b61e948ba81391c2228a43d184d309ba20fc4208831230e4f4423182f30852366a56dc2f31b4528a6177878700851e7e000861d082e01441f1834b07c20e441c784a9254a1cf41bb866b0df21e7c14b47bd8c6a3fca2afd3e7262a02ba028c61d00a21ce2007c00f07b9014602880010abe098406380cb0c3a105c952874309ae124ca4f846d0dba1b5c42f917703aa07342cd923c8b1705540e640518c3a1ce4000855f04c2105c30e85a50cd616fc00680c3018e4a9439e805122ee1e7c0eb40518002105c30e855f04c2169433586f9019616fc00680c909ae1cf42678e110e961d0c1a3858b04e23b143de805109a60bbc26e82f51082322c42bc7971d49014642b8b990132014242bc2ed17262efc5de907f17691ef63de82ef10730bd469347bd97660bb45f447a5a50e1ce22afc00101e6157a3cfc1530a861e7c2fe47a38f0e2fb45ea8bf30d8a2fcc5fa92d117d5166600c80ae8b173f042b8846f262d157e00084170c3a162c335855f0b1e030c06392a50e7a1d0c26b80ef0b320f748bb84a50f4617f4171849328da11c436b86dd265d1e8e2848543009a50123cfc2e303f205cc9d6459989ae187426788390e71163e2a083308abf00042c584d7082e187433580cb0e7a133c3a1855f22ee0e047ba85410bfa0a5c171937c8abf187433585bf001a0f5c7208fc10abe1ce22c5c7430b1654ec39085ae8b17000439e861d082e1d2c3a1858f0b320ddc2c54787a89251845c782bb16fd162e8bb80cb018e068c06480b3254a11fc944860728e652a4708858b0085181e36c95848b170bb4a2f455f8e86187433e9175288100063a58001026e48ea1d5c3ab23cd000600083cd09ae1cf420584cf08221d2c3a1861d24461ce4255846b09250006000854f89ae1d2c90843aba93e221a000c74b09ae00040a54341a46a1ce2191c099158108966589395165101461128bec80870bbc17c87eb0fe2461c41694650013134426e40018756198432d861d0e7a1d2c3a180d900020f74021800900a20c8c9f181d28647135ca4f849280a31294952815302da4d449f240098c3a4a9406c826500a2010c1ee8389016600242e9947d011201dc0d9805b092a4e344208ae515ba482457341b398e22b6203bc07703660c8c0d781bb1df906ce03b81bd03663bf2191cf01036a415a03bc0771e5606ac0db8efc80ef41dc82d81b11e0d016e1fb83e915b5014609282e3237e07c40b98a28808718741ee838922ee036439c92a500860e0402893e3231a016a028cf750db21b7c14b85452511010e30e83dd071245dc39c826505c60e047ba804300a219dc2a286b480a33dd4028805b867211fc282405185c6012476c4043824a46fc13886df00b5002630e873904e21b7c85b400181aa187439c83ab0cc2196c39e874b0e8615c400080432686095430e8739000215c41eb80d900120c8c19291ed0c3a1ce495280512882146c95093e480a31b6402893c903a652249e64051838a45d2004c35303520e4c39c81330c5e09fc1e183bf011249942568031008e54dc0e9867727c61ad414e8521044a01dc0b187bb0f8648841a087ff10ae0024760903100a240d203bc55f00ee392c841900b210a00242da854f0f3e1e9203bc7f723d20d0442b800900ed157e840901106361e8c004422589a2053e26e80e7a81a210203bd011202601462a7858a8087187439c857101b2049432d92a50e96099417191bf008601441e1845f042e0b540ee805b90a20a4a028c12505c646fc05293dd03e5010e09282e3237e0f5c30e87390cb64a943a18e6900860c8c192912b27ca510497782730cee07c414c4043824a0b8c8df83c3044a02949ee40018ae20f5c19d86c101aa033c06c812501664a94317827f09ae38442678fc108de109c33e8351288210ec1a98271002e00ac054941122ea0b4491b8e41275e)))) (q (q (ReplayFast.packedGroup 6 0x40441f384ed09de293426e901f128621042648797149211048ce4eab89de29324a1c4c1061a0c4c26e901f10821a143cb919d0882116452444eda0221304186894305ae0b4c75f84ed1d56293426e88411d460a244e4501189820c348b884c5149a404426e494392862934272c4ed09ca44fa4a1c3e7061a125480f88410d0a1e5c8c38ccf1cae02242df8e931492470c4e48943121a0bcc4f78271052a0b748c2c2ef1429250e1f3901f0d0a12544208797061a461c72b85bf199e02247498a492386272442587f3128604ec17c8a14928704ec09c8a15118e0bb49ca899712d246c48d08943057227ba8b8c311061a4e8c1e085bf2287022442d513f861a44ae75f91aca23f110418f4ecb8b7216ec11b437b86a614dc2b2837a9d873b2c76150f18d624c4a875c4b30e29421611f9084a1d3024c5694e019c022e342c18b8e9c03161c2c48c28990332046418e390b0e380a640ce011902160c6394e018b0a16247004757898e1d5a871c06115c101ee0d8807aa19f40bc1ba50b780a61fea6b3cd671b2e35bc15b8dc6806700cc07280748ff70d9494e4405873214b43fd84048eaf0b843ab50b589ca4072854c7592a9d42961f785c910a92d5e8528b750b9e2d5a852c5cd0b962d6a2c6c5630ade07422aac5550b19426e2e58854a117134c42a508585be1762841c389244d41d616b82a89fdb3fb483a5081a63e06c40d58f0ca0ff24f449f82b3127513ee01b84faa0ef0114306505d853e42f282dc4c9078d415e1678887055137d66fa8b4b07d22d5a6fac3f707e237d281cc2dd06053c5681c8f091e5a06ac78a5039a07206dc0d8905ca07341e40d690b4a06b0fd41fd8b44a06700148b28283223540c607f80f90785408617087268eaf1d5c3944ed985c6059c76c501f898213648f09192a02739bc808c8410f2e461c6678e57201b0224a16500b8b0a0af437b4fc7910a1c4a73ec2750c4e39f27cbc75126c13e4e31e8f918eee21127bcc2c11ca13dd61c48125230a1cdc39a85ed0bb618a42994f6b8e76447a7b4c2e10eaa219a1dac75107691a9e3a786a69ecf18a41ee47e38bb61f8a7b1c5ed0d5a1cb27b0c7411f713d7e75d869926693bbe7778fc69d973b2c1b2835f21bd1a9617386a49e7707848dd4f3985b200342df82d304293cbe01b80049ca745c47294f2b85c6473a039c50d00e5215625988549e530fa424a4f23824e55fa785c8411cdd3c1e78f81ad214d003e2b2800e9e0b438478f835921d13c0e1b784929e0309c477c4efd8f2e333c04482e31df74f6410a47a58f4a2ada77cd41105593bae26993949db7007400980a69d9f3b2c0de8365219d3b2e871835921d52b3e28f81dd159d3b0e7908f1b06ae3c7238bc71708b13b0628083509cef0b943964e51a87a12523dec1530f79392e1718211281e08526bfc2d504e24c1a5bfc125248d213e22f81ff07851ef60ab82108f4f3ed45df459981264e322c8c45f0785157e2df800c8a9f10dc9a841b39d4a1e5c3db8841113a12547da83e9036511d678283310a8a0a5a217d0d11e3e06c485343ab8a7214f4149439187562d321a5c4b3095e377a1a4c27105220714154416d85c653fa055c2e5273e1cb2033c4cd077d010e139827529850006000804301560d2430e841707c20e441c783e304c24c349c48101091205b42af858b0c3a4c3403388870f7a10bc9a894568693153c055c043000202ac32d866504c209541a48389099254741e2832b24c90d2602180ab04c20954056861d0cca4a9433080010e96135c0a5834b280e08b60a9815503a502ae00080430156122430e8417254a030c06380cb08ee162c11683dd22ee1294a02816d8b1605b414d81d70d661a8c2c8422d8f7a22040ea40ab8086000439e861d06920e2420583dd00ca166411680ab08ea0cda055c61d08160e241ee806509921e9c3de91df089602aa116c61d08164a941c483dd0b4a3eec9f892a30cd6514c2df85d7066e45c4006822c8b331874205838907ba019426481250e723a1c0a88c771f764a8caa243498086000439e874b06920f9c32c865f079a1662250c4a11569166691d84b50166049406c80cf01aa05440eb8d7f28aa054c0b6802f25d20bb44ac918111650d261a4804300021d2c30e84d702964a94092873901b2033c23b94550b164f949f3829b06964f8c44385730d6645dc2cc458b82a6162a1a5c34b08aa0a6a38bcf05052d12867528ac087570fa45ac434b82da01320fdc3350032147a021c0010e7a1d2c3a1861d0086105c1a5938907c20f8c25284a109520e3c1c881fb0cc2093c12d81e31cee390425a861d08ee45d41d5829700ee1a145bf8c6718de30d404c85cf0e2d0eae75c8459051e4bba0fdc0430696000439e87430912105c30e83e307c212942508e4b0cd60eac1c784a9271211dc8ba8101109e116435985fd05c607ea725c56725b24a2c22c434b808603cc1a54e1191ce0bbc49f4df797d213f67528b9881430284017434b8086105c30e84fd0692032c1de80c90e961d0c8ba834a89fb0d2430e953b09fa1ce22ccc2710e721b6491a80510b3131c628485170bf9010e3a584d70086052a3d2c2f3160510e669387bf16090ef603187a4845b17f4264822c80b7005400980da808704dc30e873900861994746865f0cb2102c1f3812500021d2c1e6815101aa) (q (ReplayFast.packedGroup 6 0x25744bd82dd052e05f412294dc917f23ec16e918723261a143cb830f00460c44014813b01b60a5c75183e504e218047f68985117e0bcc453498580da413c4c24fed93160bcc4794985861a261455389250e8e02e47f149858c7e161c17a88ed02ce23a247dc98502760bd447d4f9983660f9c4a184951082461c882919308fa470c0a58e8d1f32261417689c49f33052c746814b061a1a143868fed052a0b8c1358f9921cd3fb6386850f061e008c1868271241647648999111217a40dc79f829f03623fb28ecc14b1f331d74380950f0e7106ce1f38943092a21043cb91c3087a1c347cc840b099e06cc0a59007824a46b20d9d1871cae16fc03683530e1a476446481b3200e22ba8ecd1871cae16fc3cb87bf209e25b4803c2591df93e6645c87bf0816473a75ec24325e92a1e16e90a8928711f48e1806d0a2a143c2838519227e277407d80ff081a250c20b8a909287006c01680290046549c38685150a1e141c28c830d0c5e17242fa89431f32401c04c93c09287141c2878353061e0c34441c5ad1d8511f68e183e700da0c5c4e48841092a44fc2068a6080db3af491391d914ee470c89f8943082601b48ec8ebd244e29dc4e4888308fa250c3868507061e146418692370882124423f83810d6a2a6c543904d0af2454423086eea46f3af491391d914ee250ca0184911535489e23e920989de13c42748ecd235947662448942a3770c4418684c908360f02803c25302ce084a75ec47d092a401c75e8943061a21043cb9187199e395c04485bf24c1401e0369007108245263cb9187199e0e7c72b500788fa125275ec47d092a01b44a188411392489a272c095200d01b60368491128501b623e8ebd23b20c3c23e830d00da44f4260808909ca452453483c308ba16fc300864523162a9a8a4c4e508fa01b475e89430982141c00d80950132452c46f897b154e488c12d8a5b1256134c26f8841230e3fd472b817f227716fc77e44e5811211f40368ebd128648dc8a4809909ca48148c944e588fa3af48a4914b00da4a94349847d061a01b489e84e51d7a125442092090e5e192489d86e72269452623e84e51d7a250c38691bb229148de186913d0e1a141c18783110a323eec1e1845d0d6a16fc30086452272395c348889914f61ddc88686ed0c71488e187830d276d48268c38e570b7e1c343ae897713c20c0477e406d92864824209806ca41311f475e91d9999e475e3cb920280db11f475e894300da101c464914b0822236a8a5c4c1214a42442e48499074118c6348901e80db0224318806d012a452a036c9430e1a1454283865900d9452e4a1840708fa139475e914b12861c348ddc489099d452e188830d078e29a48a4d205061a0c4c8c991050d0a116452b46319286104c186847d1d7a250c1bf84951e7e45044208797230e333c8c98e570c621bb48884631861a237c8a580df08323f8c55383d30c6245228a5c8df00360c3401480a914d202547cd4ebd88fa250c2728ebd082644fc8e1848914ed3af64a1847d09ca122454d870d0a0e14641868a770d6a1a4489c44e5861a1394278913c88fb250c8dd848d08fa12448a583e722e22a6c9048ebca297404423e8ebd0912123453b4a5b861e0c4452d4ebd88fa11fc38685070a3210f435a8ebd091a2a6a75ec88310820c34348914b1d7a13c48eb447d898211f4808884108fe234a52dc0c907bd11f626091d91082220c91188d308fa296a8ecc797230e0f9c1868ccf0112395c2df83c3244e44142488a68a377250c1f384c1061a40348ec91bb22e2488c4208797230e333c72b80890b7e0f0c913c48914ad488e1f3830f0622137446984d308e6245c52b845d07be18740648a7b07f6233a8ddc3e7090646ec52b517194ee29842649170a3b340344a189c91082220c2488a5b891a10f41f384c10e1a141c18783110a321ad452d8a9b14d21374269892b08ba0f7c30e80c9154e0fec46f4a5b891a0f9c186910511361ed4667808914b640b423f91d78d22470c1f384c1061e008c00d830d11a6277454383810af21bbc36086c5052e280496b922a91a7234c26e4a5b805a008c00d80292a4e39bc23f8a5aa39f295c8e189cca37713148b851b18a2a143c283851911b255bc548513f91b201844ee48d389a2134c1f3830f0622246c1ee83df0c3a032454483fb11a540463cb9187293a333a806c39b0732216a755c61d07b927263cb9187233a11048c94943803600a42768a471d56250c46380a9012a1efc3cb87b7108222747378e57149a13c41868f9b073213bc7d0494389da291c4a1870d0a2a141c4e48a510bea17248528007149a13a48d649c9828a2722524c30d0626461c8c9868508b1272675584ed148e250c2608a4d09ba21043cb9187199e3a948c98e57072e25a42df881304b610a4524848b14a61a4c77e89c89d5713b452389430982292c23d8a4d09ba21043cb9187233a333c8c98e57072e204c21f84771491250e2768a47061e0c444a1900d149611ec52684d31d554036187831109aa3aae48683dd07be18740648a512ade231a4a1c4ed148e3aac1f3849510821e5c8c387bf2122231c20b8a5089db13b44a1900d121a3a344cb82ed02762852806c4d3081229324a1c4c1061e0c348b884c5149a134c486845d0d720324300861d0166231c52883fb231640349c644ed8982) (ReplayFast.packedGroup 6 0x5554770809305023dc476e83591ee53b9e16f94bd12f53b8646c830f061a25d4aaa80931f1a3b841ac8f8e81b7248446c850f0a0e008c00d8029049a096412f89ab01b606044a685af01723bba772c48b14ee3b8e0a1810d227d3b3e0a188d9010e3b3c3a8897a9d9f050c46c80870a0e143c187830d060244fc0868a77091229342d48ec29d8f0c4418685f301464752553d13d073e3e822fec06d14da1454283801b061a00a405785fd12fe02647528f9b1f4e1e5c1cc920295230fec4644a7f80da2a0a534c143227d295e42091871d75292615f82f89443291c52885150a0e0c441898a550bea172400384aa93a3131c80349c9847e474a07dc0ff01f600fa4bbc9c914ca173c4bb49c98b92172c4b6498580da29024bdc06d154125269a58a0681eb03d4a1b4947a35a133447dc06d151d1dc6220828713a111f646d88e50b9622ba21fcaad07f623921cbc4c5015101b603681b3072e0c3c1888313241213c427483551d8e12aa1cbc30d09e213a489541b380da0d4c2878507061e10fc0d9836306aa0d847a38f430e1616a43308f1c836710fc1cb81b308fa06cc03683530982143c283830f061a1dc40448ccf0f6e22744008f4911f60d647a7870b153616a48d9913f01de537a47dc06d06a606cc2878507061e0c348a9870b0b521984782480186ca539a3b8c771238623ec89f4771836601b418791710ee21edc44e8e57073e3e741ac8ee68ee306cc4c291708e0f059c171947b235d11f60d4806d061e0c3424a88410f2e461c4e49149233a333c8c98e570076022429885bf0786447c52b88010ee205840028707139a059c4b6904f08fa23241308f048e0f1a4c4bd443f861a06cc21f913d061e44b403683530a1e141c79a835f226a1c2c2d4866121c110fe036830f061a10fc383912f11070d9c7994707861e0c3421f913300da0d4c28785070e1616a433090de887f01b4186835d1e7e01b41ad835d061a3cdc036835d06a6143c283870b0b5219841868f1a872f06cc036870706a6143c283830f061a0e5c79a8f4f1e820d5c21f439786a6143c283830f11060d541b08f47072e3d0a441c3530a1e141c187830d1e7e3ccc1ad83971e6d1c1e0d9806d06a6143c283830f061a220c3838841092a0d8c1ae836722660e5c897470780da0c343cb91870e0e333c72b80890b7e0f0c4a3806f119204e40a188cf92260bbc50d488380da253403789488e0f01b41a9850f0a0e0c3c1869011229244f4896835f087f3d241cbc70b0b5d06ce03681b3072e29dc21f894d0e0e220c07f88cf06a6143c283830f061a122c2d78ece919f105c00d802d0052008ca93894d06a61c3428a850f0a0e146454885ad0bea17242c38f509107006c01680290046549c036830f061a23648d880a9012a01bc7728eed1dc60d5c32f8ee88e0f0e5c21f894d036629dc1f3806d099229243c88883227e236413f806f251e132438685150a1e141c1888519061a233c1e386850d6e506438393c10bd6021a441c3530a1e141c187830d01fe108444148cf861a0c4c4d0443f83660e5c53b830d0626233c21f8a611343132422c443f872e10fc54d84c10a2a143c28385191342395c7da9091236616fc9e08a91227e277407d943093430e5c44d87b5130b1efc4a4c8d911f704e40a1892105de28ba467c397087e1c3428a850f0a0e00b4011801b0a3200a434286b7232609fc44d913f0f6a050c2068a2f2a4e0bac7528a0127821e2613885a385c64c6a21fc1b3072e122c53b439787ce06cc1cb849510821e5c6678089230e395c2df919d061a464c3428e93087e233c827896f10961fcc42287770f2a01b41a984c10a1e141c3c485a3129201bc47d8a7f0b5e46cc2c489d11ea6199477e48fb9292143c01187432696512c4fc920b1342061478b45a39cae16fc8c984c1061e0c34a1889d123660a1453f87430b46444c888835722451e264678e570b7e464c34283e700da130453d878912923b644e891b3050a29fc45c82f9144122e616f825129b91e262c3806f0c7e03ac30080b326190e5e21f81b3072e295c46788fb0f7d0e5e00d8029087e02a40368353084a0f9c260850f0a0e0e5c47d89851192413c4b6897b0dca125442091871cae46cc2df88b9000250c42d7894700de1e224c2d149240523ee1f391d6872f0f9c1cb9202917f13943df439789821e5c8c38397117246cc24588df0f7e29a21cbc06d061e0c3400091331e7e0d7c8a08663072d22e645c87bf139910fe0d983e701f603fc20b843f117e21043cb91871cae11f42df840d11f626144bb8aa71dfa2782553c4c12366122c5534985a30e0f9c260914b12da250c4e691b312f7122c5344943a30e44ec72b48fb94ae452c53d447da3261a1438685150a0e0c340f285f71d4a211c23e48bf87ce125223eca651d2629ea21fc41701fe06cc1f3806d06a6143c283830f061a3b0c2d4843f08fa1324524920288fb04e40a1891705de288221fc495108245242458a56872f0c3c18690e70cbe3b0a0d9c3e7087a11f44a1849510821e5c8c3919d232610fc0d9841701fe0f9c09c840d230e395c3cb8ccf098222fc5328925072e134c40948bfa30e395c2df914b234a473c77e896c83670f9c4a184951082461c8c986850f2e4414422877708fa470c0d98f99117e421447d904f108e236a47dc5070036))) (q (ReplayFast.packedGroup 6 0x237c3df812f13f2022417685bf137247544cd48df81b6125442087971322237c4c248e98112475246fc2f50f7e24244cb8a1a915718044d780db09b601b447488df11ca12544228777127246dc45549398e824712474c9af0c5a036c03684db003600a447489b3137229443a080a9133602547d0842506fe3e8c2c28f8b04a224e2474c601135e036c26d8a830e8204ec06d91c511d2125442287770c7e161417a892a950704ec538c2f51355299626391ac94a31d043e749af949a294446dc0db11b601b4556830f062226bc1ef8a950166401c2668a6514d302549c649af8c5a0f4c09b8a69135d2946526862d135e29c42098139124a294412b8a7b85de28d2528c0db09b6143c28385a914a20c3c1868ec294e3296c534c2f51249295601180fa949b13bc52684e9200d2936188830f07be008c54a8a4b81de13a48d680f3007d281e2df89f99f2612524f6d383270119c617293368c970d4c2878507061e0c3426691ad0ce2192c7428c5282ff0c44186831302a205fa0d9c1b314a9279e9c78ea4932f133480348c7a00e0f4c3168407081a46b44cb88c7121a02e473949e1a3fa21024eac2e129ed262e176899692d314542838311061a55541e083c3122f13342fb48fb922e236c1f88a648347143c01188fb24164c840d148fb89b606042878507061e0c3498c85ab129223ec1ab80ff1d852526187830d08260e023b8c30f062611c2016c1810a2a141c2fc802d09b646ac28c830d04fa0b6c0fa81f9129244f480291650ee200124a4c50f09b60604283830f061a104c2d48ec311f5251e4cd85c91371245e1f78a9091a70f9c54a4701a71e55ca276c8d30929136e38081390902050c26d891b05de289a26dc4910e0204e40a188fb09a2120424584910e0204e4276806d128e12d42878023061a0fd426d88410f2e25a448b8a4b1226252418b91f7120240dc888920b20b925a626884ed0902122c2488701027201b40a1894705e625a44fc93db150525a625a83f509b621043cb894905de27b24a4d46b27b655cc4f34947896a06045448a7b14a2249453284d107d2136c420879705e655cc503946b13c123ee8c2890c89db060438081390922120418688fb07ce251c27683f51512404c55649478e76251c1fa890d26960bcc4f7494783022494179894889db13b452a48fb8e02143c1878023062210341ee862d11f6292c9a5920b27de240247dc2f305ea0bbc4c5950313211c06248848b0902060426b8a4d12d22a5421284b50e02251c48d8a710946134c26d88410f2e55cc4ea927711f51c0626884db10821e5c53482f30e0129a653488a6952b0c3c0118311005241141ee4a69a72e23b452587cf1355292e39d89aa8e031c0417a89012a060bb4484470194961c0436891f71315292e19b929511e60bbc4c84969830212445268481200e04dc53b84ad016629a41e98357149613444b44a698e6e1c0439c4a4d949a236c1fb8a50949b0fec1fa88c6948f37d41f7903492d3136c420879706ae231c03691810f7e29544b48a69148d0d5e187830d149a3d241ab8a8f86be3cd253bc70b27a529a639d87ce830352640c04a4d861e0c34896880122990606a94818093bb00348d64181830201b425a8311061a29b44ee88410f2e04bc0448a4d07820f1c21085eb14c323949cb897e949b01b44e2818114da27741758a0f10821e5c28785070046006c28c84a309921ad4541957313ce0bb413889b905520a5c74e92ce945f000472e49dd93ba12520c0c9c500da0604a9482eb145d215e42b88408303271425a845b001221043cb8829025e1efc75282eb0112293439e8a611f7a0b940c085e928623af453492c50e6929a62878023034645d20c0c01b12c222bc4b7827108520a540c886850302110c18b896894c31cf453082ed28e22562530c2e7129a17a49da91aa949b01b44bd88e486db0c3c189836c94830aec17c4a2f861e0c4c547836d141d27360368ab092bb2734752895c92f7105c4bd49c58c3a39ec4bd840b143612c44ee8e5d0e861cf40008a3b1482271490291b2940306bc7f349dd87ce25ea4d5c06d126525ee18783111d5523a617a88e892eb243417a8996929b0b9c2f4872692430b9c8b440db81b654a44bd4447aae64b0422348d98b7e0f1a095c2c105f1036e54a80db0a2a143c28383110a320c344ba8a2f00da2a844908a9b129a44fc46c82c105f21fac3cb812d02561efc2568089012629841e385f3278125364ba8a2f00da2a8406d85150a1e141c016802300361464014894d0fd629343cb93c1025a3b1c25f9526929b0bac17c8a01058a0b04176894d13ba42544d54a4d81b60c4418687eb0fde1e5c3bb812d02563a9425684bb0112298453b83c7078246ec2df83e72a322932490c975145e01b4550873b010e248446c49759dc62a843a08ff11dca3b8c5508a6913ba036c12f826304b23da44a688d912ea29848cb8093097e4d02772cee315423b943a08ff09dcb3b8ca128aa09dc71c344bd4ee18c3e08da534c27f14d13b7616e93129d9f133493b417f8996116206dc0db145e05fc490c13905de24820c0c423244505fe89f80db06220c4c0a5810d024a29dc0d98aa1099612aa06dc50700363b3c772814302763b8c89f8a7704fe122452680db1dba06040bf91c50eaa25ea76ec8d9227e0c3c1868ee712ea) (q (ReplayFast.packedGroup 6 0x24041fa84e7857639421abc2c505f10c4e17780f48347478c737406d827a036c09c80f500da000c287850703021cdc80384db0eba133447d81a308fe0db42d484f3092a0d5c42589ef14a60c3e3f98a408347000c09e806d01b6136c0c087370eba401c26684b5027203d427688410f2e3a34176899b0f7e22ca07ac0f50a32000c187831108260f7207ac4e700da285428c80030a3a14542878507061e0c440d1847b01b625ec51a85a907ea1dc41ab8a5501ea14ca0d1c06d1476289c0d1849300da285428c81a301b625ec51a858300060c3418989851cde132c421877508b21a14a3486ee903320ac40c451980da23140d180db138a28d41fd89850296484480380b3099a29a450d41a3834601b44c2441587f639421cbc3fb0929068e001927280db050c52680db09b601b40d189cc80db145428785070a3204ec46788db00da000c1cb9583238a0cdc09d86e5149a036c962874111a612d44d584d309be210423b918714fe0bcc8828a0e872f01b40ec823f0dca0e5c16f850f0a0e008c2d581a506060cdc3a092e1082a53d446f48e586021cda46dc13b0a1e145428c8507000601b446488cf80f2000c98648c9847e4722463c755115f09649a748ab8ea2397a441c6fb035a06ec863464b860241a479081b721a517f618081d68aeb54bc42044e7949a136c06d44c3837a06e4786406d80da068e001843e80db050c0d183e7149a036c09d806c88fb47e48d9406d9356134c25a806d271e298211cc0cb047110fe3a08736883f032c1f143b981664e321cbca4d0302036a0d9c9131d4a23b20d1c30f00060c441ee417f86b6220a0a4cf070009000e30e800281f7278426f402d82ba3db2001c311061a000c1f3802d01f613340339007078216fc46980f913b903ee52680db00060f9c036843f0c5a296c53889b8805b293400180db11f60f9c52d8143119e0fbc53d8924805303cc077803e800703ec0a4802d00360c4418680290006068c0bf80a7015e107c91941a3898e2994169872a800706cc0a48003005a036c0d1896505de23b20d1c49510820e5c3cb801b06220c34014847d034613341e383b9077d11f6188830d08fa12d4474812e872f261417789aa836700b41cb80db092a21043cb90070aea13242668a7f00da06cc09c88e4872f401c016801b005205044e8839702fd03ee0a48003005a1cbc07d84e701b6136c3ae84cb099a130c2bac49510821e5c2ba93971d4a04e4464457592da1efc09c88ae8987036c24a88410f2e11f40d1896f09c60bac086896125ee25720d1c49510821e5c75281a288fb25947528a1a81f7401c8d6800701f611f451a89650b9a286a23ec1a305de24942e688ec83470bbc48940fb8046006c188830d00520f1c1df80fb014d052601681490a2a141c2fb85f90b7e0c4418681a301b62994277800d0aea25a20d1c02d0292401c28a85070bf216fc00184d70296068c4ee434385de24320d1c311061a03fc2ba40038286000a0a4c5150a0e245c2fc40038006052401686010a2a141c23e81a31d6a0d0c2fc41a380061cd40018601005a052423e80db2aaa0c3426191ad034640b432588c6898700b40a480030c0211f42fe813b01b6136c4ea85150a0e146401484a3099a17e481084c3048a078c54a864f084a11fc96244c3805a18042838023003605f44478f15098517f60018601005a052423e85bf05c2399c06d9555061a125442088450f2e1e542fe88af12da2a9c04a862d2a1e03a44ac80b911d917f69cb8ea5119111f6aaa85070a3205fc06d84db0d6a29fc24a89cd10821e5c23e85150a0e17dc8b9869113f22ab20bfc4e90a2a141c2fb8311061a46b41e3817f000d000e3a08415005a05243a687410e8e141c28c86b50a2a17dc06d872f0c02050c53f849510821e5c001847d88fa01b40d9ce8f12fd000e0018495139a21143bb86390dd61b9c8924149805a1454283802306220c340a4874d0e8217dc0d9813f0bfa46b4003817f01f60efa2fec4c9095a036c036897f14da24cc26989e6882b01b455641b3805a145428385f701b61804aaa84150bfa05fe4bb8aad12fe17345364149805a18040d9817f09964d8448e85bf001a052406d84c304ba17f64fc88da898727e44a8414982fe132c9b0851515e205241a1c4ef12d106ce01685150a1e141c187830d0bee06ccaaa84150bfa036c2618485090628848d685a909de0d0a20ac311061a416a0d9c02d0a2a141c2fb81b3098613242fe80da836706cc0a480da836700b48d6802306220c3407d951d0347145428385f926c217f2016c8ab005a296c31681b3005a105406d84db115626bc300850f0a0e068c2d4835712e9068e06d84db03461254188830f07be25244228777061a15e431c85bf25da242448989ab0e8203bc553490985ea27544a341a381b612544228777034625242bc863e8347143c28385a9034506ce016841501b6136c455850f0a0e094c12b82410b5625240d1c35713162852016c8ab01fe22ac09c88ab082622ac0a188ab082a036c26d850f0a0e16a452a830f061a00b476181b2805b105406d84db11560c3c1898ec705ce18b40bf81a3092646ac238836d0e5e00b439348df80da255220ac8ab061e008c188841514960f7a455d2090c5a26bc30088ab11be231417688b291bf036c24a88410f2e01b425a8311061a) (ReplayFast.packedGroup 6 0x26417687b3136a1f5c0f6936d139d283e24785170a12283c3a485f70032009c0a28a14941f144428d8735141e1b8a4e5c68502a604f414b89ca94371d2472e4a15814e2252507c15522e927be8f08008937326e44af49e782aa0564155488b824a46fa158c15502b20ac22abc4b309b90a96379888b05f10a864f382a50542406a152c2a50aae428a4f3d0db0aae40924f0c15502a653ea4eec5cb07ea21524e5c9270d2623da20cc9dd13950c8620c8320933705640a982908293055c0ac814905c2266a4eec69314cd273e4e78aa90b9a29aa4e7c5cf0b96298a4dcca0b0b96280a4d7cf8903ce41ba0a4c149135e162c0aa8153137253ec49a49b98b16006401389cf137227440a180a6937305540a981e7137127460aa81531efa3b7c0d68f6c939f05540ab89530b96253c09d88e705ea491449b49af82ae056417f899b85b6050c4cd49ab93562abc4f28695150126ae4d789cf0d22278a0a4c00d237e05244d549cda0de271685581ad1e4926ce37f82aa8367145c284815502a64b740d990d493570b744d589b302a605540a188ad02ba26e677f9061036241524d9c143116926be349869914f926ae0aa8153039a050c4544149801a46fc28b8509135617dc638840b0032009c06e80a705ba05540a9858b02923db47be8f81035624ec4a982831fa905262c5815502a623ec0a480e51e323bfc0d58f0e93570bfc883499b8032008401380a7007d157e0ab815905be1ef42af82da932f17cc17387bc93230b848df40fd85be00640ab8153004e096407e87bc931705540a98ef0930f0acc17c4985827a228a48dc797230e246a4bdd1870f2e25ea4bfc2eb05da261a4bdc2892af525de00c8027014e1f3caa34975856a0afc4f4496f85e627a24b6c15502b20aa24b4c6e1066d23ee04989348eb7024c4bc47318f1e1cca32ac6dd0e61192e0b481cc8c4b187c39c461b96ae2bcc57d85c915fd000e0018f392842076416e82d7010618b432a416d894e11c2001c1d905ba46fc8cf864b000605b416e830300020b74181864b041a0a5c38c81d9256e14fc8cf861b2842195405286250d6a17d42858d7f10f6122430546258a7e0b74181871921521c142fa887b0a1635fa30dc20d052e14fc312458d846e0f24119416d8c960b74181858d02da0834a3f416d8b1a192c8d0919f03b2460c72d816d008e316c0a1861a8b1b192c8cf82dd237e07642c68003a30605d402380028c3749544b095328b1b192c0ec82dd256e5084181820d052e14fc30d80a3014a177c32a883d0792158c2c692dd09e2438a30dc64b041a0a5c29f86850b7e186c04485f51d9603bc3ad814700c11d6e0a38fd516e1186e325808903b20b7495b91bf28420c0c3aa875b0c3614640308faf0caa03bc05295371c962dc434285bf1fa9192e8d0919f03b20b748d7820f02e6192c47d80d12a65192e16e81d9041e4bd42a192b7237e189c7d780631191148e32589690372148a4b4ceff12cb06f48304961803a004c05443bb868e0eea4aec4b91025126e1d1849b088907860f087e292b310343d049558c5a3eba4a8c36d0e6925262688924928f1b7436b83429273024ca0b93969267131c39a836d0e6d24ae34982c11f8d111e25d810d088d082e3148623068500ce1b1803283f307e410582da8aaf0a8c14f90ac8543409415090148aab021c46a43ff87fe49f2293c72909461cd48df865080ab149c02a81b50ff6155c2aa451d8a1609c428685010a391ebe14b8eb91d2516e63d7938686db15ac39585b906d9249625784dc9237333c72b80890b7e2252489c38f0c460f82486d2470dc5000e0018e7c8683000c1a0490980063dd20fdc00303f5014600180509203000c56740ab800602aa47dc003289923ce0018f6a91db000c8de48e9800652ea46fc0031fb5236e00192988c4f000c31348d3800653c2309c0030c251f2e00187ca919f000ca1548c58006545a459c00329c921ae001886a914f000c9f246258006189241ec00326ad1fe600190f28fcb000c9e543b780060eda3c7c00324691dc600192808da7000c96146558006394a328c0030ca90f2600183c88c2b000c328451f80064cba28ec0032031146600186148a2b000c369450f80061e3a039c00300e5141e00193a089f7000c9d344ed80064e7a0edc00303b5136e0018fb68837000c41e436d80061f921a1c0030a3d00be001802e862710a425c8f5e86231c14ab6430d8a6e06ca0f7cc03178a470c5fc41b38ca617da019cc590ff200ca0c0c05509f503d630e8e8681b71d5448e82da80ff000c10a821100fe4852050c01b0421027600181d904e24684a1081291e72020c01791eb1fad01b616a82d10521013e0ae81ee8047000c04e80a08037000c027803e80070c3418880f500da293406d818109b60c4c492836d108221143cb8777135612d4097808909da229c00181b3099a0f1c1e085bf07ce106c32085830685000e189806d09da229c52680db096a0db44208797025e02244d580f505d6240417688f30006143c283802300360764ac182e7048208d4107803f257913b652680db00da0c4c25a836d10821e5c097808913560c441868095270e244c8f988ec86db0db403683131236293473780da89b7293406d84db00da0c4c495436d81ea0bbc23f836d149a036c0c084db00da03d4495890d124a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b9c06d82b091474efc46091bf01b60ba227bc30104d607a400084f711460ba444548a383d2228c482892f0a36142428b851100f20bdc13588eb24e2243c47dc61d2711232e28b85110a12146c46a8a9d278249c452e48bb85f646fa45ac3fb213522c625991f91d750d86887912106c24462456c93511f6172c7d3440f881e0f82159c1e911c646fc44580f71146172c17a88ad047e22c20f4c1e9005622ec15982fb05ce0b94460826b116a0be43f587972ae6232c24393ce856746fc09281e91d661cfc94f41e9805607a415988c1048a2644501c8b105ea228a159c02b05ee0aca45dc1e90492097c52942b3940623040aa8159116a0acc15488ba94a700ac4608a4d85da22c20f4c02b02aa054c45481e91c8646fa0f4c2fb05ce07a2525c7bf272e338246dc75105c2236a521c4cd0e5928ee2c3806f06d5044608181108d971b2c13c82ac886310c4841488589661a4c44291b2946b4c8c19a4a278d9e1cec39a4a0b837a48e207ac12501e90c86264832093fb06f485b480186c220024f3c41d20fd27962cf90588467096c11940bb85ce02ea4f0c6d113cd277e39e873693b3190c7f049cf85be47424e5c2e521e125de2668f6292eb1d149a5495b8bbe49a24a8c1a9232103d620580f49203184c480404385ae010a427c201109d13e629b84f892670b9c81f43b78e860eda039c51b00e52476206852924fa04a4093834f004600bc195902c91ef1ce40f0894691cf251c39a479185c21d4a3adc3f707f631d23a9c74112a210fa391c73d10cd19763a393788abf09dc154444f8e7e24ca119c0a31da1026e7c88ea6807b00f404d90288317157c0a440bb82ae054c4e7402b8176037400c802100560b9c8df8125277e157c1808251047e24740c5822b85ea239a015c0dd0032009c053802a81b70004030402b81ba1444284815502a6036c26682330cba1d4c1c487c700560f042038e8d04d623da015c0db099a037405d8233277e0e2425587530a12006401583af2452113c392402b81761d4c06d87c7010e037411993bf099a1e84391872900560b944ef895b07f6024c7d0402b81b613343a980dd017608cc9df87c7071212ac288850902aa0084015851b02a61e443ad937908763eec1a886b908ba08ac47bc58b0b5a4b74505472382ae056439182da8eb702ec0438aa307f61d6c7d0479181761d4c06d87c707121e4406e8233277e142400c82c112ea14a497c8e6911ee0eea4bac0db099a037405d8233277e0e2425587c70ea61444010802b0a3610ec7dd83510d72117447bc22b13c11e4606d823312c602ec51584cd0f220f9c1fd87a10bce28c23c8d1d7272d1d4e05d823301ba4efc06d84cd0a1200648df871d0712473498e91d48cbb25d4119c2e113ca0c048df891d0466091447d8e648467279418082e1237e036c06e89e51ed209a44c8916d05c213343948e3f045a101c28893ba81b7037428b85090466036c18082e1132246fc25193610bf21974126916d1c7d036e06e88f70f22036c119815502ae08b43a9897701d202cc4e5823b04d5272e39e864d0e6d25de4e583f107ee16945214975817648724b8c79710823a9a493ca1705da26623c8c23301ba07a6137947104c9036e11980bb00320084015802700c225c4a9389d9012e036c51581e91296056417582ed13fa3a744d341e99d4a1ecc3eb815d03d1036e05d80dd02ae056418082e10aaa097c06d894a8ea723dc05d87910f2e1d4c52e88dd896a04ba3a9d1fd0f2110764ba89c1057226ea119c58b029202ec0aa815711ee27444a5893f126a25141f88599016608cc4c240bb81ba13c44bb80bb1436051c20e84ef0ea6123c51b8a3111ba0b9439189c11f423ea41fc86951422120c50e48dd9cca46fa3a9c4c70e560b9c7c591f704d51076049809512c61f3c50b40bb81ba13c44bb88dd0ea6249c7ca88f710ce0b9424784c70a12146c2f3841d078602ec39249e18b163e544f088fa941723ec7c54927891e25b44938a0385ca266a493c92714120acc4f149f587e652143df48dd81ba04f44fa82e709e225dc0ab8153041e280c510823d11b9280e27889f505ce055c0a980dd12ee085c2df815901ee0b6a4fac0dd05ee13c44bb848f0a2214240aa815313ea09ac2c58f8b0b564b7447d49f589e247da4f2c15702a60b841078148932304944c849cf8be6085a4e5c3f107f6298a4bcc9ab13811a5e34b868d09fd257e386827f09160ac64af897915022794ab98797108239bc1588a8a92f325e44d5c96d05d626ea4bcd1c302aa056415482eb13e9257e0a08a9d13b2470c539493b8112485a158c2eb0562282a493c2c1057626ea0a0c47b028123de049809512d5050624789ab1436050246ec2ef05da04f447741418282130417782f90fd6461c4e58712828323dc551814112f2283c4f182b312da28220a0d04b05de23740a0892691ef0aec16282c1127623dc0f2895f130b0bb449b495f85ee05540a981cd028a09aa47bc15512be283c09e82ef11ed24ee4c289cf1406283c49d4a0382aa054c11e81cc939f05544afc95b22ea257a4c2c9cf144e26144ef90951405261682582ef1309289e4a7904b1151273e0a089cf14430bbc47349cf82aa054c12381cc93572a2c4e7848f090e27944d58a81142b10a422349cf939e283e171899a939f25f45078a6b1d4a) (ReplayFast.packedGroup 6 0x14406e8153078602f449383c302a608ac0d68033073a0e647cd40339fd63d5c7d3914700b200ca01ecf9522360e74894402180321424010833509120ce2010c051013603fc079802102821ae2010c05101360084123825d13260bb4508402180a203cc07c80ff017602bc28b85110a120064010851b06a600f40fd92f90992256435c83510a523b3472a873506ce0dec769403d80a2026c12980f301f203fc05d8203015e037428b8509007a40c40c0c91723bd00f628b850902a617e405e8181228e3f8c8438f9b0a5e079c1ce807d007906060a983631e1a3bb4159839b12d502f67d080051fca44f48af807d0a6a079c553803c8137014407f80bb040602bc2888509003208b404d83350b5a25049c089ed22b20d947a7409b840602ec02880ff01f202bc4a7822d0476251407980dd02aa0d4c27b894b07de43147d08fe51e9e060402c807d1cfe1dfc3be92210f1a058405e863d09a6026a11dc9450a1200640a980051ef60fac1cd83ef1282421c4a58483067108b6101822d126e014407c80af0a2e142411d82ed127e0bec12b88770bee256211dc22d015e014405d87cf0286099a116d1f701770c0402880f9017505061b8822c8177014405d82fd028213344ac840d23be02bc079871d237e49f439d92d3045902ee17e8051028202ec057823b04cd02ee05180ba85fb080c02882fd0c9a014411d82fd015e099c17e80510282142428b80af0bee103407c8509003222543d083c30eba132497c85a704590bf60a08203015e014428b850904ba095c17e894f126a254c2fb88770b96256472b808924dd05061808749040601440a082531c21050632b80510d6e173c0a0823b1079173e44585ce8d6f195c057805109ae1d7411d89e10d6e27c41758a168caf014411d80af0406195c09c86b71146285a35bc8a30d6e28c211dc0cb04751ade85989628caf195c028815702a60b9c954465780a2145c28485f904ae193612082530d6d155615f82c513c5080e0aa8153040601da27bc14500a1080e05782030352144428484198e1616aa10fc15502a6081684090bb083241f2101c509015e06a4288815302aa07a42d684910b5506b60aa8554815f02bc07c8050815f02bc44186fb0cae014420b815502a6080c0f489590c9a21c2057c02700a2096c00c80af035a220c37d815502a63dfc7bd81ab1f2906b6028825b049e06b44ab8099133106b6013805104b6006405788830df6195c0288417049e05540a9820303d2081432684f7043e06b40db90ba91470bb417788ee9117258c04c8a168b9f258c51e8a170b9e49bc7da48838cc2054c37d815500ed20f64518a2a843f05540a98fcd20be08ac10f89988e9304e402846fb80a2098c130824f0d6f24dc176893e8caf03cc0284555a19643147bf81e7073a25aa27bc15502a6433484f81ad1eb10ace77681e71ead08ae0028f7b073a4272101c15502a6196c32b81e991061bec82f81b5213101460f48051049a4db415941e980a207a4101822b09ed0ace159814a89ef28f4177892f0567036411dc15502ae08ea115c20303d2014411f897d05ee08ac55488e307f6235449784d32721080e2aa84f700a21adc10188c105f6091415988a8840713dc35b822b00a2080c11e824512c6241426988b4840713dc35b822b09ae052c02881e90a2e14240aa801902a6009c18082fb237e08fc1018e8b1d2a17dc05381ab11591ade028954114611556746805089ef014411582b189ae0bdc9e7422b80a208ac18093cf09e208ae0f48555028e014411582b109ee054c74585170a22142428d883d0282123c35b8979147a28dc34990a08563014411e81e9028e0ac227bc15502a64c7c0d58419835a3cc2158c141127d08ae0f481470282258c51888c1209628f2101c3011d6622ea028c051027a07a44b680510282051c4b7890480a3014427b81e9040608ac44582e312f20ac42aa8a9d1456257c3ae42b192da25fc101805103d225b411584f711160b8c158875d12f228f48e1848b14390ac639a897908320ac423b85110a36122c371441982a628c44608a3d07f625ec901422b8296080e27b815502a60bec12891bf1116390c115893680a313dc12a825903d21444284851b02b2080c4c6893f08320494028896d13d20614a4c89e7138228f428481550a3628dc35b86932171106627b825504b2080c49f898d1182145c28885090a36054c03c8905017210640a587490e6e3f343268a00883309640aa8fd10e92052a102c15502a61bec78b8ef70c9a087c7ac420389ee095412c81e90282052c44582e3040a080c20c82ed1369106652682b113564b9c72e8743130a0afc17c87eb0f2e461c3df8419232521de25191be89ef13dc50188cb05f60c0400c802711d646fc05388771cc923ae27b851b0a12145c288807911960c0417d890f017246fc4758019004e029c0498e64921f39cc8df48cb89ee07a4135851b0a12145c28880790032009c0a580a7028224144608963131a02e404987491eb913de27b88cb11ab04940f488bb1479232e27b88cb0032009c0538509027609ac4b19419267e214c50b85bf08164b9c1e192f9143a12443488a36919704ec46044f7919613dc17b8e5d04d5232e0f4814111470bb44d344f789ae006401380a7114613dc46a48a383d20c04135865b1146243c27b88ca921f)) (q (ReplayFast.packedGroup 6 0x297c3528a93216625ca445c1170f9629d4185813911ae018428e89da90ef0b843a087288f97045c09f8a9f0c2628b408b82ef05da1f2c48f4851871247d2411c6d90e7111260c281be874f045c224813f153e1d0451683a705da21423bdc4352785112639a83a7822e1b844ff86cf15321b7409f8a9f060a0c2423b8a75097621dc3978623068211244ed82e529de026c19c89730e4e13342df8a5f01320e9c411881e889312ec34a82b7021a1dec2244883856e0a2a43bc1170dc227fc09f8a9f087e0bac516483d8c22277a232c32b036504fe2328117027e1f2e74689a8827f045c09f82ed1459119608b813f145a0bbc48f413f822e1f2c54c813f123e045c3a3934b107904fe08b87cb15321d1ca7c813f08c91f2e08b87cb150a130418583090276247c26a88351122050c46b80612366276a224c3050616043422447cb822e1f2c23b8a748f97045c8e187cb13b521ae1a38389080e0f72430c75d010d214619b89a8907b0bcc4ff4833880e4fd240cc3e909bd0ce63978338888b0c1418584af08891f2e030814311ad1ef67e084708f23185c32a478f85760b044fd89cb13a51e3639a87390c3a1d721d0c3ef07411d263a4891905da3a344d1477f85da268a3a9c30b0612134c3fe474f892a203c421474989a61cc6184830b0966204c42085568e0b1c8c49146fb89a212bc35b46d3896627bc8d946518ca2420a35bc30b0caf0c243fe465188660562309c4cb07351276185830725fa47944a44465810e235a08bc1470c26194423d8a25027a12ec48384d50cae28fc24e84651472045c4ba89ea8caf184c09e89070e7e47dc17a898e8ca3184c0a38487143d193e39f91f687470e8c40c84448c9b0c141848095097e0e8a313c305061222fa232c30b060e1192309c2ef09e204f48fb85e985da23c22e7c6df26e116b64c489a32a26260a014c52906da031c014458b9d22423c227455580260cd229ac2ed13290cce199833100263b02299caa514f2145c55543a1860a0c241d0452f85a60c721d0c4bd0741147e8da82c1233513961f984e48a3b1a54223451b84e24aba1d0c5c907424242287c929122a44148e1889d11f21fcc520951311fd1196287883308c9139618283090f7e12fc2724519871216fc9fa4517860a0c2c34884b9208e441224ec4b9060a0c2c184869121921272088c2712a42044497b451580c22cf2288c06116e106c68918f530362431a287c3090616204a284c0651101141e6c48d911c4a1a6471e44fb8a4a282a27bd0cf0ef913b61d7858e8043011401044db8c3a105c12d85e90cd90e7617084cd0739113e20486b885970b2c05f83e2883b1d1c399441b8812117220cc3fb27210ede2b286ff0b51006600c88da873b00643a9439b80321e421bdc01911cd0dc600c88f686db006448e434380321cc2105c01904150d0600c8946867300641b6431d8032113a188c0190a39027600c809c80ff006403f40238032008a186c01906810bf600c890885f7006448040ab803202aa15cc0190a650ace00c88f284770064476422d803223a2115c01911bd087e00c86268407006446941fb8032184a0f3c0190f9506ce00c88ce835b0064462418b803222ca0c0c01910d5056600c88a682af00641db415580321e3a0a9c0190da5053600c86508293006428f414180321462088c0190a2903f600c850e817b006428340bb803213ea04dc01909d9014600c88508067006426d402f8032106a015c0190685009e00c802e80430c7429a92e2803305540ac82a902a60144010815525ba145c013803300560b9405e82e3061a026c78a801905720b1450485a11371026e019802b017a00840aa805102a64b740d485110a1252942d740338042262c028402b80320bdc010815500a2054c96e80bd02b20b1415f841d1366278a013c15302b20a4400c802100a2009c2aa898a804f054c0ab802102aa014496e80bd004e194c10886490cbe18bc00c85170a2214240a6851b0dfe123c38285a10e9e00ac15f81b321a2436483090d72146436c295815d0ab616d433988a112ce4f043b083e910c24b32015c9ab0031009e05e801900420554028815325ba06a4288850902b216ac4c586ff0e0a0afc15c8293055e26ea00cc019028600ac01080268057266c010815500a2054c96e81a90a2214240ab851b05a6062c01582e5006616bc51b898b057a27a4244864f02822732019c02102aa01440a992dd0e1602f2015c0210316009e0aa805102a64b7405e8159138204440108051146e0b0c4c540198042006401381490056230401982df011202a43de89970b7e216c471402b817a0524010815500a2054c96e81a90a22142401580fd083100ae0a48a0f005628f405e802102aa01440a992dd0a3627041888181146e026c16180bb20f50606010815500a2054c96e80bd02b2044637f82ab0221052602880210032009c0a48963014e230404989d0828328dc51e86911439044620e898a817b087c02840bb80a200840aa89c48083010408840518042162c02840af8d9e1ce204dca370d262702028c051127e05540ac82eb055224f2028c1530042052416f8157042216fc028899112a6450c0194051804228840c5893e806700840ab815325f60522010c0510a2e14240578203017603fc07c80f3013609741298247004200cc0c085f88067) (q (ReplayFast.packedGroup 6 0x45ba3b3c0c90ecd004606480108edf03243b7475f81921d7a413c0c9106d1f2e06492da89ff032427f476181921d823b6c0c90ed91d9606487648f630bbc1768bb68f1f160c37a458b912a4c3c90b405b8026016c2c5477f9aa655bc69e4753983a55bc603474f84b2542a3a6d17f199d1d163a291f68e932104425828928251cc690291048a330f9c1fd83f107ee33b470f8e151bfa146442946fb99de412c71946b786520f1a33cd2b71219195e1fd83f11c2919361758bdc85f71d0c17d462785ea34aa2f4c4d31c6a106467845ad831e4fda2d0c4d305ea22d46494557983a0fec2598ba10b961cdc300918a8a6714cc6aa4535974222d460e4533a366342218ec2e70639145e39d86a50939115e2668c5b071217cc255867928b21e8422b85452452005c21d450f87ea532a272c797199e02241718ed904da3bea24ec73503cf1b240f344458ee646ca1d0d105064f4784492430b8f2e2104492402f805e2b147468b0b05da04ec59d43078b422202017c30b060e0b9c01784d3063a2d92017c32706160c1c3a0802f238a2b7c5b28a5116a653e45b38ea707de210442287970eee1cdc309860116ba18f431f95730b7e161458f88ab16d10c1e183832685f749e430e86c9186e052417d85970ccd0c1e1d084d3060d0e861d08b65028e0c9a1edc17505250e865b5832705ea2c2c259830b05be08fc2ec903c86170c9c1858af7005e2d9426994f916ce0a941ce8b5286170c2c193c2ef16750c2e57b8b6b06162bdc5b5933f16a6134c5b284c51f5653e4204862316ce172c42d808926162252185d4f916ce0bd4585830916ca1d348fb4309a34a226c4168556860f051c5b2430585c21d54aa742a590ae3a9a09fca870295000e11f8002822f1b0497b40ef8e7a2482064c0c906121d3c51c80ef1d1a0bb44d840c986121d3c09f8117054a1e34360849d09a2032451f8a250dc227ac1828a2f13860adc4424305827e1274268874f01922894519830708fe284a064c13f093a13441828749027e12d408b82a506121d3c3c686c1060a24ac28b86e10192125442587f314820c2c4de83a1145e2812064c13f096a045c15283090e9e03bc3c686c1060a24ac1ed8627064e28bc09b80c9116d0c9e09f83db07d20c141d08117054a0c243a7878d0dae1d742998a4f064e1cda1edc117054a0c243a7878d0dc20c1428b82eb06150c1609f849d09a2045c15283090e9e1e3454686e105d62832152c2a501de54a41828e8d05da26b2152c305054a03bc09f8e8d093a13443bf42a5888a0c1409f82a505821054077813908ee2332185c0ef024a27cc29489f6854b116c1838305054a04fc18583db09ca0fbc24a884b0fe629042874445860e0c14152813f11461bec18583db09ca0fbc24a884b0fe62904287844487b7291423f8a58861703bc746830b0efd0d1e1ed8738861703bc746830b10d614d2185c4cd01de04941c484ab086a082c2f68e7708fe271a182c2a501de04943a7813f093a1344512952914660c1c5098473068e287c45189c305ca0c1450c84cd0712101c4358a4309563d9c31185ed086a00aa182c0ef0e9e04fc1f784951082205c326813911850a9609f84b50616195c342874f027e12d4182830b09a20a94512952914660c1c5098473143e228c22189c31052080c420886b092a0fbc50c42a5827e13442d680ef054a3a34176899e854b1a14356869f04161ce436084770f1e0a922d6c13f0d0a12d4182830b1146110c41787f3148204fc26880ef05da3a342d6450f81de04e445e9513116d127609f84b50d6d0c26240830885430a749f182a08613122c3a7813f0a1e0c2436085e905d6287c24e8a248bd304fc4fb849d13f50c2609f84b506160c2439c87fd0e9e04fc2688a250c5a1dfa287c48b0e9e04fc14e93db0da21ce428785e909a229bc512862d23860bb42d645e9a7b61b4439c87310a1f1d3c51f862d05da26da222c0ef027223421edc3db026d03be3a9874f120e04fc25a8445123203bc49885e90fd61fc43cb9187105a04bc38a8495011216fc1f3949d12220e2491784810a1d17a63a98445123203bc3a78907022e17a44948a4111fe1c16370878c8bd31d4c22289190e9e241c9b985e8888b04fc25a830b06121ec2077c4770ea61d3c483813f096a0c141858915088a23e417287050e7624a407784951082212c41487f308862904342931311fd03be3a987050e7624a439e8923060e242c48a844511f20b9409f83e707de0fec48888a5068e21ac1c483bb099a3d9c19c8623040603bc726877b00551c163a98915088a23e4172813f0f96125423f890b07ea0fa438289108f971d4c3a789071f7223fc42587f314824de449447b189a21ff23a7c13b027e12d418583090ffa13443a989190cba53e44948923060e11fc4854307827e0c14183858307ea1d3c1b44327860a0c1c1a3820b064e44ca398c731027d189e09f84b507e2189a3a9c13f096a1d4a1bdc62306f51c9626580330e49175672f82e50d5217842ea8526888b04fcab9810d0f6220ac22243a7881a4bca09fc1170f9629d425d83a7150a04fc54f83050616222c48f88a115320bcc4ff88a313b60b9413888a7104e22a622186852625229e26a830b060e20c47aa846291470c2c28e488b822e222c54c88a1822e04fc54f873b0e6a1b2415981e72a52) (ReplayFast.packedGroup 6 0xe9402d825925650e9622791f70906135c227802f00161f3c1d287cf092a21043cb87bf1141120e09d805a889f002c3a0805a881f01b4a6343a58e36195c71640a7831e561202dc4831436120c1d286b500160e24263852f0e7e47dc25587cf091a121c02d858b014e499476d80251c92113a1d2c00b0906193c00584830e7e0e943d8800b0906131c499826b0a690e960178de31b9a0fcc241800b063a331404b85cd0de6379425f8ea523021ecc059881b0eee0e941c1863d2396180420746f3891e120a207c40f1b811ad609e84828cff053439945e984e24f82241c00b2a52120c6f082ed279e35422ecc12508ae420c05284330365171e9cb879710820e5a241d3cf005e120c1fd85d91bc5120e24185d90906171c017814b05da324ca0a85988b8f120c017800b0f6204942f485c68c9b1e5c46e45c7aa9a0bb469e4483805e171c6628599282a120a2e3c483005e002c09285c71b9a17a622b808907730ee409b45c7892a00bc04a9475108916062f785dd0055155e342820328d21bca241c88b1a55106e2c085c70c811026970867f2481002e204800b0836051c6f3441b8016155c20d4409890653e40058e31005e120c20485e902763082204c409028e002c6f3800b083604f4204c6b50812521c32646fb81122372326c4090016355c09d864c88131ad40058de7081247fc20d46b5801638c40178e3507f6120c16f84b50d6a08fc0018d8d0aae308426994dd1c6e137c42088450f2e1ddc0979573011238844e485bf0c82160c2448dfe8d6b002c6ab85570c9b0bd461045578276120e0058de708123a3420dc2ef184110260058de705da355a005c00b028e002c2ab802f26da1d1409e840908360bbc60e441b827a1024241904b106e18b448d87eb05de0be460f864d058a106a241d36d05de1d4a20dd583171110269b68de31bca412cab78cc51b9a131431683370812106c74880650ae20d442418dd7220a470c44d8d750f6a50846678181105e0224192902c8aaf002c2ab800b1a560bd409e8bec8bb30bb46a94557827a1ec2005c55705ee002a2abc14b1d1a155c00582ed1aa1155e005855705da0bac68d8a2f286a1ad22abc00b005e155c1768d532096324a2abc14b277e002c2ab875d0bb20bb435acd090a3e35522ecc2e30e6a1cdc2b5867905aa0bb41758d1b2a42062a2abc00b0aae002c01784b30bb20bb41758d531a12346c1fd91c30da2351c09b8739099202cc300874d231602242df81ce8bb30bb43bf455785da0baca358d1a88cb420c219846481b7469493691a6819317c435a400b8016032406d4535805e02b444a8f8a8193521c01791fb019238b4aa48e2f00c2362c16f823f0bb246d48e18873113638743da8ccf011227242df84891bf60fe4a8c40c9a3f600bc3e2853507f633b40648e328a6b00bc09d853509a6155c60e4535896614d426f88410df64e448c3871323661a146538edd05e632da417c389066e200e9a984aa8f8b47ec01782df047e04ec3e283fb07ee30747198dfd09a60e842448e1e8f8b1764901476d8ed2209a3a7c76d104d1bfea27814a81b74f3c005c00b29f2036a365c48917f5189e16f874e8b43102c1c4922d245d07fe3cb93d681b734ac06d888a831b134c43f40db8016036c017949903fe331442985bf031914ce1fb939083ff17ac0c6c3890816378447d861d145e1e3406a845d1aea15c41a891c327ea375a088c2e3024a09c4a1f81108017036c005813b031a07fc2998d508afb161416186f68a670bd460d41ff805e14cc0ff85a10aaf412c5d045339102354a0ffc02f05be07fc2ab83fb0966134c17a84df1082461c9ea85328aaf0fec60f9205232646d43429313179507fe2be8bb7183e2f740ff91c50e6a52ac44285050b0a0614a6990c683ff00bc1fd929f03fe155c442457d85ea0bcc68d4557983e2f742c282bd21a6200c86841ff87f612cc0ff84d305ea137c42091871fea059c29941ff983e480c8c38ff5236a059c5e5418d827600bc3a38087031a155c2d082f51aa506363a387350e061cdc9a582df11720c0ca55802f110a07fc0c683d309161244427820483ff07fc0f4418d8362063428cc1bd2a850326a0c86910a31002e06d802f1bc2378c259862707f62fb4005875d0e6a1cdc300918b0b7e032415cc4c90ad604941c4862305720ca4a87924a819337943988dd68017378c06d862717da002c0178de107f6032487c84e5aa1e1cda064c02f1a56412c6628de107f603246348e631b3a4f8c0c290a7080e370403794c08193139436881370d960ab406a80cf019209dca9c802689cb4f8c2728dd723864c546ba44e5824a10c406481d4801737843138bed282a002a075c167294a074a005c26d0352378c01783fb00161252064c6ff0b3a082c39c400b805e1d3404580911bc6412c6628d2b144621044228797230e1e543bb919d2326395c07586850b7e170400584e51aea20bc08380c90f8a18142be863e81b7215ca7c80da914334f417a8c06912b02540498cd881b7036c6e6488b85ea2fb206dc02f293237943df87b7113a46d46ba80db1cb9215e42b8de31aa604ec440c2f51839215e017885702762202442cc4905ea2e22440c77f05ea1d4a38dc3fb0e35215eab78dcc906f0bbc5d0469789721c52326c2ef0c99032606486968f8b03243e2482f8192)))) (q (q (ReplayFast.packedGroup 6 0x11a4a6f8080838f0abc15681c722ad0206028875504a20384955848109ae54e443d80a90bfe02042a5446988d211b428c82ad2a7205a416a86530421039e07384948d03014412880e108fe291c325c49510821e5c37d402588fe0144128848109ae1a043aa864b29be258412881d5004a1434905464b88d23fcc32585188d03258412886090a1a1c84012c25105be54e42fe887b24a602a40fb8025267919561f18fb10c8b1cbc238454b87c21954322864902d6152a32ac3e10a3210d40fd4609a41611ba2bbc46f0ace0752237c1d508de073221bc1d5039a14f48f8407988e210d4340881b287e403c0e8857702d601e20edc43703b6206a28cc4cf0152494c304439193920e4410841b58caa11c20d8c6e9042906be0d885191e6206d485d41ab800a06bc0dc81ab217d06be88a81af21610a3614682da91773904a1448b780c60752459cf23005522b672b8c2a914f04ec02848a58426083c37982d50b15228e7f9935f26064d9c9c548a191420bd45c38b7d1d762e42450cc4718a23aec61e489586020142442cc4d05ea2e32440c2150a86083a426d2310de5206e34082da8cab10d4340943f005503261fd83f11a8102fe25a870080e318a432a405188ee206c240884d00e2014405f8b39168222043e78b430742134c0648abc910301c459f884d00a22cdc1f78731168653bc1bd8736817f120402884d70296032426b814b026621340388733017d21fe26b93ce909b0144000884c90af1bbc15186f6909b120426b884d00a11e0e24f9092898f49e430e846d079911d617582ed160504760ee9488819f2b9456e873115cd01c626b814b00a201c423b8481019101c623b881b09ae131c24084d7029604cc067805108b611fc5238475109a3d3c88d900520a244f402980390206047493d878313fa01c48ac81a90b6121360a5875d0a9e06cc0b9941b00da1abc1018719275e20ee1a087388f471cbc3d140cf88ee135c067814a906f125c492482f8c52082c3799296819f033c40dca2f00a1033e7468481019e0144064c0c9026d033e0289513019e21043cb87bf10130bac1768d16819f125423f8a468193033c06a82e30a9e009c0b980a528360a44a3e82750be6032205fc81b017d02ae26680aa8f47256c1a04753843e0dc235dc6e1055d1a6622a93848c6f2facab98bc28a9b0cac05283c2895b516c109446f8a7a16a21e6c38908160f72058c0951ba5014623b80510162102c30e87a308b90e460239254816302c4a948050868b55cc5b040b189ae052c0288481293e12d423f80b10d760cb425687eb092a13741a2839107d2125c91f8447163502c626b84cf0902049409b80510c3a1ce4237949f23fe4f8c2ff845b08d612ac1e687530d32153431b9003223245448b090c3209a3d342ac806f01611d4e25a919507ee1254420884b0f2e461c3f98753101255cc6ca8a411ad9202617691051d76343a3a9c7531c5629046d947538e260bb43a98d4c8e372c5c59c91c3168515366df8d6f238637220e7c3f117ed014623b847f09ae052c0e7848100a212d4746854d0f9e0cb435d8841092a0fd458782ed167d1aee3cb91870e362d8cab98b268a9b04cc0e784d7148e02fc2368734867f470c5bb41cf89ae052c26b84810eba15340e7833e8a9b120426b875d00a2291c212849510821e5c2a686bb0dc212b235dc2e70e720d1c3148471093e10d410585810e5a182c2a286568a9b2d1cab98b18895b210442587970fe60d1425684fbaae62c5a256d573164a290458a434596722d845208b2a865b2d1c58c91c3169d014626b80510295073e052838905ce17cc62d84cd23aa384c19682170d760b6480b40518902014426b847f039e0cfc3e785ff096a206c25686c108d60d1427286b908ba459488d90051e9e454c0ac856b09f604148ac82771076359c1ac913c895b11c421b81b2867f0e243ae84cd0f6606ca0e7c47f0902073c360812500a20e2423584ab095a13341a285ff09ae1d7440d84e508ba15ac19f434587ee0fec7048e071b0624ac6e2433f814a459488d90051e9e454c87c84fb109e456441d804c839f135c2408051103611c421a81cf2736316c9f4405188fe135c5238495108a1e540a5847f084a1204099881b017e1d74028813705ce49540ac8437020a09ec23882d50dba1cbc2c094af22ee1cb410b8547005502fe23f84250902116c828915300be40147a78103023a49ec4048345067e15342a9835922b220ec89e405180263a34240847f0eba04dc17380b3105e1cbc37086d70dba52bc8bb920b0b0200ac3968177277601440e98657017e359c868482f85ce1ce423886230c52127c21a802b0b0205dc3968545109a013240dc46d068d1f160b48004839f127c37980a5026e51640e7895b065a00aa3d9c1272a5918f655c8ac323862b3204fc63d013e009a3ccc1d905b51c6e38d923f0e251dfe5da8bbf220a2ef23a9d1b30d220bac6b4474d89ea48aa34cc7451af637cc34c8ddc8e8b49ac6be86911ae51cce1fd83f11ba11c6e5928ebb16c11bce2f885df005518f631e80268d6b12cc2578b628a3314640d84683a7f6504421a8470853305cc14c46579e922004547912c81db12543cc80ec833f3d3c0cf8fe48c7b076c8d1463787ee28a22c5c4350d0514d615d84148a5f09dc31b44c788fe10921d2c44f0016) (q (ReplayFast.packedGroup 6 0x26c36f8197245508ee2f787190bba08ec941822c88cb077c923445f9d4a2bba21bc19d119110be1fa849487930bac1778bd8877b1d4433843bb8aea1252124c2490cd10ede2a0854520410e960c781d2818b03140134391819618849ad437b87de0dec3ec81ec86f712c441687e9268d0d361f783f1161d0cb61fd82fda40a211a166c7a7172509de04a880a841f0fe451d4205824a1192100c2e3265107fe39e84da83f3000c1d241f18e7617520edc73d2695071e39d8526836b086c4a8409d85c602720d3c35d1cb106660dc82cc82ef132c17e416d85da0bbc5d9416b85da0bbc5de416985da0bbc5dd41218e7a20f417281210136127c39385e1017a0d049e1412185ca026c39440d18b921c52008c5d10021015617286af0e4d014604d8726801f0d9402a400380a20b7c007823f060601443a5800f12d20144007800312aa08fc16f862d0721000e028800f0e82135c00140cf903612aa001c003047e076416f8e9f0c5a0cdc0b686d70b7e00343cc827d21fa11fc44084250bea11b48bb409f801a027c79c4025a30e0482007c05129f211dc067873706f63ee4028865d0276003c01280d115ca2b740b48ad5110653bc56940cf801e033c45184811c82014426b813b253e00943a0951302d211fc19685b10a46117c76140cf88fe033a0b4cae515ce2b7455984d30741033e02887410902135c09d929f001e00942d8942915c62b641fa80ce829f16143774121a41e07fa040c37d0785003e028800f238901a64388458801f11fc0078051010204ec12882df038e01a2040c00f00a2094416f84810102152c0348063034e1824090856910f6076c238406984a205aa007c00f0776003c028817700d2094416f8197029e1b54256414f84ee02940b481d70c162292034c05102ee3fcc0078251004a19743a093e310be06d40cc85a909f201a404484770d6a18f4269814e82ef003c028825103aa05dc1a68563298905de0ea870b08dd05ae0ea865d0a31003e028825105be229c007817702d6071e031900f1dea4964107801b110248c41e4949682d707340b594970c0e082a0bbc47f001e05dc0cb805103e2094416f865d0dc216a429b81c683e3003c0bb8195032e014412882df0bfa05ac00d857724624b84115417780a2094400781cd03aa05ac0bb825103aa07340b5837f28ba1cbc303822a82ef0edc157400f914e014412882df02ee3c440078063201e3bd492c820f2416006c8d7850d04fa07e2007c05104a2075423f88a702ee014412884d7084a1c2c007417788fe014426b842502ee3fcc32a417784a20754385843702ed01e62b48580804b009403c89cf00a101e603c8025269e0142068cfb92ad206bc7ee820480f311fc240802501a2014412c813b0e6e180403c8fb92ad216c40d740798eb6192444280790c7e3e4424a4177884a02041f140e784a20b7c10081f101ce4d8439382db02ee05cc33d40e7840207c407387ac851b130c7a9420f9f7e496410740e7851a1c9a068c051238a0096028802501a2255411f82df01ce0e46464895b03b20624a4b94ea831307642d98f5b032622cc0c040e78c5a0092068c02512d201440128189047e039c16f87990e96000c0ec83370c5a03449e3847f002e13cc054888108da45dc1a0418980a22554012416d847e076416f839081cf0034965809f8b7e1f32034c5372885009623f80510e820144034809f07a60f9c012889509021d2ca4b87390b6213cc45186c10dae1b743d194290de604ec324816d00f212544208843230e1dd4377868508ee52cc450409f804a01a4042848100a21d2c2d88895013e50a43ad409f804a01a4042848100a21d2c2d88895027610bc324807921dd021627a83bc80d301443a58025090216c4028889505be1d0432583e709e6229c03484b52852228c042808901cd01a623b83e705be125442091871142544c2a788a300d20624a62868304ea20ba034c0a500d2027a325c025090216c444a864b148e1d6c45d86b88c97009424085b1112a43bc868864b037a3c7a325c89521a2009424085b121de229c0b686eb0caa11b487b464998860bd45c1418988da0f3c39c416d989e0bd45c740799c020bd4627858318990096012805104a2120416f86e9027601e42f58ef500ca22dc32483cc80f311fc03c868124b2021203cc081001e01e40b68189034e192c45b4079801e0f4c04080790df6018c28c46fb9e22182492c8fbf0a1a46bc99e407983aa21ec0d380788dd311fc02884d705be1204128802502761d2ca798425010a003a340c063116e4fcc2374085a92e361431182d504f22204116400f8102021403188b7086e003c237408581021824042856f086d192e2b2846e804b11dc012454b84a2004c0b486090bfa15a40e645198e4211ba012c5190776009428c805104a2120416f84ad9b0a152c16a8f5a804b14641dd8519004a102c28c802507ce014412884810102531421b872f0ade11c421a86f30c9612b22bbc2d503ba0ab436d802a8a3311fc02880250e9613ca012c05104a21204012847f01c202942a5851884ef0abc13b82ac8a97525c6c2843704ef09dc0ca809e8a3301443a5805104a2120423f80810ca911a60b3840e836b094416f85fd03aa21ec0b5885f0f4606640b681b481033fcc2bb402580a2094416f84d708fe038401286810eaa) (ReplayFast.packedGroup 6 0x135c517875d04d61cdc300878d096a13cc64d8c9707f655bc8c58731191e16fc15c8c9089e712d417b84d7272e16e41758797058a2104004805b0a9e1c14207c1b327c64f9c61f43bf85da02bc17b812509ae358c2598a2f0f1a1d746af873707f61804314918b0b96326400182e303f219e426884df05d621046909187093e533c34293c883ef102c2648205077d07ce1728125099a17cc3e7838908ae554c02182db03e607dc20742a185ca000443340af854202bc17681c705d64f6c67f42a1815e0a8427982ed15d22c048598ecf160d13ce17b82a1015e0fec17684f3190e289c02d84d1272113ce1fd82f70c5e09ac26b82e50e763eb4a7e90f8854302bc15082ed1602524423a42a1815e0bb429182f70902016c0f88c9703464e5a10bc481022339bc02d40af89e602bc08881f9054213441fd82ed1a2212cc42a84df05d616fc4208cff0f2e1b447318343055a04dc15782cf05aa04bc031808900fe071410b411189e602bc08882a185da2c02088c4f3015e0bb4688904b190d02be0578111054211d425981f909a218bc17b859787f6215426f85bf1082461c77e94cf04da15b634293de854302bc08882ed05d6348a057d46b08ea51ac31782f704d60bb42b683fb015e002c26888b505d63222057d5130d9e02bc150860110ea32222b6cb1319360fec9c8848109a2002a279c2ed09e6148ea4c8d0c89e75264175946b1a3d10b69d8849c82af4ec40ab43df885a043a0f3c7e5046902162a48022807b1eaca144031810a03cc01885bf07bd00c601e81e71aee0dc46f68031240e56021efc0ff03ce00f41298c6b006235dc1b88ded01ee0e241ef83e10ada56041e0d20708621bca01ec031007a079c6bb80f901fe03cc97983711bda56041b0c389099248bc92e91de86871b4431941e78272079c12393ec84130e0c18a88d883cf079c12093ec83cf00f401883a704cd06ee90785a0807b00f46bb824f243500f6130803d18d6093c87d403d849e13cc01e81b9a61234b201ec0310842098412d81b90cf606ec330824f00621084130803c837706e415f825b049e06ec0ae9400837700c4210826104b619ec83e41b9849e00c4323865b0bc6175c1a192ba810b098c1e0403180620c04042406980d206ec0db81b91ea106ee79681bb2239021601882631fe101a683c9097037a3c22018c0f9006100f603b861d010900c629186af04b6098412780310cc6198443e806904124ff435e907d007a057466d4069806219842cb81e724f100c607f824f04c2096c31786af06e2037430e86670e86082404293fd0d7a01dc7578fa502f200c41b0850701e649fc0344361a24a44641b08405221d0216720808507c51abe357825b0a451abe1b885fb0cb6191c39b456ba9de094c173872b0e4e396c25186a1287e1cdc39a856b005518f6251863d0e6d1ab605185f3099a256211cc24f0c4208e2341c2e51da919be130866e8cf73abc82145f981824e921b8d52906e1174639e883d0e6a1cdc2b58724817b1cf441e85d101790ce60118338886b0e24266840d077d0eae13883ab0b5653b42b2922a878b141428985f886e304e41b883c502862fba1e2c3c502860e9c29143c582860dc434143c186023fc21c6c32b0781026e138946705ca1abc04d437185ee148c1d3867a869f51440f5433987860f14195838d004d080e10185db0bda1d4c1a086a10ef5080e2668e771e7602ac357862b06e107862668389081a06743d980c700461e8472685db040620ea0cec4cd0712103497986b90f66244c1a78023078a39341058341086a393c255409b8d420ce410f922b03c2067404d464985ee192219cc4cd067207840aa43a781960e9a33fc73b287619fc356821f03c200aa356c73b0ed519fe285862b0cfd192635686491b211a062ed85ed02a919a6394872b0a7e062a1d3c62d074d18f619c87348bc304e461240bd907a1cf439280330bc219a405e41218e7a1e440904055907a1cf439a86df00a9148e31e852302723022291c63d05de373a270c4cb0d010f6e13882e70dbe055404d83da83fb132c39685d50337077427040a78da2066c12381fd031e4a6c0e680a726d6030429180268d5b1af41608c828d4b0da402b87650f3911c612984708407188c101820b06821dea2e1c2530e0d16de173816704a6103a1c2c3850c06170c2db469f8132331a325d53f174518f631e864b02722fbc993868385ea34b2340c5d50e5919ee09c93ec8ce30bbc5e6447188e209c40ee8f2a8cd30554941465588521472325c139264e4fb2324c2c518a918f609c863d216637a41778c228c7b331c1778ba28c733ea47b284411f3505ce0b98026872b135421483948c2f160c31c46098c3e1b1c36693068c0f16240378ee885f7105c17d45fd848e2232297c1d90a5d17be34982c321b117760648b068ba314042e845d58d3e1ab411640558db2055405e80548ba3185c1a144ad84e2127c17184ac8b670fec560451987de146415245a985ce09c4a1f84708aef30ac7468d60872b0e5440a457585e632c22a5cccd214a33222a2c2450b5a476a2a0c0cb0a4f091c87f452382e2087a28cc5cd224d071e171873b0d52397c35285dd038d13ce079813689b7253441e809b0c2e39ea238c27108e112b68c39324893f059c1718271024a50fc0ba81550e721d3409b44719d8a))) (q (ReplayFast.packedGroup 6 0x10e1c188d88077010c01082010222000c021802103f20a6409d84d11af20fec25a84df108a1e5401d80b7021235c404a942e82130494ab88456816f35ec25a8d7907f6137c420918709ae35f43c6875d2ade21548c987371ae216fc15c8744807712d426883fb09be21048c38797107e1f6c4df85171afa55bc42a919d199e464c2e08d710b7e171401d808901161a140f98d7308522574084868b0ed20e1c41387670c0a02dc0c38220853304ec021811103f2008425a94991af600244208797230e54a46be87bf199e395c8c98d71011216fc34281f30e89044602180210222080609d8b168223010c01081110276327c6bc80af896a02ba088c043004204ec64f9397096a5264a9487971af635f4420941900121d1423b8d74820b02242df868503e503ae9ca8c9e81634e546574043827204ec0218021145e01b405882f1165102c608284ad00b6134426b80b10dca03ac358955318b616fc39981110fa2210442287970eee080495a86410b06122463242018f7e3742088cfbd05c60442075c06d05c651543c6875d0a0a1cdc09b820b02b209d4351829881630414256805b09a203ac28b86b11bde316c1fd84b51ba602c426f88450f2a505442e4111877e11a2036c2e300d903ae256805b09a212d407584dd064e2102082c4ad00b60494190834f020a04441a58321095a016c1a78b290d8a4f8c42187750dca0804136840e869f12b4190812509ae0d3c1a584d7095a0c841a7813707b20fec0598125271a022404a845705e236621ecc2f11b410d3e37282e3024a1d743c687370c52523433c434b8b5217a2100c16704020a5c0d9868526d24632190c4ad06422d046f783fb00b613443e88841024a0c9c09b80b3271a022422b80b0864f46646f94321838e0d2c075c4ad00b6134426e8841085a51ac9f181c7233203ac53b826d285231ba082c4d100bf2d0c1d08b38808704ec01084d7145e0c9c021945500be09c409b92f7139647ac0ac82a90eba4a1c0c586b30535017e256832704d64f8c02d84d100be1ac4aa985bf020a0c845778e6f10821f541a7432180be554c2df805b09a24e547378cc9108a0fec3bb92b50c8250e461a410587b22d0202fc4d70f1a1d7402f85130a0a1cdc2fb82b901031224523405f8f1a1d7428985050e6e43e42fb82b909121092021c4d7004212b4517832704d6016c26884b500860a74138813725ee02cc8f582a90d82139c94381a901020b94a47920d0d0a0564082849309ba109c1a9883f108620c43ba846708c6155c377805f058e21bc81787e081031d740c589e50925010e256832704d6016c0408503167e2ce457782e5096a016c268812509ba42cc4208b3710520e2426683210086176c16d9285026d140e26893950a050f669ca8cca8103049426b878d0eba144c28287370bee47b410581370926442c33e80b307a60f6486e84e7052e12ac37692c7099e02048804327895a122c193850985ca1aa439d849d25621c9a193d46b00b613442848aef167e2d0c59c8327108d142609b80b30a120fec1fb84911b8914262cc850385e232c2279c73d1f7912b6001813b145e09ac240951327c604dc059854f096a05649f384e709e6140c28484ad0a9e04ec09b815927ce544c2074509836a32c2281cad7087630d2279cda1036a31b2273cb41199610ec6f744ad87f6460224fc4b307f6215426f85bf10824c44a2c443b87f61662207cb2915ae3bcc5a04217a72e1e5c4208216877f1ac4a70955286430e2409284cd0956109c1728a430d0a1a84221843b026e0c5400b926523a90a468c38797199e1c5404485bf0f5d07ee205838903f60c849c483cd0a1219aa010c139004108ce05185eb0b2208ca0fdc619071210c40fd80bb065254720fbc3ef09cd01b624f929080430bb40108b0103ee321c0fc806d0006049425a8e6f10821e5c3df812f1a0a022422b41f785da00840368b01096a54a468680af826e0fec059918080db0bb405780211a1e2c0468884b300da321c0fc84d100120e844208d070f2e461c87594cf0b7e1a143df812f1a0a02240f9c2051d2501b61768021015e343c6888b0124e23414a0c885320961a442df8d0d071207dc683402185da02bc092806d1622008425a81f303f2002442587f314820d5c58185a915a107ce57484b505ca0bdc5178b0f21662c1c2668fad03e6016c004884108ea1e5c3ea8271139604bc34182910112384a0f9d51308e9008617680af00da2c4458980210006002c7378841109612b43f98a411605008603682ed015e0bdc5748b1309662c4426b8a2f0eba2c3c13587370b96441c300862313b2528ca31925d23164d64839910b21ce0fd4348802080db0bb4057806d077e07e40f98003024a12d4737884110961e5c3f987bf025e0d5c520808908ae345c2d48c4483e70efc0fc84d1000628bc6af83fb03e612d407d8d42877f0efc17282f7145e103c64b83fb09e6016c7288e6f058a0aec4208c2f19121e5c1388b7f139604dc3df920d250a499464785030b764732279d5130a6a3222207c2f7145e09ac17b84b5272e16e43cb82eb058a2104004805b0a9e544c20743bf99324e5c3cb8a2f10820e5c6af406d85da02bc1df84f303f20b8c09282f709ae28bc3ae87370c521e3400186791cde210442587f306ae0b541718ea300da059c62844f385ee) (q (ReplayFast.packedGroup 6 0x3240108079006e0084064937500f20bb403841c18002131a038c2a117ea11dc2598bf317d61a44398910507420f9c44b889b092e20ac3da8443000249e40388ccf062a1b5c05d9564806f00dc064802105ea01e20dfc4df1d4e16ca01bc481006d061e1f7920521210146172885900a105962e6809906f5055e344842b0d8619d201bc037022f0bd406440ed8b060fd432040378042032401b807985da2fb201bc021019200dc1768bf317ea2fc423b8beb0e620fd423f8be6806f032417680210192082423b8bf312062fc45f5951317aa03b40f281e117d20fbc24a883f108a210c1c287d30eee1dd403c8b810f0e16140c2939d037e070420d857b0ec200dc3dd816481db2fc45cc90b303c22fa2064c02100da2eac0768d0101920bcca818cfe8193032403680ed02863402064c06d1a1e00845d584d313022c0408b8c8703f203b468084b5001221044228797230e20443bb86270192343468883fb203e55bc66791051cae1a1434786871a0a022468385bf0b823a4c24483151a06160c1b4833d0c7e1f2c434860e819301b458087410c4e29448e28d0d019230f42c2863f0c0210fa076c06d004203b208bc06d00422eac26984b5272e1e5c42080091a12249423b8d0681db0bbc5d540af869a1772036c06d004a1d1c216806d004a1d1c81c8143145e09a4355849c80db00940368021015e045c17780ed022f2ebc1718481176e39bc42093d505d62eb2057c02500da008405782ef01db0bcca358d12815f2ebc0578b930e1a03b45dd874309022edc73788411096461c3f990eb059a16fc5d984210cde51aca2f82f881db211c44d82eb105a2eb47379513176d02be5c98217156d01b6012806d038e34cc01082ef177d01b6010802500da0c840f882ef09a634bc76782b880db2efc35482e5172601b4a95848117662edc0d18ea480db2e4c5dd90b31d9e2eca021c3f523f100960368043004200945de82dd09a612cc26e88411d460bcc1388d20804b01b40a18021008601b405782dd096603b40fc80091082045c0ab82590049055e0fc84b300120bcc42288111082461c3cb82dd004a3a8c0978e572326094413880890b7e1a1461f8d1f160655bc68b84891d26345418a820e822f07e4259800905e6210416e9187220a3a8c1388d1881db0084021806d015e0b7426984b309ba2104751827101d9039e1fd8730815f050ca7c8ab705ba12cc5dd904b172607e4004884110861dd40128ea304a209c45bd8bad0b0a1b1415e86f480db28bc021802100da0884010804300da0a640108043247601b426984b309ba21043cb9187015e0bbc171870d09ae1d74259812f220a464c0448d290d0a170c9898489188216c46898585057a448a057c4d30e1a0bbc0ab406d975e2eec91d80af00da2e4c17182eb175a09c4a898bb71d463c2a036c06d216605b2057c70d177a2ebc26b8bb50efe0e8444e84d10fe62edc38281168087008402194f9028602bc0738d6109a60b7458983fb092a211442187770eea4e5464d82f31a464c846b08d6305ba31442c292b50b7e09c497b86c10dde1a14149819b02ea0552073c0e702861d5402a84db01d9039e0c382dd0e8218f44ea825101ce53bca6982f3031652ac0f48c3e830f050c4ea826901da041616e834913a903b626987a5272a0bcc64440af977e04145db84d101da050c7b48ab7015e2eca076cbbb020a2edc2688bbd05ba1d044ea863d02862adc0c393951726294412894ef01ce2ecc5bd94d3012a16148919099036e03b2082c12117761d0439b839d028618045d98187000627e42e68b928087010c010810506420bbc17980551a2504165d78105177d045e5208bac820b0bac02a8bac80870084082820106420a64177820905ca34c469584b51cde210442187970faa20a43ba82f31a2609c44e58d290852010c08b8d270b4631041a5832701ee50fc1ed92f6869734ac694842911510c9e3cb839f025d045e3e78c5b08e21a146208585022e1bba021cd13139634a425a82e509a6322c15c812f252202240ad93130d0a110c18a84cd09a607ac02187fc8413008491d4201975e2ef45dd8bbf176e0b942688201096a39bc420884b0f2e1f5441487f3025e0d5c520808916f62eb498985c313961a145c99291176a42cc0ad8429176607ac22187fd099a0822100c4d117762adc20a82bb058a2eb45bd82710b464e545c9410580420414100432185de34ca15ccd27054a322a082d513020901e62db825327be4c6443d856b0d4201e2082c2f302090a661778d2e84430bbc6984201975e2ef45dd8bbf04022ecc1f7849510961fcc5209513175908065dd8baf2a262eb415d841503c22ada0abcd3309661dcc0ab4187956e0fec5dd41579a5e211c645410585de344a036c5cb234a216c44d840d071202244168fbb092a00ee1fa8bb0804304e401d802100da04ec680406d827601b2057c3f1096203ea036cb0500da349c04a83f1077101b609d806d160a12d47678d33015e07e40ab84d10b2e34ba057cb05015e322a036c06d1a6634c458284b5015e322c0fc84d100120e844208d290f2e461c6679193020a395a057d04b145e34ba036c2e51a6212d43918d2f015e322c0fc8c5b00121a14421877500da4f8c68986c520161bbc620857926a902be0578b04822313341de40b7a72e326201dc1390075) (ReplayFast.packedGroup 6 0x80c5cb81f71739026e04d80c700be554402a82ef0ae9026e02f814f05de134c25a84dd10861dd442080c700be0b9409f8cc91986332c1248cc505e632c4138809b2626425466095210d0a30d41de8585064e1bbc07b86c1045e0aaa124c0c72a2615d2063ca2f018e053c02f40c784923a3406384b500be0bac185951301360dec61490b318190dee1bd8009092a30741f78c0686f7210442587970fe63a9484a835717090c2e17b8be121662f641018387272a0e9c55d4249818e092402f42a997e6050c56542499d1a04fc5f8816517d2080c1c39395074e2af2063c2ef00be031c25a84d305ca1c8c02a811b0413137442087971d4a070209fc7410411031e177805f029e134c09f9395018d053e39d86a9069a1dac39b92b1043d031e0638143096a134c26e88410f2e3a946e5809b05e6366a063cb39018e038209fc4d3272a017ca4084b509a61374420879700be04fc0a1814f0f3e026c56d414f90821e5c75288430eea050c172824905e6053a124cdd101360bcc6d0414f874e366498992f7212a1a14360814f18cd07061798d98827f134c185850901c2031c1dc809b05e62ca2063c741018d017e0e0805f027e28bc7468ba5156a050c5d484d70492134473a8ba084933a3455a90a5074e2e7209fc13f00be092408d82ef09a6330c1d08ccb267615d2124c2ef027e134c02f81c1096a137442091870e261a1412481430a960e9c660424995de0bcc76e8aec827f017c0e08aff02860bbc666405f945e3a3402f813f267e070412484b506f6050c26b84d11cea0aa21bdce8d267e13744209187108e0e9c605434b874e2fa2124d33f15922b04423889b105a39bc217862d005e21ac55f413f80be07047468c2b159a42cc1d38c0e80bf0d2c25a84d309ba21048c3837b0e261c5434285bf00be050c127813f278a078630f874326760924304413f896a134c26e88410f2e0bbc09780891d4a093c26984dd1082461c38a85bf0c3e04fc0f083a105e6108479d8d9b0cd60f0c29d830c827f187c1278dd308423cec33583c30c4a14ec0aa8ada80bf0bbc1a581c11d1a135c09f8e8d0236017a1bdc4b507c212d41a581c11d1a135c09f84d309ba212c3f980e116ee0dec08d8b4286f7290484a8b3286970f6425a81c107c20bbc5a182dd069603842a2837a86970b74269874729ba0d2c179832d04e252fc999888f24e90f8626984dd10821e5c75282ef02860e9c6ea43d9896a070426984dd1082461c17787130d0a3ed442383d902860e9c6e843d9967e3b741798b2e85530e9c603411b85ba046a104c143018e03820e0c0dd038247ec43f41c18382134c9ca80c3038212d426984dd1082461c07080c705ba0bcc269874b0a8a0aa419641c19d1a06ec06180e10412543410041bb973e2ea45d383a10e6206ec26883fb173a002c0e08ba48523461c996829086f70bcc599405f80be134c55e434988ee002a154ccb5220a32ea146cbeb07422fca104d487041107a604a8093173906960d2828d1e6106960d292c920f906960db84c32131030e51780c282371d2caa740e189ae3a340a5955723ee135c746922505520f6494f81a508ee122400585b103d2536ca1491e707c211dc00584d1077e122426b829502360b6c90c868528c6114c8078699084a291c32b80e1069107a626884b509ba21048c381e8834b3a3426b929f244a0f6420781a506f610543168d7e882b504419b440faa7616aca76850d067a4fea0d2ce8d07b20aa400584b509a21374420918703d2135c94f9225285206941f0c2d529d506960c881a5052907a60f482f318c6317c8d28c3285533a3426b82712666489497b82a926264a44a9086770ae61fe40a5801b043e23921edc12908c90f6674684d7244a21fc000954e834b52c400981a4877f1154a41405f80be2d021dec4af1cde10a481d43b988be2cda1cfc7290cb21cb2196cb33065a4e4465e438d87f60fd45a7438789a20e9c02d4385a82e04ba117c27105ca4864923822f06190dee31586dd0e710d861c4883283d32e340f48b78869f522c420434d8e76397a1a5c747018d0d2680f8b4e867b0b5413a821f0469031e16e91da8187135c738402389920e2406380c300460e34013432d9b760fec5994321908e413c56442a18e823ef2038c2a129f201c2150c021019201c407382f505410b362df922e85730d841f042a185ba30740a1802f0016113c0fc8ba1216624e4a8d8c0685331f5c9ae40e780e253e40734221a7263a92073c0c905ea039a10bc3930c361e5c8c38ea51cae2bfa073c07101ce00840a18003042e088414c8ba52ade2ea214cd271216630aa110cab521662b2210bc00313aa1d0421f82690e6a1b5c10581ad2755039e08b8071004212040a194f90006039c5608b9d1816412c49c8c0f0b7e1d040d6902081cf0e74001847f040211dc10b8ab5174a2e9c0738b9e842f08245648acb15862afc1fa873084130cb4a0c8c290d223052100cc2b159a171c5d441e9908e2e42038c0c905da01c40648021111501c624080c905ea01c20f0c3a11b9501c606482ed00e1071e3f587f120224faa038c02100e200dc0908bf508ee2fa45f98beb0377441444b882b0d2212c439883a1201a457203cc74308420e2447d861d24f230dc06383dd0d920c1c03c40bb8f2e461c0dd40798176199a038c0c905ea))))) (q (q (q (ReplayFast.packedGroup 6 0x53e2f385d0825704ac088413f88fa337a090c4d116b611f45ac40fd891602c2076c2b70d8a1e3a058c13901623a34010812101da03f409d813719863774059939708761edc6ed889d2a5246d46ef40ed827203b42688481090503b6058812101da04e4058812101fa106409d94991bb5048674680b10272048408d813f004212d417685b905823532090c4811d1a02c409c8483024204fe1768c908243134408d841905da52646a5411b85da2c22076c13b198502c609c80b1027604dc059811b01da470c08284811be654a4273411b827202c409b80b31d1a008424091c3020a04441768d63193210eca948d5e82230bb45884105aae61e5c42088370a3903ae160943c816304e4058848309a239bc42087972ae603aa058c111095e04e4092805505ee016c26884291cde210442587970fe655cc3df93950042328c08d8cad074229041ab80b1193a30c426681048237008402a925b05d63272088c13900aa00bc73788410f2e044409d84fa822304e40178e6f10821e5c08895730041044609c802f1cde212c3f988410f2e10a426884af024a0154ab9812f15d6026458d82eb162a496c59283a1164e13341ab8ad3020b204c94d936f0706200a07ec13b167103b6746802081d704ec02a80eb162d03865938b23234a2baa062cc2b07de303a061c4f30242124a060c40d0177008c02fc127086621b202ac4b501c20314060827f00be01b405d80c300aa01c4268845b00421374420918705da2fd47da884717d201e45f840e18182030c13f805500be01c4268802100da3b3c26e80c790821e5c1768df6818b09fc02f8021247603060a1827f00be01c402a802105ba537406280bb0186134426e80c110821e5c8c394f9064103163a3876b03e20d3413486ab01f903069ca8acc817709fc02f806d01860084063827f00be008426b814b018609fc02f802100aa135c16e874701762ea413f805f0042030c03884d100da137442093d501c102ee55a86a9027e22ac0888b9f03d202b4248858f0c710156062827f00be008406080c3096a0154038806d001221043cb918705da03b45fa84fd108e2fa405d8bf081db050c13f805f0042030406184b500e200244208797018a0154268814f272a543456682910941031613f805f0042030406184b500e201b45d480091082461c8c98685018a030c13f805f004201b476e80e185e22e5a060c4b500aa554c2df827f0186017c03884d1004201b426e88450eee03041768bf309e612245f880ed17cd0306150805584fe017c03884d1004201b4061805505da03041468bf480ab09fc02f80710042030c73788410faa1e5c02a84b500da0b940708ea5025e0bb404480c117d62fa41788bd504e2523c948868502b60ef40f583150b7e475425485bc81c309fc02f802100da031e0a180c585da2e62060c14300ab09fc02f807109a2008402a80c301824e545658ac307422b32060c27f00be00840dd8ab480ab030402a80c105ca09fc02f80710042030c73788410f2e1c8c250939702de53e45cc40c384fe017c17a806c818309fc02f802109ae052c060805f13aa041413440c184fe017c03884d1004201b417a8e6f10821e5c060811b272a2af41ce84a081830b9413f805f00422ad40b78ba517320fec3a08737035a1804503872680bf017c24580c1018e0bdc06140c1945e3a3406080c700be272c07082f7018a1e1c24482eb17ae2f841fa8e5082df0bac5cb411b82360bac5f1411b89a212d4004939510960c3c55d40e18562031e060805f1d1a031c0a18b9901c22fd499f834a81c3050c25a80dd0552272c23b8bd517da1b140048a2f108603145f884890eea1e1c3c78be6818f06340608e8d018e002c26880e1029e4e5408d8abc829f134425a800904024e54420889f159103860c680c7001612d407080c11d1a2ea45cc8ab500120b7412288410f2e461c75187bf0e261c5413a8b9d0d0a080a060c05f09160bbc02f80c11396053c0a180c2818303040a7816f0286017c2ba822f03be12d40a784d303ee017a117c24f09960b94358839f0721030602f814f028603042ba816f09a612d427981df03ef137499f824f028621048c387130e2a1a142df93c505e6366426484212602515419c41df85e636920b7c2ef00be053c0a1816f1396030a0b7c14f0286134c25a816f029e050c02f81df09a6137442287772aa616fc1798c571b42368c95a848907ea365a0efc05f029e050c06281f70183091c138818f25364ccc9f380270182077c2fe41f7896a134c0b7c1f709b9031612386b12aa63a8414d8297278a09d4139816f043e16342fc80c483ef21048c382ef05e636846d291a51961053e02f848b1d1a135c9dc80e109a60bcc84a82250236053a0c6c47700bd053e0c68e8d09ae4ee4070909503ee21040a784d305e6461c3cb832d272e469459741f781c242540fb814f01c2030c420918705ba09141798cbd23263a8c72b868504ea080e2df82971e7605bc0158193067907de420879701c207dc16e854510821e5c1798aed0f7e32ca0fbcaef0f7e33020a7c05f1d1a135c063813f876a052a063c05f0d62038414d8ea1052e4f1413a827302de087c0c09492813712cc2578ce880bf28bc04d8e8d018e12d402f8ba5029e2e9c09f8b9903ee2e84004884b0fe629041ab8b97212a2de20fbce8d2a26) (q (ReplayFast.packedGroup 6 0x7dc0588b39020a0acc5a040b180aa01340398029096a032c05884d3035b4e4c17a81ac83ef2c5c5e180cb022d06b606495731a5104fe2c1840d071220443bb863f0c8218042df83dd086a0cec18a8368814f013491d4029809a135c0a582ef00e6013406581ad009a00a403980a7019654a41768bb3267e2efa05dc6d3174d029e039804d019606b402680730052032c09f402980e600a40fb8421009a05bc05384c90175029e053810503e5029e10187eb130e0bb405342038f2e55cc0f941f7819601ca0f8cbe323662f920f5c797051255cc60c402980e6013406581ad019612d4026816f03d607a43f587f10f2e461c416957303e230540048029183907c620681f1099a02ec0f9c2ed176907ae2068389019612d402682b303d61fac3f88797230e20b40979573011207c460a82cd115907c64238c19005239bc61041eb856610344c382ed175a2efc1a191c300462ed20f4c2f9058205aa0e0c5e70e7a19b203cd37500f104ae1f880fa824304845cc8aef1982332426989710f7d048609084d302561ccc9c8412b966e0a9459f4121896a04ac55e881f0f6e4e1a062c489166901ce02684d700e6052a040c105067d01ce02a808100e6031409084d311f654a424584b50376330464f8ccb199a1b4c9b28cc5113611cc4168819197d06ee26984b500aa40f43cb91871d4a1e7c6b893651ba904860628073009a2e6447d952917d24cfc5fa40fd88ee2fb2062c2ef01fa01cc02680c505da2e4c99f8120818b0134062816d01fb020424480730102105c11c862107c6034623b8886818b23ec039c0d1018a134c03980fd199237440cec4b5044103f603980fd018a03440bb84d3054a20e20bbc2f5191501ce06284d3096a13744208797010213240978089081a2564726891325e601cc2fb40fd896a031426980d109ba21043cb83a701fa33247528dd081fb0e9c25a80c509a61374421877510821e5c068805501fa330464f90a5199a06743cf8575066e15043608177186906769ed857481fb12d426984dd10861dd4420918702ca211c6b88dd501fa374c1798d99066e15043608c6702ef161416186f481fb4f6c0e040c5809a034425a8bf101020314264840d00524bcc5f686011cde210442287970eee04bc044885112b2122c5f385bf17e60fd430b4073841601cc21840d182ee0344177804d035a013409f40d182ee0204177804d096a03445d28c0b1d4a1e5c4208e6f0339034602a804d01fa06ec5ce83ef092a210442591870fe603444c38ba9172e4f6c7bc8ba68377015402680fd216606ec3f8882d1cde11dc60341bb94920f242a08b8482ef0bbc1d3804d02ee05a20cec477183905de1d3808102de05dc0ce41ad85da2e4a0cec04d1cde12541fa836d0d9505de026884b0fe60bb417c82c109162ef20b7c2ed0191019e026805500cd053e5cc8bf121662fa2095cb9917e22fa404c8518814f2ef4a1a8bac8103013402a8081096a029c03384d301ab1374420879701a9019e5e18beb00ce04143cb8bf3108212047378bec81ab03546619573193d035675284e31b9604346b840c597322fa40b28bf0814f0bbc0538081009a031406a8b9f180a4cfca948c1881ab01348e1810501aa0bb4090d529177d03567358da90e7a30b2062c055172a2f1c176933f019251c45e940a785de020425a804d0242029c73784dd092a125c1f380d50a3a470c062812b027e2e741f78ba4827f0bb45d990b3177504ae316833723ee0f8c236873b183d048602a80fd979e2e548598bc6810323ec04084b5009a015426b80b109a613744208797230e0484ab9812f1bb6330c044884701fa377a090c4d309ba21048c3879700aa135c6bc8c9f108e04bc6be808901fb133420686b90566067478191de81632f0c5f591c3020a2fd41598bf281030bbc04088fb009a12d40538e6f09ba125405880d5982a30441fa847f17f102c6ab981050f2e1fac4c382ed016212045f18969177902c61c38bb6814f210442587970fe655cc4c38bdb14920bb417c8b87176a0b040538c1681030bbc0268055172a020447d8bce81030204737842f179611fc5e240819082212c8c387f3108e0bb417c8bd305d603245e0867f17a20b142938b7c80cf55cc5f5404d827601540588139010204dc06c802101aa54a41748067015a1874a4a9499024a122423b848301fa0f9c026815925be1524219827b0a0a1b8c93183350ae252bc22c404d8c3a525400b816f0c6a1b7c36c94af07ba45dc01584a5065e11642a3804c81fb134425a84d910821e5c09087bf272204fc52540818162019c09c808101fa019c09c80ad09ae02c4746826b004204942448477084a120c86890f91f0613447fc875d22f60a1416082b721ea08940a8838f0ba9048626884b509be21043cb812107720bb413b812e80cf04ec05881250a5202c409c84d71d1a00840338125099221b474684890916113407a875d04d643747fe82852215019e09280b1086213244368205026e122409580d500ce0f9c39c8e8308b904ae74681390162053c0bb82b3024a13244368433086208142418055026e122422680b300ce1ce4360812b271a02240f986810e3a05ba095c02109a212d426c88411086212c3cb87750fe604ac59f8b41166a138c2c1878f031b0a14377406787120f4c10585ed00cd05be28993c71e25) (ReplayFast.packedGroup 6 0x476c342857d1871005e26682e10ea23e5c8ed85bf269a30e43208579034900560078015002e020402a80c70032041401740c783a6134c257802900aa32bc17a80c92152093416889251082461c38a85bf03c1020600b801503a600a41828116805f134c1d08cae8033015465691c319f9005e00a84d3095e005c0078015037600642698055195a32ac57583fb05ea18c40648199195d006600a81d300520bd48fd80c8802b01340078055172a00a4ab981050f2e2e9c4208e6f0cba2e82007c04d005206ec00780191dd6015402680290376003c00a801909a62c7425a8b61005e2d7c0408f69088a2d8a040c14f16a100be5b084d3054a2d441ce8b63247e172c449401995864e5c3cb8841072e53e460a4015801e06ec014804d002a00bc77594f9003100be561802f29f22d7a017c4d306122d8a00ac02929f200a40078015009a3bac00ccc150832134432e8c10802b00a4170800f03760134561801516be42a417a8b08802b134c152839d16a1003e070800f09a64e5400a80550032003c26981bb0102070200cc00f1dd6015401481bb002a003c0e98b271646211c44d882d1cde1974017400f802a003c0dd804d00aa031c00c8bd320962f3a063cacd1572043418981ca802b06dc0dd800f018e074c00a41b78376003c0638015036e041402680291ed212bc2488c0d07e20eea0dbc1bb001e06dc06341cb88fe00ba0dbc04d002a00a47b48323015a1d540868f64802b00a47b48755009a01540db84d3272a00520dbc0ad00aa2ae40498bc708220fc47d040c7836e031c0268055039e072c0e981051851072e0e581b6839f072c7758bce83970fec25783ba836f06ec0db81d30052013402a839d002906de06381bb009a01540db4199aaae00a2063c491001f013402a80c7001e066477581ee8333003c25781c4801f031c00781bb009a01540cc84d303a6070659283a1164d06660408ab8818f003c25781bb0052013402a80c7038206647b493950776134c0e7419980aa01340e084af03320eec08281d307f630a20e0c4af157e072c58c40c7895e06ec0e081c500523da40268055002a074c06341e39ed21d541db833083a712bc0e5c10d0339031e1918ac1021a031a0e0c4af038207161fb83ba838300a425781bb009a015426b8741073613342128a47015a3e8419184d309b221043cb9573002906de55c8105159506666c18b19178a134c20c4165964e2c8c4ee8b18801f003c070d4f90051005655c814f1635003e0dd804d002a003c00cc4af021a470c0ce8200801f00a44ea80290ea20b8400a86e503760bdc26b80e1001e00640e981990d361bf40db8e67084a291c0b28004836f185420e419989ae1ca40cc84cd148d06663949033099a10920b2d159200a066488d40198ea2135c2c98709003210945239032801f00a43a882e10dca015426b8eaf038a072c0b28e67084a291c7a7913d218a003c8ac41658a861272070c1bb04d247ec014401789ba55d44204015837600542408055001613447378841230e4e54070401580521d44170830300521d4417081bb009a01540db91db0192005417a8164802b06ec0db80290ea20b8426680190e521bf484680290ea20b8426687290dfa06ec0db80190b26142c28691db0dca015400a81d30ade107200aceaf038a4dec00a801703c609f416d8ed31caa3afc0078e94836f00a43a882e100aa135c90082690cfe109452380ad000a3d3c88d8fa1036e43a20ddc14300510676269834f09b905965e78165178d05de3488394829f134c0ce4121a96e2fa46b88dd31baa134c22240f189a2134c5f640a7814e376a06ac4b11d4e137c1f88afa818f12c41f48317018e210426c8499092e0e8a063c8171052126a060c2ed177d02c66158c1500e62f3a053cdf100e7295c7374067982e1b4c5e44029814e030401480730196019c05880c7037605da063c0290182019c24580c6816300a405880c100ce031c26980bd024215d2063c4d3096a015406a406780e6032c06084b5005201340338baf018e002407e40c1809a48ec058802900e6053c06080cb044a187420587c701e207020a7c073005203040334121896a0822062cddf020a37ca058c073009a00a405881210196053c26982f51a4e322c1528d2e816300a4039804d00aa02c40628cc917e235e46f884d32386376c0608220818b02c401480730166013426b82390492134c13980c505ea322ca138574818b10ec5a189dd018909ce0268073005202c411c80c189920302124c04d00e600a4058823917322fd4423889b091220b42178be68473015409f8239193e33348e18cc2847302cc21d822501961c6a112c117044a08be17a8d28844b470c101c2f51a6504fe5e18beb23862fd2058c02900e6013402a80b119922fc46bc84d3027e376c1018221a72a2cfa09fc105056637ba058c4cd071212d40148073009a02c409f8b9909a6080c577857507f60bd42a484df191621040c0879706560cdc0978681054d080e26680c0827f02c423b84cd071212d40148073016610ec09f805f03ee016c17980091652210417a8797160a04bc19b818101121a0419583c683ef1034011413f856601cc059843b016211dc014804d157a2fb45f984891cde2f9c42283f5027d02c601480550162327c66181050566332a058c02900e602cc02680550876))) (q (ReplayFast.packedGroup 6 0x177c0fb814d25e618a410583c105ae1a72012c00f264e003c09c80370d5a00ec0218bf5001e04fc012806c8087003c09c80370d5a00ec5fa80a31e7212d442892070a522f9c06385bf01e22fc40218714807700dc00786ad027200ec05dc0fd018100ee007803701463ce4356813910a2481c29480c70b7e00ec26887b0807712d40608715113620b426f82ed00762eea01bc0bb0272053c5f88be9006e061c5fa414f801e0bec00040bb827202ec00b80fd83e6470c0b740bb8272030401bc00f0a2e000200bc48b0003003c993801705ea0002012c9431e1500060008025028634c2012c2ef002f050c0128001806e032417a8143002e00dc064800f0272000412d82530176003c09c84b500120bb4420884510862f0c5f88b81230e1ddc3ba82e30b0a054c3568be907de4ad42df955317d60c9c1de868526262f543c386c50de9000600b8413006e03240078139096a00040b78bc317e20b8c0368009108221148c3877702a61ab45f483ef01fa2e0443d93df08d21654350858100a103f62c292b521de0c9c1be90e0817701b423f8bca8003005c209800f006e04e425a81ff0c3a05bc5e18bf500da000400494a7108243e48088be8806f00dc17a82ef028604140078d2908ee34ac17986d31a26038469940378286005c09c8105017600dc24480168177041409c84b5001e02ec004884b0fe603f41768beb01c2053a07ec1e9175d030e0338c18817712d409c80090da605945fa403788fe304200bc00f264e005c01b814305ea0bbc69240378286005c09c8be705da2ec200bc00f264e050c00b4025827205ac5f94017802e0094698813905ea2fca012c017027205aa00bc0c3002e09fc01b80bb004a39bc420918701fa0bd40a9c00f02720b8c0bd82ed23261a14989814f85e22f5207ec2f51cde210c3ba800f02720bb45f8858301fa2f54362878f0dde15b43c340fd89ae272c2494017818604e400b80fd05de045c25a84d309ba21048c391b5040503f607e849507ea05a45f840fd9082461c0bc8bc3236a2fd200bc15328e6054c0618139096a053c420884b0f2e1fcc0b68bc317e218dc5ea801701f905b652081e91781053e007849507ea0fa40a7415382a60bbc08b800f020a03841174153801e04e40a98bc3020a03845f5415382de003c08280e103e5030e00784d704b604e40a9806d004a030c17a8e6f1082003c4a1817a82a7054c0c4816d05de063406482f11ac9063625a84d309ba21048c391b503bd05b609c818902a6003c0b68bf5178646d444d80c7105a3ca4090416d801e031c0b68bc117a62f1c0e38a4082db05940b68494831307fc0074153945e054a0bdc2ed17e9054e09c800f03fe054c063817a82a7003c0ff84b509a613744208797001e096c25a84d7025e022420b861d02a6066c3c6866b042614f40aa417b82f62fd45e1813f0da603f20bdc17b02db0fa40b6417b892a05e60b781659082461c8da80c0829f1ab460540e798020bbc6e340c78bd6481c06340e185ce132c334823b05ce07f206ac2dd0755031e210823280bf132402f40bb88b6039a012c27f004902de169863c8103049c29740718192342a036c27f00e1015613f806c809b08f40c4402f85aa1022014c1250ca1008e1bc8a3480330a740da400f805253e4026802303760064017808109a6003c06a88410f2e1efc10b400f80460134007802f003206ec04084d3096a01545798cdd19c2328c1fd84df10821e5c8c3812f236a122c8bd408197522e7455a956f174900be00781bb01360d24040809b005e00a4007802300aa12246508cd50da60bd466991fb19190206017800f009a008c2448b9a805f06ec007802f01360d22017c02f096a00a401180551cde21048c3809b010253e467d8fe919f10206737805500460134017809b01020bcc1c488430eea21048c38797037612d400784c907ea02dc2c180c72116333c8d985bf0112045c05d8c9c818f32bc17a812d19360cdc360818d0de902de179838909922bf467e8cbb05ea422c66780b70b7e022405dc62d078e3cec41183290459026e00784c9073600a2040cb9501762ea2011c00f0912008c269800f005201540dd8081005e4e5458c8b4d018e026c7b4814f1689031e2698b4b054a2d14063809b81361b4c1a440c789920e6a04dc4d3272a2d3a040c0230376134c0148055010200bca7c89dd0e1a14cc25a8165088a2dca040c0e10046134c29984b50376003c02a802f00322dd44708b2716ee0a941c6858316b6137c0ce84c91082211408581070c9a20443bb8089011a02040d4809a8103008c2698533037600bc00c8b7700aa2c9c5ba800f0b622b9c04093628137026c18a94a12709026e352836a8103135c757934d02f21afc0bd8fa500261404749847706a2291c212865680470384011402f8916003a011c00f091206ec02684b500462b240e28bfe804700640dd804d0046300c8258abe804706ec02683f505fa080200cc0290c26003a00bc3f509a22224076401587121324206805f00460ae2007c02929f2003c0268015173e06ec57a84d300aa00a467283fb002e026c17a84df1082329467491872366339c8fd8c90802f003c00a8ce500520b8400a800f03762bd41fd804d173e134c02a8ca5096a0bd426f8c911082211442187970eee1dd43df8cd7099a005c673874110ee) (q (ReplayFast.packedGroup 6 0x4143df8dca80cf000c007405f89f62ce202ac0e11651014617780c0809b013402880230002003c001805b0da6134402f805500ce12cc09582ef1d1a3032033c00f0046000c02d82ef1d1a03f202ac05f009a01440118001001e000c02d807304fe0bbc02a8e8d01850156007804d0046135c02a405f809a01440118001001e000c02d80730da6134425984d71bba2d040958dd300ab076402f91f70eba090c2f58ee1081615340c0404d809a01440118001001e000c02d86d309a212cc02a806705da04ac6a1406780a2008c007800300d6016a02ac067024a013402880230002003c001805b00e61b4c26884d700d60bb46a682eb1a420814841878d093e01546af406b8da60442033c04d00a2008c000800f0006016c369816a809b01440118001001e000c02d86d31a62008c0008051001e000c02d86d3168201cc6ee84d1096604ac6e984c905ea2fcc09282052106127c6f785eb009901560928431071208142648549036602941e386df02910146007805100ce01541768e8d1ac5019e028805505de30b202ac0510046000425a80230006016c160943d0011014601180511a663a34011800100062fd40ef80511a66016c25a800910821e5c5a1827f09ae04bc06287bf01120484730942680a3008c25a80010006016c011800116860bd45fa800910821e5c26b812f018a1efc0448dd50912132407a82050eba13948ef404d86c203d2011c025004500ee01d862b086d008e0118e8d0046003c001802f847e0b7c8fd83370c5a00ac464809f005e1e6201dc1d9047e0b7c4e48f39109900ae0ec823f05be255419b862d01ae23244ad804d29d60c347e785f10141008e0128055007600840118741019200ac00791c503f2000c39b860100a239bc422877700ce0bd45e38ab917a22df41f891b680cf00ec01094f900ce2f3a028c7410e6a1cdc31480b705c2014433c81f513a9019e01d811680ab0154011403b804600ec02ac517001d00ee09d80250076012e0fc800e8077134401584b5004653e401d839b0996012c17a81bf10821e5cab98ac30f7e3012025c4d1096a02bc05180fb017500ee26884b5004653e41cd84cb09ba21043cb812f2ae6383404a8b5e8057008c3a087cf0135008e09d800f018e008c0128003001600ac064807300aa12cc268812b00761d1c45c806707f6137c42a8841108a17042e28797230e0a244bd87d3199e46748c981830096024404581070d1a4444245831f188e26743fb87610ebe15fc03581c280cf00eca7c848b006d00ee012800300161344259812b019201cc36982df29f22ef46a18d5f1a9a13241fd84df2116210442285bf0f2e20441798ccf091234840448d37270a0c54194820f189e094410a82d503ba0554156402b819201cc36980251622122c584402381da031c2598025001e000c00584d129f2008c3a3934b1172122c94a842d29561c0c17a80b107f6137c42088450fa612440f781af007601cc5be402389a212cc09582df29f20bd408983fb09be215442085bf0b8217143cb91870336333c8ce9193011202440458685004604640338bd1128651f414a8ed902ea09d4105802b0e6e1ce42b882ca80cf134425984df108a1ddc41f83a10af61a1c033411991ea3b7417888fc80cf1db427f8835243e0f7a011c4d109660fec26f8841230e464c3428797199e0224422881110aa16fc095827f0da601cc0338c0d09920d8474987a118020c541958329041e2e3c1288f390045044e25982df18521b4c0048bcf10823a8c13882f117c103b60638025001e000c00582f501da2ae425982df00122104751827105e22aea076c02500e603f42458ac2818f0094007800300161344a7c80ed01922c4c6b08bbf07f612d406384df1a9e210442287970eee0bcc3df812f1a46351404495031ac6122469c83890b06132428786410c02054a076c00f027e053c07682f517a6053401280030016134409f83fb096a137c420879701da0bd45e982df185a059409784b505ea306421484d107f6137c4228777185a15ec4218775107e20c4416892d0122022c7808be50d8a055c8d492fd0232044c3b7880d2492143c2c186030c82215c29584fe82cb0094001800b09a204fc1fd84b509be21143bb881110821e5c07682f517a61efc0978c0f01120e2426488511806160c32085bf078e51f418a8167041e2e42076c3fb004a000c00584d1096a0bd426f8841108a210c3cb91870eee1dd43df812f2ae6303c0448c1907121324428848b180630b428780ed0b0618040f8864102a71ce44ad88230b7e1b7c35b802a829f009417a8acc829b1d1c216413fa9f20bd461540fd959a1b4c56540f1812600b2036c4b500d9031e26887008177350c32a8d3a81472c4432a8b0880db1c046ef40438e6e3ab43ae40258286000600793270001005e06491c31a51000600b80250002134c25a81ac806f03248e18d4a804b0bbc000c0010902010c09c8037001e000428b8bf5004a094c12d8bf1048203c48528be9081a01b41fa849117cd01b65f5800f0a2e2fd45c08baf11622f0ca358bd50ba6061486284912372213c0d540378272010c00780010a2e2fd4012825b17e200dc5f4847701e24292021c139001e009412080010a2e005c05d403ba30e1e5c5e48c15170e2f6c0f581830b0e112201bc0a3081a1324903805f1c9a) (ReplayFast.packedGroup 6 0x111c0f4426984d2005c13482bb04d2008408c42bb8576008412042db820a0b0403842d5858a050484a82cd85da08f2165c789030d0af60da82b3a67e05d2158c2910eb90aae0db82eb03e500960488024854b04e4993809105490aa607682a785e607ca152d3270272050c03c42a185de03b214dc14300d90a560fb82bd0359031607681bb2122071a040c0eb0102031213ac3cb095502fe0a982ef02c902ee1b18274816f02dc05d8bce816f02fc05b400180021922018c00100610a460008370851b000434f42898002141a13dc00121c509de0008c8084eb0004202427380023fc2043c001010d048e000812284d30004a4d425b80024fe2129c0012575092600087f4848700048f7424180022cb211ec001161908ee0008c94847300045dc423780023572119c001134908be0008b6c844b000471d422180022a5a10bc0011c7908560008e1a841f000459e420980023862102c00116a9080e00084028403000468e41ff800235aa0fec0011b5507e60008da683ef00046cf41f5800236da0f9c0011b7107c60008e0a83df000460941eb800236ba0f4c0011bb107860008d4883bf000471241dd8002389a0e9c00119d5073e0008de0839700045fe41c7800230220e2c00117bd070e0008bcc838300045f741bf800230920ddc001184506e60008ac6836f00046f641b58002373a0d9c0011b8506be0008de8835b00046f541ab8002275a0d1c001195106760008d86833700045904199800235da0c6c0011b2106260008d92830f000457c4185800232e20c1c00119ed05ee0008ba282f3000466d41758002331a0b9c00119e505be0008ce282db000467a416b800231520b4c0011895059e0008c3a82cb00045c54157800231720a9c00118d5053e0008c84829b000463e4149800231e20a0c00115c104fe0008c728257000464141218002100208dc00107f904660008b6e822f00045b84113800234fa088c0011ab104260008d2c820b00046ad40fd8002385a07dc0011b6903be0008e3881db000461340eb80023812064c0011c05031e0008b48818b00046c040c3800234d2060c00119a102fe00081471b1d02ee000813d1b1d02de1778d78816317fc2c540af8bca1c42053c1410fca08da052c001028a37b2051c46f0b6102861eb901c813f00040368139037101e600081b880db01b40a280738272026a036c001027201b4317814506e2509c9f6406d800205141b8806d028a01cc03c848b0002027c6c740798002051409c80730e8601e45e6934b288d01e60398139091600040398743028a01e40508c1305e64d2c6d740a180021d0c25b82fb2696192a03cc00100e61d0c0a291f700f24ffa04fd1c31c45020600091c31bf101ce0008073028a04e4040409b80023e1a040c00106e2020428f9476812300049f64081800219c203fc51f180501ce0a282ef0bc101b61778139184d01ae000814506e1019e3ba878e80c30ec4955405f800237ac6bb86951bb101560008cc7276635da026c0010c9237ac6bb82c318d5012e0008cc7167a35dc6358dcf02ba0fb4002404380022c8459e82c116dd00de000886080531d7400740258002218a011c0010a2100860008060802f000428a400f8002021c59e4009a4960cac014400180023a3404d400385c60f6c1389291266605ca000c0250002008404840018006526404d80090002122c00140018002005c74682ed006d000600b8e8d0006122c0118001001e07e4268804b00e6046a00bc00f0006145c099801705da15da00bc0230002003c0fc84d10006145c746848b002e0fec1768b12802f0bb405f8d4e8013026c0118001001e07e4268800309ae145c74684b5009a01cc24580a70012005c1fd84df10821e5c8c3818300860bc46cd40438a2e398c02181370686543c3e28158809b008c00780030a2e00040fc84d11be22d0c1fd848b00d9012e25983fb0e92137a004cb4300e62ce2001c025001e024402f804d0006017c048800f0046012c035806700b612d402684cb0012210442587970fe6261c02a82ed05f209fc15f87bf1b5a350c03f8c7a80ab008c033805b009a002442587f3130e012c02a406b80ce016c26884b5168204ac6e9405f8122012c011805f00d6003c02684cd009607e462d80ef0d0a020450a8e288103012c0fc808109a212d4026827f07f60bb417584df1082212c3cb87f305f20afcab98d4d1b6231fc03fc23d00fd02060d1834480d7008c033805b009612d400488410f2e0d14ab987bf1c1d017e6ee800f2ae6068c0fc405581c22cc2025c0250096026c026805f001e0154026804b013601ac7bc83f101c23a34404406b809a012c02a806b013501fe0ec8fdf05ce049409b80812462034c03f406b81c23a3423a40558096026c026805500bf003c001c0030bb10156026804b09960154077800e80ab012c04d804d00aa008c399849510821e5c035805e80ff1604396807f2ab101ae24a88410f2e008c00782f101c21efc6cc40558046019c02d804b0136013425a8009001e21043cb802300aa017e746843880ab008c1788054809700940258e6f01d60134035804b004612d413f800910821e5c02f83fb2a5204146ed406b80960134011827f092a21043cb805f001e21143ca809b00d6116c084406b804609fc24a88410f2e01ac02f409b804a0246011923a80d7)))) (q (q (ReplayFast.packedGroup 6 0x7cc09d809881f70aa409d80fb031207cc0db89870fd61e5cab9848b03b903ee06e802281330bcc0764095812a0aac04a8143022d025601d8095118e0a4412080992aa203ea04cc291030e3da417087550482066c05680990222050490082b502ba3dba088c29105c21d548ed80fb85e208f2077c20f05d6090204ac29104820a44175820e811b025404c817880db02343af403b807603ec03682eb035d02de10f81e680db00ec07d813b05e606ea01dc03b0422052c01d820b00d900ee0a180f70076084417a81ba8077088c0778087041602dc0888741044a46d4349889b28321ed40b987bf199e0354044803a84471d1c04342119d1a044409d82ed035d01b603681ae8417008407b8143035e082c17781ba8417008409c80f6830300840c04205804205c20b4c0210f7e47740cc41498b0a0b0c3784131809e068a078c16d0b9603ba04bc2c3042d013e0c485cb016d012e262886c807b053c0b3933f029100b6016803d0096066201ec02d007a012e25f85b8807b0e4c0f280dd015a025c0a98055097e03c408681e9007a21f4244848b0366181c0d6403da4a203740f28393015a015404b8f6d097e03c408681e9007a054c02792f10b7e06dc35381ad091206cc02585890cc63dda078d507026100f606e81e502a6025c13781af01e217349a68f84805b51140108169005a0bb40cc402d81ba07941328393015a025c1028153005a21f401e420585da05a60b48071057e042204cc093013208120d2c55b18c10686ab78dc882b312941c783410f79019e09d8e8d027211ec033802102b1019e7468139090211ec23b813b00ce000417c87eb0f2e0bb40c9c0712ae60782096c12d097607c20c0c19902ff07dc0f48883035904b63df812d033a04340f84171833207a48e181b682b30b34107413f836a0a4415980a480cf019c09c820e80cf00840cc80dd090206b4000800f88ee0a2c0f440099d1a042400482f103ed00260928139041e412c0db90b3036a13341c484ab026e04fc25d81e90862002434085ed0455002609c862f001e083c82581b7024a04dc85981b5099a0e24255813f097607a40598243000206b4049836100120ab40d983d301d21ce43c986c100cd04fe059820f209606dc266809303ca0e148c085bf07ce0fe43c187a103660c949324127824e195c400817e825311b41b78e6c824f195c093836306aa3d0a093cf3706ba44ba07ec1450549035609380d501f9049e07e813d05de302a08ec14501ef03dc564813d045d03de1778b3f028e08ba03ec07d0e9d03560a38dd081a7060c14881868157049c2af82230c65020e0b6815d031901a60fa82b5031900fe034803e81030b74948406986020934139406385e606e201fc03f0602018c11d808104c600c4148811100d2056c75c917d022640c4a51873680d3044411d8291046e172c0b4808300d23c542b481a128d60352041c2910106276439b4083834a05a2040c063007e5402031c30104ae0964043823c808f050c11e4043a312395a01fc24504be09740a380af0479009e262924a801b050c0928147001a093494f8272801b051c05582d30286010c1e882d9024e128c16b84a70252003418185bf07a608d40318027007e006c04180490f9a0f34023819303ae182c39689a101a6020206bc16f2386060a023c147008e04fc069ce9b1c8e0d6474c40478f0a1c2c2d8404381ae011c1138042808f00fc00d80cc8087035c0558047007e091411f824d07fe010c0a3812502824a7c043404380863914a9d82c8808f04a40938027008e5504066c2d905a600342df8211045102ae09380ab0286060400685bf05b20b4c009803f00361f34108840725c902ae1258227048a08fc12680ab049a08fc122824b028e02bc0a08e4325d63912055c147015602be18080868157128c0a08187045e03dc2e685bf040a0c947e540439c8621f4722403783061a440b6403384a20b7ca6e8a510c4e070c0df80ed0d2606e40dd91932386225c44c81ef0eea1ddc24481cb0b065334a6886ee802f0bb40e0400184d2005c01b800100420464162827b27320b32000c03704d2005c0009399006500de00b803705da0b6c7468042806f09a401b8017004204641178205058a42cc165827a8087005c1778042806f00dc0a5404383860b040df4037802e09a409b803725ee1ce41578231006500de1348137002e1b7c01b8681008603340698f3b02aa02ac000929b1d3a009c1678171148614e41d24043802e017c16082c5008609ec0b5405f85da0412021c269002e04dc02180370d02049401984cd04e216a4172920d24ca384c9484037806e09a2021c269002e017c01bc03702320b54021405f84d2005c4e580430002021c397811d02aa25dc1678e9d00670bb416d401782963a340ac820b04d2056436f81ad002e06640a5804d026e017c0e7865503d202cc1078737015e06bc01484cb13ea06d4340811d0066316c0ba809328460ab61f38008823b132c340838b0fc645e4168844d148502be12486932326506444d81750f6a09543df8ccf036a022408e80af02a9082e397861d001d05661348017029601341568279059e1ce40d68017033204dc02f81cf0caa07a42a481590c3a188c105878d01c213840b8826b0a6e075a02fcfb9292e1b8402f8427068e191215dd4e302e9017e0cc847700be) (q (ReplayFast.packedGroup 6 0x4e412e8247052203f40918043012205d2021c291008642cc10a4043827213040558714805703d43204025804a04e40f78063004a04e40b24025827211dc0ae804304c60214127802b004902ae44c80910fae02640f64077815605d2015c03101fa010c148803d00ee4c4c14b8eb9091202fca9d80ff20ae00aa05fc0fd0062093c0be801304e2536203bc0310086093c07e86b30d4601dc21180f3122608b203bc6b304e201dc0b5819100264bdc0aa86df0c2216bc1a887370cca00aa03bc6b3051e4bdc82b81550dbe18442d7873700ee1994943855500550216264803101fa0efc07c9000808703f40188173007e033c2448291007604e405f875d01ba16c413b912302b209c4999817701d605d42e5804322d60f9c2fd808501960e2415c4177858a0bbc0df415984b605640a941738436050c067416b9d724a420b2c16503d105760a1813902ba122c0b2c2ef03dd057624581e882b3096c14a414fa88a08da03ac35300e905361a9820282930d4c18c414186a60c6a09ac3532491046e1a9811a8007161c001412f86ca000a037c06f0005049e1f68002824b0fe4001412186c6000a08ec35f000504661ae8002822f0d6c001411586b2000a085c3550005041e1b3800281f7162400140f58b06000a073c81d01cd03bea7c80f4817700e405d405980b20692075c0a51685039e25e8176813b027439d808681b300ec84881230d2e07c2067c26701fa09b2064c0870035031e08e803a8143159c050835081870fac00140c18522044205ac2ef027205ea055c2ef02f5025e09087811d91020e092806703f501fe17680d900e100ae1c0812700050066010800d0032068c0498741031201fc825802a8033006413f815d05860a04141800d01061d44a0f81828033008400c800d02cd006600c874b007500663a387412096006203fc01900fe41040ae8e570e96013a03fc4c102d604ac14093492369000e00180c10366212400180c10366025c03f8a1b1b8a068405540978182000c6de80c1000606cc09e8be7018636fc03f8dc905e6025c4ba80b509821a448828429112e226c41587b5088604bc18a893a80ff000c06081b30e7e04f45f382f500fd030e0608003090e06ca060c1470286030406394f9010e00ec825874101d5030600680c080070bb400180c905de2ec2001c2ef0186051400180c326da3a345ff8abf019e412c60140cf8c9e030a001c0c9019e0324061831d05de4db45ff8c0305d6000a067c2ef1735032609e80c385da0bbc0618e8d039502d605a80c9028e039a05ac13d019102ae0a3814516690276247870d0c5e076c011407fa3ee3492001c09705de02d43868003178a01fc4ba8c0080070b8c1768bb1013a02ac00140b59736412c0a28abe812f025c6cb814703f1025e0fc82ef027a2f5a04ac66b0075022e0068111009901a6084813905de08e2023c02f0a3e0422017c143047a53e40438741046e1d2c01d800d0476172c42980468033053c04b8188801b00bc09d800d022e050c00d80ef0e8e1d2c3a0929f0032022c04a80fb00d200ec0d4858521a6414ca568ef30bde07ca04ac1190401022e0d494c8803306a40e18019299201c200cc1ff0e8e063405c801880d30b0c034402f8276003408b814301de1d1c3a58741005e022ca4b844f253e00ec04a80cf029202d42c282c321a5033e0d485b1295a05242f791c30912077a04ac01b007606a40768189046e085c05c82c30caa16144fa81dd21a608542d88389080e5022045c02f001a050c00d80ef0e9600ec3a08747027606a408b82df0e5e022c04a80ed031208dc10b80b9058616147e990d309ea499c10c81b0812b025405ac10505ea06fa04ac03b03521614a5c8148811703bc0a1813b253d00be0a1813b0c5a525c0174033a386122c0f0402b8eb200ea006c117028603bc16f8741027600cc11f81d912aa00ac0178337001a25a436b879904fa43f423b8881099e05640674033827603bc3a0803301da0bd411b4033827603bc3a5803b022e050c00d956f0116059401981c6811703bc0b991c30e9600ec0a1801b2ade1d1c04a844f05ea13548e184c12ade08cc08281e10d2646d4a0f8891112e226444d810b020e1ee440787750eee1ed409784890116030c2c183f90dde045409a80b501be1d7c0a0836a822b0fe408a84610ebe0da40a0c7f710ca0c7a04ac141027603bc3a08747022e050c00d82df08ee1aec04a85ff029a078414481f1032a065c12880b90de63bd47ec41738276045c0a4c1c305ea01c20a0c13b0232071417a820082330bc41798238822f050c088c021003503ee0fa82f3037d03be05888af010d02c60a1801a80c70bd401f401b80c6006ca7c82728037006c031c0ef0295006e0588063048203ec11e803f003604440cd401b81f600fc11e8063048209c499982dd2522548400d877125ed044608c874b00761d0408b8693236a225c3ba85ad02821f7c0a440fb81de03ea031c06301df3a340b940b181de02c411e9503022102c674680b081df02c409d80ee82e708f409d811185da083a058c0b1047a03ee17a81b881eb1d1c13940b1a3f6052a04cc28d0369025636d827908ee02c2046c0dd0119008e01d9529012a037401d809901ea008c0c440f581f607cc15380ed042e06dc44181dd130e1fac3cb87bf042a122426480f48133) (ReplayFast.packedGroup 6 0x173c9c44029a79e00cc0008111001e0be43f5879703260bb4007c03300ae04440cc8001035a00a400781ce805300cc02b8063005200ec0888199007a03840ba80090295018e72e80570222066400d8033035a1cf412491b502e205a4015889b036a1ed48334061891203ec37b405780ae4c9c1d3813e80af04e403c40338066015c245946b02e100ce02b8061003600cc176814e80670184088924d029604dc176803300fd0186926946b013d016e07a86f480af0a4404e801a80a717ec0919106809f04e400d404da9f202ba024d0e721da045479340479e9e04548a9404388d6141200ac1b5002a0822016c175005a06d201ec1ad0caa07a201ccf4502163d3201bc18f2752028c2b2856326d500d60238104806317ac041402b857606b2012c1ff238607aa008c01120d20094015837306f23bfc832906300ae00c43fd855309ed00ae021802a80633bfc008896520d100ae01280110922122477f800520d241840eb81bd02561bac376907320e241bc39786f925260252012c01120d2009400281071dfd0096277801120d20094832811d1dfd0096740802b20c600941d483ad203a221c00881d125ba41548348fef201241843b1829f20de055c95c8129055d00ae0089069025e3bfa012ceff20120044834811d025e041c029906520c600143c58fef20de00d40818525004a0ccc03084ed08f612042368f6d20d641c41e783d10aa21b9c339906d1f8a08842da807c804b3a04228844b04e9004677f802b000a0094832837f022a418c9828011075e084c8358fef2012040c8308031006a3db402b803700721c2401e80c1022252c421093ba807b1c249cd85ff27760a440f18000807341847f7906f052e0a140d1809300360a44210804e806f418421e845520de0a5c14281ab021e068c036879a80230094832802b000a0dfc08a90631fde40240819061006200d49828f6d00ae13ac3c5843d08a2112c38b906f050a06ac0ce810f011e0042018c037005741cc278802520ca046401885a700560df4831803900ae00ec839803d07e600840248135100a47a40a081490a5a14c421e906b25aa41ba024d0730aba1564838872f20d900f6839802520ca046401881a906fa418c01c805700ea069c3be906d205e1cbc838855d026900c6015803d1eda0394021801b20e60a443858030807b00f4021c4f120e500f6015802520ca0464839870b004a419423f84892012418401f804d02860bfc227803d08c241c42b2924f24be41bc5218288807f0304088803182861d72015c02520ca04641be90630c5e16940158fc500620dd4403882502360e64835865320e500f6056808b20c100c62ac856120da13d482a402b8c5e046402b80e30176053483588210c8640bc8368559026900961bb802b1dfe009401e8005024200c4831853b25b211e4242830700264be201ec4ef005500961bb8031004a16c2018c02b06ee00c201bc4ef000900c60e6847b110d00ae01b8fc500560014012900906ee3bfc018812101c60e4c83192d325b23fbc31781a9012d00de0158005004a40241bb8e8100ca028477f812120c64b4c29d92d908a2057c7f7862f035213ac7b6839301ca025a018c0b3000a3bfc09080e320c6006c97f8049020100ae012802b0cbe41ca015c567005641ac1e88fc506ee16c4018840d00360e247408eff01be3db41d9901d110e0732018c42505220a94091402ba11200963859072802b0054012801b05de04e40e3402581ba147c088819c802b009437282f7042a01ac0608001003600ac17c87eb0f2e04b4070803b006203040fe806b00360bdc372800105f21fac3cb812d0fda1dd43f7877705ce019c02d86c50996047c39685bf09120052018c06b277100ae10a862f00460bdc060819d00d61cf405e8fb900b619540f8402582f204f41778b9c802f051c00d4015824a00aa001c291002e00fc00182150086093c859803a800700dc09c8091000604e401b82f7002e0a4407e824f048e048c2fd875d007a05dc8944003806200941388017002a10f414880fd0086093c12393330622146c01d812301b200f4248889900060d443bb86410c760f9c300841e80a30bb4089404380a200da01fc03701fa02d201bc031004a005c00a829101fa037401f803b024604e4021817501a605e40bd825d0972059ca35816d006e4bdc2c2870f0dc24ab444d80e703a5010e1488031004a005421e8043014a0b74138946b1df1010e07e8017052200fc091803b0062009400a84b90e2a22643eb943303da056c0408098807f005c14880fd01ba098c15e80ea804b00fc012807302720702012c2f5026600fc012824f00850096099803f004a091c021c0910211009600b829101fa17ec091803b007e005406e82ef01d606d40a984b90e2a22643bb80430922030c012404382a600ec21e81ad0eba1a442c291732a9645aa01fc017052203f401f826302720bd401d80c5038e05ec14c8898802f010c01d8263049e005c03440518272024200bc0430076098c09c82f5002d010e028804302720bd40a181c080a30bb4021c139007e010c11c81390522070431794270135010e177803f074e0422012c0030c810056012825d02720594012813904ba091c148801500a2029200ac02501fa0974130803b0086018c14880db01120052031c13900ed010e01282610076))) (q (ReplayFast.packedGroup 6 0x1c000800e800f0004003801c800300040584007809e000600494f9004203740a580010332002c0d680090c5e0094011869303ee00340b49193005606d444b889b04aa17ac3ee87b5268a45146674001801a037400580010012001c317921d004a008c17c87eb0f2e1efc8278011002a0954018400d803248740068009004a47fc1294019801606b40cc80090c5e054c0078023236a225c3ba80dd00021a4c03080068023413c008400d81ba002c00080090c5e003490e8025004613042dc80118066068a006c0dd0012001c02a802d2662004437f82648017002424580068013002404387410012003406e800b015a023404385fb02465492005c009001a021c020803904fe0e2409d83010e8200fc00582f305ea00f4014862d066e208c36f801b2662004400c8e971fee0a1c0a890d88037063c05b81d50b3e00da005c009010e1d040218301001a010401c827f01ba0a242ff90d9056e00f401786550036002a017c02f0075010e004800d008200ec10b904b02d900f601e803a808303bc004403f807605ec82580ec807b07cc8258184805f0774825816e801303740a5802f004a00ec0048087007e1d7401e80670bb255340da403f810e1cec017848b040900f6017817f007300bc0438021033200e43a08188807300840178199001a068c825803a805f47041758e8d02660bb4017401b88fe11ec00d40358186001407b401b801e3d8401a8111006a006c007804d08ee120414485ff006a006c007800d05ee116c14e90d91e4a408c0378ffb257e1ea43f382c7021a05bca0c81dc806b050c00740038b62000c8e34017806a2b0400b82ef166d00d609e801a805f08e40128200805308dc01a8070801300240ba40258276003a003d4f9001e001c00ec01d0136070200ec2f3001e026c0fb4007a9f204e4088862f001e008ca4c801b03020bac0124005824a049c06a4003800a166c003801d0b3e14e429d853d000600a429d8048805306a41e883cf0052221c87383cb00223aa40178f27008a1f0c94690b5204e021c9de40298352439c85780390052442201cc7c9244200be00890772215000e00280070b36000a014c55b00b201747e1401d8b36001400390dd0007000c27780c8800b014c00385370b36457c00280c9000643e2002c53b0a7214f402980050352010429b853b004e001c29c853d00a6001429081a921f2000c0e4803d003a058430690291f3e0794056401d8a7a014c29d803d0a6e009c003859f03521eec3e1918f251a3d3c02390c500f641448b393bd18ee007400980650152067a003c4f10052050c0148741007214f429d85370a72166c2cf859d084a00fc01784a705ae0b4c0038293001a04c44d082891d6239e41408e88807f10943a083b3099200340218111007e440c4d780d70261010e026801a805f166c2cf8039084a21b4014859d0a0200bc19b82450086063c237402f8b36167c01c84250a7614dc9c28029001a3b6c1c4802f0e5e31dc1f2813b2a4500be00d859b0a6e00e4014859f084a14ec9c280890e8200ec02985790e7218041e9863f10e621e43cb8779005e04dc66780e9017203b2014c0390b3614f429d85370a72167c2ce875d0562016c212802905a61c7c173838923aa21b476d8043066e09ac42f81cc8073014c29e853b0a72166c2ce81a9000a00e41588001008100e629e8053000a14ec29c81a90072010688c910d205601047ff40398a7a014c29d803d05ee00142cf85390a4206a402b8f4d0072413402f82812005017e0b187c11f66087416390c30546221c236916280af14f40298005035218343e187ff060214f402980050506015c3a0859b007614ec29b859d0a4200fc21e80690b92018c02f84f91d6e06743c1908280d354ec0c440578e820bdc29e8053000a14ec29b85390b36167c2ce85010352445c89b915b008a0a0c30687c11f6601a401f846f01a2015a034c1c91e96430410e9048808f011c89e403f807e0a22031c59d0b36018c01d853d0a72172c34982970345018e078821680bf011418f405780ae44da020c4410081016e1488a430849015e8a781151e95014e029859b0b3e015c06a8127018d015e29b853b07ce166c02980270075014e2cf83e70a7614dc29c859b0b3a016c0298057078603f4044805f10b6000c1f385cb01e2492c264816f0d2243940908f2480af014c001805b0e1a167c06185370b36167402b805f002a1d7476b405f828a014a02bc14300a7016c2cf81250a7a14ec29b85390b3a006c02b81470186049400d83e700a62d6414b851f1635015e2cf812500360f9c02b405b8b3e030c09283e70a7614dc29c805b00be006c3ab802716b5017e0a1805b8b3e049402d801b052204e415080ea80b7167c061812507ce051429b853900ae2d6c39f924280af14ec29b802680a7009c59b4051a27a3d3c0979158800705140014039807245447a68115227100f60028f2f008a3cd201cc0392262046479e4039824200e2019c51f02d9003e0078029027200cc1d38090806700a40078291053600cc3c686df0db20a9409c8003007a024413880cb26ee029c1689520807b1d740294029801e00cc00d8001279e00a417c87eb0f2e1efc02840298066003c00d8001005211dc9e7805f091200f401d812501ea0be43f787ed0eee1dd431f94d100b500f6a4a861d079a) (q (ReplayFast.packedGroup 3 0xd440098887002a4c3c004907509560f5439b40098a0a144c2fa85f7001200741068207019900862b880230056008416982e720ae00741e2402b8a7e19dc0c586e2804715c4395802320ae484a012c0110016006c006802900060092014c0070e69007e741801f26a500160028050804b001c0158025005204647a9402ba2b2454c08e8f4e8053045c01240278032005c1994025a2aa041c7a34001804e0002011d243000100867e48000803b012c000401b9436000200cc4870001005e23d8000802b05140004011891a0002007c4e9000100362478000801713bc0004005800a00d400b4009a42e0002003c4f10003) (ReplayFast.packedGroup 2 0x4400d800d0032005c0038015001600a400180250ae20d440098009001e141497c80010009003e00d800d002e00440038029004a002c00c801f110e000c00a9075003a009c00240098036003400b8011000e003c01480250016006400f80210ae2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40559 : (runProg 6 (evenMask 217) (s40559,get4 s40559 0) p40559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h64 h76 h80 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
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
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R (R Z7242 u74 74) u92 92),(R u1 Z3 1)⟩,⟨Z1134,Z4496,Z1134,Z1134⟩,⟨(R Z2054 u39 39),Z5274,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2787,Z5779,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),Z3857,Z7525,(R u65 Z227 65)⟩,⟨Z1321,Z4666,Z1321,Z1321⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5408,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u113 Z2939 113),(R Z6354 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z402 u68 68),Z4208,(R (R Z7677 u24 24) u64 64),(R Z402 u68 68)⟩,⟨(R u80 Z1652 80),Z4813,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2506 113),Z5510,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u108 Z3084 108),(R (R Z6795 u68 68) u92 92),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z934,Z4369,Z934,Z934⟩,⟨(R Z1867 u68 68),Z5197,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2639,Z5612,Z2639,Z2639⟩,⟨Z3353,(R (R Z6971 u24 24) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R (R Z7335 u24 24) u75 75),(R u65 Z26 65)⟩,⟨(R (R Z1171 u21 21) u24 24),Z4528,(R (R Z1171 u21 21) u24 24),(R (R Z1171 u21 21) u24 24)⟩,⟨Z2072,Z5301,Z2072,Z2072⟩,⟨(R u103 Z2823 103),Z5841,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z286,Z3915,(R Z7565 u64 64),Z286⟩,⟨Z1369,Z4704,Z1369,Z1369⟩,⟨(R u109 Z2315 109),Z5433,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2979,(R Z6474 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R Z536 u12 12),Z4236,(R Z7720 u92 92),(R Z536 u12 12)⟩,⟨Z1749,Z4833,Z1749,Z1749⟩,⟨Z2522,Z5529,Z2522,Z2522⟩,⟨Z3201,(R (R Z6823 u24 24) u68 68),Z3201,Z3201⟩⟩,⟨⟨Z984,Z4396,Z984,Z984⟩,⟨Z1945,Z5216,Z1945,Z1945⟩,⟨Z2671,Z5659,Z2671,Z2671⟩,⟨Z3420,(R Z7015 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R Z7367 u75 75),(R u1 Z43 1)⟩,⟨Z1230,Z4548,Z1230,Z1230⟩,⟨Z2156,Z5329,Z2156,Z2156⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z5958 u68 68),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z329,Z4006,Z7607,Z329⟩,⟨Z1426,Z4775,Z1426,Z1426⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5455,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z2999,Z6570,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z812 80),Z4274,(R Z7758 u64 64),(R u80 Z812 80)⟩,⟨(R Z1788 u39 39),Z4856,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),Z5555,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u127 Z3294 127),(R Z6848 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z1014 u24 24),Z4426,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1972,Z5235,Z1972,Z1972⟩,⟨Z2736,Z5711,Z2736,Z2736⟩,⟨Z3493,(R Z7066 u75 75),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R (R Z7501 u24 24) u92 92),(R u1 Z104 1)⟩,⟨Z1246,Z4604,Z1246,Z1246⟩,⟨Z2209,Z5360,Z2209,Z2209⟩,⟨Z2884,Z6078,Z2884,Z2884⟩⟩,⟨⟨Z357,Z4041,(R Z7644 u24 24),Z357⟩,⟨(R u93 Z1530 93),Z4794,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5479,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u127 Z3044 127),(R (R Z6720 u68 68) u92 92),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z906,Z4324,Z7812,Z906⟩,⟨Z1830,Z4886,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z5582,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3318,(R Z6911 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1083 93),Z4456,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5254,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2771,Z5738,Z2771,Z2771⟩,⟨Z3581,(R (R Z7127 u64 64) u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R (R Z7308 u24 24) u75 75),(R u1 Z9 1)⟩,⟨Z1138,Z4502,Z1138,Z1138⟩,⟨(R u103 Z2058 103),Z5280,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2810 u39 39),Z5784,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z247,Z3863,Z7531,Z247⟩,⟨(R (R Z1329 u25 25) u30 30),Z4680,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5419,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2949,Z6390,Z2949,Z2949⟩⟩,⟨⟨(R u14 Z466 14),Z4212,(R (R Z7684 u24 24) u64 64),(R u14 Z466 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4819,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z5515,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u108 Z3092 108),(R Z6801 u68 68),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z957,Z4375,Z957,Z957⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5202,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2648,Z5633,Z2648,Z2648⟩,⟨Z3373,(R Z6979 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R (R Z7344 u75 75) u92 92),(R u65 Z30 65)⟩,⟨Z1181,Z4533,Z1181,Z1181⟩,⟨(R u45 Z2084 45),Z5307,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z5847,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R Z295 u78 78),Z3986,(R Z7572 u24 24),(R Z295 u78 78)⟩,⟨(R (R (R Z1407 u75 75) u92 92) u95 95),Z4714,(R (R (R Z1407 u75 75) u92 92) u95 95),(R (R (R Z1407 u75 75) u92 92) u95 95)⟩,⟨(R u109 Z2326 109),Z5438,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2985,(R (R Z6490 u24 24) u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4243,(R (R Z7726 u64 64) u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,Z4838,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z5535,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3207 u125 125),(R (R Z6829 u68 68) u92 92),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z989,Z4403,Z989,Z989⟩,⟨Z1951,Z5220,Z1951,Z1951⟩,⟨Z2675,Z5669,Z2675,Z2675⟩,⟨Z3428,(R Z7035 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7372 u75 75),(R u65 Z68 65)⟩,⟨Z1234,Z4564,Z1234,Z1234⟩,⟨Z2161,Z5334,Z2161,Z2161⟩,⟨Z2871,(R (R Z5986 u68 68) u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u103 Z335 103),Z4016,Z7625,(R u103 Z335 103)⟩,⟨(R Z1437 u12 12),Z4780,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2360 109),Z5460,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u127 Z3026 127),Z6606,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u80 Z823 80),Z4288,(R Z7765 u64 64),(R u80 Z823 80)⟩,⟨(R u103 Z1797 103),Z4863,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2558 113),Z5567,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u127 Z3298 127),(R Z6857 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z1022,Z4432,Z1022,Z1022⟩,⟨Z1976,Z5240,Z1976,Z1976⟩,⟨Z2748,Z5715,Z2748,Z2748⟩,⟨Z3500,Z7087,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3820,(R Z7506 u24 24),(R (R Z139 u68 68) u75 75)⟩,⟨Z1250,Z4612,Z1250,Z1250⟩,⟨(R u108 Z2217 108),Z5367,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2888,Z6118,Z2888,Z2888⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4192,(R Z7652 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1552 u78 78),Z4799,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5492,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3056,(R Z6725 u68 68),Z3056,Z3056⟩⟩,⟨⟨Z921,Z4332,Z7835,Z921⟩,⟨(R Z1839 u44 44),Z4891,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2605 113),Z5591,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3323,(R (R Z6920 u24 24) u75 75),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z1116 u21 21) u24 24) u30 30),Z4470,(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨Z2041,Z5259,Z2041,Z2041⟩,⟨Z2775,Z5743,Z2775,Z2775⟩,⟨Z3613,Z7165,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R Z7314 u75 75),(R u1 Z18 1)⟩,⟨Z1143,Z4514,Z1143,Z1143⟩,⟨(R u103 Z2062 103),Z5292,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u127 Z2815 127),Z5800,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u14 Z258 14),Z3873,Z7543,(R u14 Z258 14)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4694,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5424,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2958,Z6426,Z2958,Z2958⟩⟩,⟨⟨Z525,Z4219,(R (R Z7696 u64 64) u92 92),Z525⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4823,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z5519,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R Z6807 u68 68) u92 92),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z968,Z4380,Z968,Z968⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5206,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2661,Z5644,Z2661,Z2661⟩,⟨Z3393,(R Z6986 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7356 u75 75),Z35⟩,⟨Z1193,Z4538,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z5314,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z5855,Z2841,Z2841⟩⟩,⟨⟨(R Z299 u78 78),Z3994,(R Z7580 u92 92),(R Z299 u78 78)⟩,⟨(R (R Z1412 u75 75) u95 95),Z4724,(R (R Z1412 u75 75) u95 95),(R (R Z1412 u75 75) u95 95)⟩,⟨(R u45 Z2331 45),Z5443,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2991,(R Z6522 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4247,Z7738,(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1759,Z4846,Z1759,Z1759⟩,⟨(R u49 Z2530 49),Z5539,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z997,Z4411,Z997,Z997⟩,⟨Z1963,Z5225,Z1963,Z1963⟩,⟨Z2679,Z5690,Z2679,Z2679⟩,⟨Z3454,(R (R Z7057 u75 75) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R (R Z7376 u64 64) u75 75),(R u1 Z89 1)⟩,⟨Z1238,Z4576,Z1238,Z1238⟩,⟨(R u108 Z2173 108),Z5338,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2876,(R Z6006 u68 68),Z2876,Z2876⟩⟩,⟨⟨(R u103 Z342 103),Z4027,(R (R Z7635 u24 24) u92 92),(R u103 Z342 103)⟩,⟨(R u93 Z1486 93),Z4785,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z5468,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u127 Z3032 127),Z6658,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4300,Z7773,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,Z4869,Z1815,Z1815⟩,⟨(R u49 Z2577 49),Z5572,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3303,(R Z6869 u68 68),Z3303,Z3303⟩⟩,⟨⟨(R Z1038 u68 68),Z4444,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u103 Z2010 103),Z5244,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2755,Z5721,Z2755,Z2755⟩,⟨Z3506,(R Z7106 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3825,(R Z7510 u24 24),(R Z162 u12 12)⟩,⟨(R u93 Z1281 93),Z4652,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2241 u75 75) u111 111),Z5373,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z2893,Z6150,Z2893,Z2893⟩⟩,⟨⟨Z382,Z4199,(R Z7662 u24 24),Z382⟩,⟨(R u31 (R u29 Z1564 29) 31),Z4803,(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5497,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨(R Z3074 u64 64),(R (R Z6736 u24 24) u68 68),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z925,Z4350,Z7846,Z925⟩,⟨Z1847,Z4896,Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z5599,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3328,Z6949,Z3328,Z3328⟩⟩,⟨⟨Z1122,Z4478,Z1122,Z1122⟩,⟨Z2045,Z5264,Z2045,Z2045⟩,⟨Z2779,Z5748,Z2779,Z2779⟩,⟨Z3618,(R (R Z7204 u74 74) u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R Z7324 u75 75),(R u65 Z22 65)⟩,⟨Z1147,Z4519,Z1147,Z1147⟩,⟨Z2068,Z5296,Z2068,Z2068⟩,⟨(R u103 Z2819 103),Z5808,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u14 Z267 14),Z3877,(R Z7556 u64 64),(R u14 Z267 14)⟩,⟨(R Z1358 u74 74),Z4699,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2303 45),Z5428,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2965,(R Z6454 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z532,Z4231,(R Z7709 u92 92),Z532⟩,⟨Z1734,Z4828,Z1734,Z1734⟩,⟨(R u113 Z2518 113),Z5525,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3195,(R (R (R Z6818 u24 24) u68 68) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z972,Z4386,Z972,Z972⟩,⟨Z1936,Z5211,Z1936,Z1936⟩,⟨Z2666,Z5654,Z2666,Z2666⟩,⟨Z3399,Z6996,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R Z7362 u75 75),(R u1 Z39 1)⟩,⟨(R Z1199 u95 95),Z4543,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u109 Z2128 109),Z5320,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2861 u64 64),Z5863,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z308,Z4000,(R Z7585 u92 92),Z308⟩,⟨Z1418,Z4771,Z1418,Z1418⟩,⟨(R u45 Z2335 45),Z5449,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2995,Z6546,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4260,Z7745,(R u80 (R u76 Z808 76) 80)⟩,⟨Z1763,Z4852,Z1763,Z1763⟩,⟨(R u113 Z2550 113),Z5549,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R Z6843 u68 68),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨Z1004,Z4416,Z1004,Z1004⟩,⟨Z1968,Z5230,Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z5700,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3460,(R Z7062 u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3797,Z7493,(R u1 Z100 1)⟩,⟨Z1242,Z4599,Z1242,Z1242⟩,⟨(R Z2187 u74 74),Z5353,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2880,Z6046,Z2880,Z2880⟩⟩,⟨⟨(R u103 Z346 103),Z4032,(R (R Z7640 u24 24) u92 92),(R u103 Z346 103)⟩,⟨(R u93 Z1496 93),Z4789,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5475,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u127 Z3038 127),(R Z6686 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4316,(R Z7807 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,Z4873,Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z5577,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3308,(R (R Z6880 u64 64) u68 68),Z3308,Z3308⟩⟩,⟨⟨(R u93 Z1070 93),Z4450,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2019 103),Z5249,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2764,Z5733,Z2764,Z2764⟩,⟨Z3533,(R Z7115 u24 24),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3831,(R Z7517 u92 92),(R Z166 u12 12)⟩,⟨(R u93 Z1293 93),Z4659,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2274 108),Z5385,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u113 Z2927 113),(R Z6222 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z393 80),Z4203,(R (R Z7666 u24 24) u64 64),(R u80 Z393 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z4808,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),Z5503,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3079,(R (R Z6754 u68 68) u74 74),Z3079,Z3079⟩⟩,⟨⟨Z930,Z4358,Z930,Z930⟩,⟨(R u108 Z1855 108),Z5193,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2628,Z5604,Z2628,Z2628⟩,⟨Z3337,Z6954,Z3337,Z3337⟩⟩,⟨⟨Z1128,Z4488,Z1128,Z1128⟩,⟨Z2049,Z5270,Z2049,Z2049⟩,⟨Z2783,Z5769,Z2783,Z2783⟩,⟨Z3633,(R (R Z7230 u24 24) u74 74),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R Z7269 u74 74),(R u1 Z4 1)⟩,⟨Z1135,Z4498,Z1135,Z1135⟩,⟨(R Z2055 u39 39),Z5275,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2791,Z5780,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z232 65),Z3859,Z7526,(R u65 Z232 65)⟩,⟨Z1322,Z4668,Z1322,Z1322⟩,⟨(R u108 Z2279 108),Z5409,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z2942 u125 125),(R Z6358 u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u1 Z408 1),Z4209,(R Z7679 u24 24),(R u1 Z408 1)⟩,⟨(R (R Z1654 u92 92) u95 95),Z4814,(R (R Z1654 u92 92) u95 95),(R (R Z1654 u92 92) u95 95)⟩,⟨(R u113 Z2507 113),Z5511,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u108 Z3086 108),(R Z6796 u68 68),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z936,Z4371,Z936,Z936⟩,⟨Z1871,Z5198,Z1871,Z1871⟩,⟨Z2645,Z5613,Z2645,Z2645⟩,⟨Z3355,(R Z6974 u24 24),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R (R Z7340 u24 24) u75 75),(R u65 Z27 65)⟩,⟨Z1175,Z4529,Z1175,Z1175⟩,⟨Z2075,Z5303,Z2075,Z2075⟩,⟨(R u127 (R u103 Z2827 103) 127),Z5843,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z289,Z3982,(R (R Z7567 u24 24) u92 92),Z289⟩,⟨Z1370,Z4710,Z1370,Z1370⟩,⟨(R u109 Z2317 109),Z5434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2982,(R Z6478 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R Z537 u12 12),Z4239,(R (R Z7722 u64 64) u92 92),(R Z537 u12 12)⟩,⟨Z1750,Z4834,Z1750,Z1750⟩,⟨(R u49 Z2523 49),Z5530,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3202,(R (R Z6825 u24 24) u68 68),Z3202,Z3202⟩⟩,⟨⟨Z985,Z4399,Z985,Z985⟩,⟨Z1946,Z5217,Z1946,Z1946⟩,⟨Z2672,Z5660,Z2672,Z2672⟩,⟨Z3422,(R Z7026 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R Z7368 u75 75),(R u1 Z44 1)⟩,⟨Z1231,Z4554,Z1231,Z1231⟩,⟨(R Z2157 u44 44),Z5330,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2867,(R Z5974 u68 68),Z2867,Z2867⟩⟩,⟨⟨(R u103 Z330 103),Z4007,Z7609,(R u103 Z330 103)⟩,⟨Z1428,Z4777,Z1428,Z1428⟩,⟨(R u109 Z2356 109),Z5457,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3003,Z6578,Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4276,Z7759,(R u80 (R u76 Z820 76) 80)⟩,⟨Z1789,Z4857,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z5556,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u127 Z3295 127),(R Z6850 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z1015 u24 24),Z4427,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1973,Z5236,Z1973,Z1973⟩,⟨Z2737,Z5712,Z2737,Z2737⟩,⟨Z3495,(R (R Z7067 u64 64) u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R Z7502 u24 24),(R u65 Z126 65)⟩,⟨Z1247,Z4606,Z1247,Z1247⟩,⟨(R Z2210 u44 44),Z5361,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2885,Z6082,Z2885,Z2885⟩⟩,⟨⟨Z360,Z4042,(R Z7646 u24 24),Z360⟩,⟨(R u93 Z1531 93),Z4795,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5489,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3049,(R Z6721 u68 68),Z3049,Z3049⟩⟩,⟨⟨Z907,Z4326,Z7815,Z907⟩,⟨Z1831,Z4887,Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z5584,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3319,(R Z6912 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z1091,Z4458,Z1091,Z1091⟩,⟨(R (R u103 Z2028 103) u111 111),Z5255,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2772,Z5739,Z2772,Z2772⟩,⟨Z3582,(R Z7136 u64 64),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R Z7310 u75 75),(R u1 Z10 1)⟩,⟨Z1139,Z4506,Z1139,Z1139⟩,⟨(R u103 Z2059 103),Z5281,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R (R Z2811 u39 39) u63 63),Z5797,(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨(R u14 Z249 14),Z3864,Z7540,(R u14 Z249 14)⟩,⟨(R (R Z1330 u25 25) u30 30),Z4686,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5420,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2952,(R Z6398 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u14 Z476 14),Z4215,(R (R Z7686 u24 24) u64 64),(R u14 Z476 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4820,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z5516,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u108 Z3095 108),(R Z6802 u68 68),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z959,Z4376,Z959,Z959⟩,⟨(R u109 Z1905 109),Z5203,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2651,Z5638,Z2651,Z2651⟩,⟨Z3375,(R (R Z6981 u24 24) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R (R Z7345 u75 75) u92 92),(R u65 Z31 65)⟩,⟨Z1184,Z4534,Z1184,Z1184⟩,⟨(R u45 Z2089 45),Z5308,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u127 Z2831 127),Z5850,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z296,Z3988,(R Z7575 u24 24),Z296⟩,⟨(R (R Z1408 u92 92) u95 95),Z4715,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z5439,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z2987,(R Z6494 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4244,(R (R Z7731 u64 64) u92 92),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1756,Z4842,Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z5536,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3208 u125 125),(R (R Z6833 u68 68) u92 92),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z991,Z4404,Z991,Z991⟩,⟨Z1956,Z5222,Z1956,Z1956⟩,⟨Z2676,Z5675,Z2676,Z2676⟩,⟨Z3430,(R Z7054 u75 75),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R Z7373 u75 75),(R u65 Z71 65)⟩,⟨Z1235,Z4568,Z1235,Z1235⟩,⟨(R u108 Z2164 108),Z5335,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2872,(R Z5990 u68 68),Z2872,Z2872⟩⟩,⟨⟨(R u103 Z336 103),Z4022,(R Z7626 u64 64),(R u103 Z336 103)⟩,⟨(R Z1438 u12 12),Z4781,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2361 109),Z5461,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3029,Z6610,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4294,(R Z7767 u64 64),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u103 Z1798 103),Z4864,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2574,Z5568,Z2574,Z2574⟩,⟨(R u127 Z3299 127),(R Z6858 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z1028,Z4434,Z1028,Z1028⟩,⟨(R u103 Z2004 103),Z5241,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2749,Z5718,Z2749,Z2749⟩,⟨Z3501,Z7089,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z147,Z3821,(R Z7507 u24 24),Z147⟩,⟨Z1251,Z4614,Z1251,Z1251⟩,⟨(R u108 Z2218 108),Z5368,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2889,(R Z6122 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4194,(R Z7654 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u31 (R u29 Z1554 29) 31),Z4800,(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R u80 Z2476 80),Z5494,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3061,(R Z6726 u68 68),Z3061,Z3061⟩⟩,⟨⟨Z922,Z4334,(R Z7836 u64 64),Z922⟩,⟨(R Z1844 u44 44),Z4892,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2612 113),Z5593,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3324,(R Z6922 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z1117 u21 21) u24 24) u30 30),Z4471,(R (R (R Z1117 u21 21) u24 24) u30 30),(R (R (R Z1117 u21 21) u24 24) u30 30)⟩,⟨Z2042,Z5261,Z2042,Z2042⟩,⟨Z2776,Z5744,Z2776,Z2776⟩,⟨Z3615,(R Z7166 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R Z7316 u75 75),(R u65 Z19 65)⟩,⟨Z1144,Z4515,Z1144,Z1144⟩,⟨(R u103 Z2063 103),Z5293,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2816 103),Z5802,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u14 Z261 14),Z3874,Z7544,(R u14 Z261 14)⟩,⟨(R Z1355 u92 92),Z4695,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2289 108),Z5425,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2959,Z6430,Z2959,Z2959⟩⟩,⟨⟨Z528,Z4220,(R (R Z7704 u64 64) u92 92),Z528⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4824,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z5521,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),(R Z6812 u68 68),(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z969,Z4382,Z969,Z969⟩,⟨Z1924,Z5208,Z1924,Z1924⟩,⟨Z2663,Z5645,Z2663,Z2663⟩,⟨Z3394,(R Z6987 u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R Z7357 u75 75),(R u1 Z36 1)⟩,⟨(R Z1195 u95 95),Z4539,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u109 Z2116 109),Z5315,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,Z5857,Z2843,Z2843⟩⟩,⟨⟨Z300,Z3996,(R Z7582 u92 92),Z300⟩,⟨Z1414,Z4768,Z1414,Z1414⟩,⟨(R u45 Z2332 45),Z5445,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2992,(R (R Z6530 u64 64) u92 92),Z2992,Z2992⟩⟩,⟨⟨Z724,Z4248,(R Z7740 u64 64),Z724⟩,⟨Z1760,Z4847,Z1760,Z1760⟩,⟨(R u49 Z2531 49),Z5540,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),(R Z6839 u68 68),(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩,⟨⟨Z998,Z4412,Z998,Z998⟩,⟨Z1965,Z5226,Z1965,Z1965⟩,⟨Z2680,Z5691,Z2680,Z2680⟩,⟨Z3455,(R Z7058 u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R Z7390 u75 75),(R u1 Z90 1)⟩,⟨Z1239,Z4580,Z1239,Z1239⟩,⟨(R u108 Z2174 108),Z5343,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2877,(R Z6010 u68 68),Z2877,Z2877⟩⟩,⟨⟨Z343,Z4028,(R (R Z7637 u24 24) u92 92),Z343⟩,⟨(R u93 Z1487 93),Z4786,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z5470,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3034,(R Z6670 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4306,(R Z7775 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z4870,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z5573,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3304,(R (R Z6873 u64 64) u68 68),Z3304,Z3304⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4447,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u103 Z2013 103),Z5245,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2757,Z5722,Z2757,Z2757⟩,⟨Z3512,(R (R Z7107 u24 24) u92 92),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3827,(R (R Z7511 u24 24) u64 64),(R Z163 u12 12)⟩,⟨(R u93 Z1286 93),Z4654,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2270 108),Z5377,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u49 Z2895 49),(R Z6166 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z387 80),Z4200,(R Z7663 u24 24),(R u80 Z387 80)⟩,⟨(R u31 (R u29 Z1565 29) 31),Z4804,(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨(R u80 Z2481 80),Z5499,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z6737 u68 68) u92 92),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z926,Z4351,(R Z7847 u64 64),Z926⟩,⟨(R u108 Z1849 108),Z4898,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2616 113),Z5601,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3331,Z6950,Z3331,Z3331⟩⟩,⟨⟨Z1124,Z4479,Z1124,Z1124⟩,⟨Z2046,Z5265,Z2046,Z2046⟩,⟨Z2780,Z5750,Z2780,Z2780⟩,⟨Z3619,(R Z7207 u74 74),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R (R (R Z7332 u24 24) u75 75) u92 92),(R u65 Z23 65)⟩,⟨Z1148,Z4520,Z1148,Z1148⟩,⟨Z2069,Z5298,Z2069,Z2069⟩,⟨Z2820,Z5809,Z2820,Z2820⟩⟩,⟨⟨Z270,Z3878,Z7559,Z270⟩,⟨(R (R Z1359 u74 74) u92 92),Z4700,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2306 45),Z5429,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2973,(R Z6458 u24 24),Z2973,Z2973⟩⟩,⟨⟨(R Z533 u12 12),Z4232,(R (R Z7711 u64 64) u92 92),(R Z533 u12 12)⟩,⟨Z1735,Z4829,Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z5526,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3196,(R (R Z6819 u24 24) u68 68),Z3196,Z3196⟩⟩,⟨⟨Z979,Z4388,Z979,Z979⟩,⟨Z1937,Z5212,Z1937,Z1937⟩,⟨Z2667,Z5656,Z2667,Z2667⟩,⟨Z3412,(R Z7000 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R Z7364 u75 75),(R u1 Z40 1)⟩,⟨(R Z1200 u95 95),Z4544,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2133,Z5322,Z2133,Z2133⟩,⟨(R (R Z2862 u24 24) u64 64),Z5864,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z314,Z4002,(R (R Z7587 u64 64) u92 92),Z314⟩,⟨Z1420,Z4772,Z1420,Z1420⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5451,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z2996,Z6550,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4262,Z7746,(R u80 (R u76 Z809 76) 80)⟩,⟨Z1765,Z4853,Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z5552,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u127 Z3291 127),(R Z6844 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z1005,Z4422,Z1005,Z1005⟩,⟨Z1969,Z5231,Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z5703,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3488,(R Z7063 u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,Z7495,(R u1 Z101 1)⟩,⟨Z1243,Z4600,Z1243,Z1243⟩,⟨Z2189,Z5356,Z2189,Z2189⟩,⟨Z2881,(R Z6054 u24 24),Z2881,Z2881⟩⟩,⟨⟨Z347,Z4036,(R (R Z7641 u24 24) u92 92),Z347⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z4790,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5476,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3041,(R (R Z6714 u68 68) u74 74),Z3041,Z3041⟩⟩,⟨⟨Z883,Z4318,Z7809,Z883⟩,⟨Z1824,Z4874,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z5578,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3310,(R Z6889 u24 24),Z3310,Z3310⟩⟩,⟨⟨(R u93 Z1076 93),Z4451,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2022 103),Z5251,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2768,Z5734,Z2768,Z2768⟩,⟨Z3536,(R Z7118 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3840,(R Z7519 u92 92),(R Z167 u12 12)⟩,⟨(R u93 Z1299 93),Z4660,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5387,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u113 Z2928 113),(R (R Z6246 u24 24) u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z394 80),Z4204,(R Z7674 u24 24),(R u80 Z394 80)⟩,⟨(R u80 Z1646 80),Z4809,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2497 49),Z5504,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3080,(R (R Z6760 u68 68) u74 74),Z3080,Z3080⟩⟩,⟨⟨Z931,Z4360,Z931,Z931⟩,⟨Z1856,Z5194,Z1856,Z1856⟩,⟨Z2633,Z5605,Z2633,Z2633⟩,⟨Z3339,(R Z6958 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z1131,Z4491,Z1131,Z1131⟩,⟨Z2050,Z5271,Z2050,Z2050⟩,⟨Z2784,Z5774,Z2784,Z2784⟩,⟨Z3635,(R (R Z7235 u24 24) u74 74),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R (R Z7271 u64 64) u74 74),(R u1 Z5 1)⟩,⟨Z1136,Z4499,Z1136,Z1136⟩,⟨Z2056,Z5278,Z2056,Z2056⟩,⟨Z2794,Z5781,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z233 65),Z3860,Z7527,(R u65 Z233 65)⟩,⟨Z1323,Z4675,Z1323,Z1323⟩,⟨(R u108 Z2280 108),Z5410,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2946,Z6378,Z2946,Z2946⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4210,(R Z7680 u24 24),(R (R Z455 u74 74) u75 75)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4815,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z5512,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3089,(R Z6798 u68 68),Z3089,Z3089⟩⟩,⟨⟨Z941,Z4372,Z941,Z941⟩,⟨(R u45 Z1879 45),Z5199,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2646,Z5614,Z2646,Z2646⟩,⟨Z3357,(R Z6977 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R (R Z7341 u24 24) u75 75),(R u65 Z28 65)⟩,⟨Z1177,Z4531,Z1177,Z1177⟩,⟨Z2082,Z5304,Z2082,Z2082⟩,⟨(R u127 Z2828 127),Z5844,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z292,Z3983,(R Z7568 u24 24),Z292⟩,⟨Z1380,Z4711,Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z5436,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2983,(R Z6482 u24 24),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4240,(R Z7724 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1751,Z4835,Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z5532,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3205 u125 125),(R (R Z6826 u24 24) u68 68),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z986,Z4401,Z986,Z986⟩,⟨Z1948,Z5218,Z1948,Z1948⟩,⟨Z2673,Z5661,Z2673,Z2673⟩,⟨Z3425,Z7029,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R (R Z7369 u64 64) u75 75),(R u1 Z45 1)⟩,⟨Z1232,Z4555,Z1232,Z1232⟩,⟨(R Z2158 u44 44),Z5331,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2868,(R Z5978 u68 68),Z2868,Z2868⟩⟩,⟨⟨Z332,Z4008,(R Z7611 u64 64),Z332⟩,⟨Z1431,Z4778,Z1431,Z1431⟩,⟨(R u109 Z2357 109),Z5458,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3009,Z6582,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4278,Z7761,(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1791 u39 39),Z4859,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2556 113),Z5557,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u127 Z3296 127),(R Z6853 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1016,Z4428,Z1016,Z1016⟩,⟨Z1974,Z5237,Z1974,Z1974⟩,⟨Z2745,Z5713,Z2745,Z2745⟩,⟨Z3496,(R Z7083 u24 24),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z7503 u24 24),(R u65 Z127 65)⟩,⟨Z1248,Z4608,Z1248,Z1248⟩,⟨(R Z2211 u44 44),Z5363,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2886,(R Z6098 u64 64),Z2886,Z2886⟩⟩,⟨⟨Z366,Z4044,(R Z7649 u24 24),Z366⟩,⟨(R u93 Z1533 93),Z4796,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2472 108),Z5490,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3052,(R Z6722 u68 68),Z3052,Z3052⟩⟩,⟨⟨Z908,Z4328,(R Z7816 u64 64),Z908⟩,⟨Z1834,Z4889,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z5587,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3320,(R (R Z6916 u64 64) u74 74),Z3320,Z3320⟩⟩,⟨⟨Z1095,Z4462,Z1095,Z1095⟩,⟨(R (R u103 Z2029 103) u111 111),Z5256,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2773,Z5740,Z2773,Z2773⟩,⟨Z3585,(R Z7151 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R Z7311 u75 75),(R u1 Z11 1)⟩,⟨Z1140,Z4507,Z1140,Z1140⟩,⟨(R u103 Z2060 103),Z5282,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z2812 u39 39) u63 63),Z5798,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R u14 Z255 14),Z3866,Z7541,(R u14 Z255 14)⟩,⟨Z1342,Z4687,Z1342,Z1342⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5421,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2953,(R Z6402 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u14 Z478 14),Z4216,(R Z7689 u92 92),(R u14 Z478 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4821,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z5517,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3158,(R (R Z6805 u64 64) u68 68),Z3158,Z3158⟩⟩,⟨⟨Z960,Z4378,Z960,Z960⟩,⟨(R u109 Z1906 109),Z5204,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2652,Z5641,Z2652,Z2652⟩,⟨Z3382,(R Z6982 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7353 u75 75),(R u65 Z32 65)⟩,⟨Z1186,Z4535,Z1186,Z1186⟩,⟨(R u45 Z2096 45),Z5310,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z5853,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R Z297 u78 78),Z3990,(R Z7576 u24 24),(R Z297 u78 78)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u95 95),Z4716,(R (R (R Z1409 u75 75) u92 92) u95 95),(R (R (R Z1409 u75 75) u92 92) u95 95)⟩,⟨Z2329,Z5440,Z2329,Z2329⟩,⟨Z2989,(R Z6510 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4245,Z7733,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1757,Z4844,Z1757,Z1757⟩,⟨(R u49 Z2528 49),Z5537,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3209 u125 125),(R (R Z6834 u68 68) u92 92),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z992,Z4407,Z992,Z992⟩,⟨Z1961,Z5223,Z1961,Z1961⟩,⟨Z2677,Z5677,Z2677,Z2677⟩,⟨Z3451,(R Z7055 u75 75),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3765,(R Z7374 u75 75),(R (R Z87 u68 68) u74 74)⟩,⟨Z1236,Z4572,Z1236,Z1236⟩,⟨(R u108 Z2165 108),Z5336,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2873,(R Z5994 u68 68),Z2873,Z2873⟩⟩,⟨⟨Z340,Z4023,(R Z7629 u64 64),Z340⟩,⟨(R Z1439 u12 12),Z4782,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2363 109),Z5462,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u127 Z3030 127),(R Z6626 u64 64),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z830,Z4296,Z7770,Z830⟩,⟨(R u103 Z1808 103),Z4865,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2575,Z5569,Z2575,Z2575⟩,⟨(R u127 Z3300 127),(R Z6860 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4436,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨(R u103 Z2007 103),Z5242,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2750,Z5719,Z2750,Z2750⟩,⟨Z3503,(R Z7094 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z148,Z3823,(R Z7508 u24 24),Z148⟩,⟨Z1252,Z4616,Z1252,Z1252⟩,⟨(R u108 Z2223 108),Z5369,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2890,Z6138,Z2890,Z2890⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4196,(R (R Z7659 u24 24) u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨(R u31 (R u29 Z1555 29) 31),Z4801,(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨(R u108 Z2478 108),Z5495,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3067,(R (R Z6730 u64 64) u68 68),Z3067,Z3067⟩⟩,⟨⟨Z923,Z4336,(R Z7841 u64 64),Z923⟩,⟨Z1845,Z4894,Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z5596,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3325,(R Z6947 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z1119 u21 21) u24 24) u30 30),Z4472,(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨Z2043,Z5262,Z2043,Z2043⟩,⟨Z2777,Z5745,Z2777,Z2777⟩,⟨Z3616,(R (R Z7180 u74 74) u75 75),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R (R Z7320 u24 24) u75 75),(R u65 Z20 65)⟩,⟨Z1145,Z4516,Z1145,Z1145⟩,⟨(R u103 Z2065 103),Z5294,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2817,Z5803,Z2817,Z2817⟩⟩,⟨⟨(R u14 Z262 14),Z3875,(R Z7545 u64 64),(R u14 Z262 14)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4696,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2297 45),Z5426,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2962,(R Z6446 u64 64),Z2962,Z2962⟩⟩,⟨⟨Z530,Z4227,(R Z7706 u92 92),Z530⟩,⟨Z1712,Z4826,Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z5522,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),(R Z6813 u68 68),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z970,Z4383,Z970,Z970⟩,⟨Z1925,Z5209,Z1925,Z1925⟩,⟨Z2664,Z5650,Z2664,Z2664⟩,⟨Z3395,(R (R Z6991 u64 64) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7358 u75 75),(R u1 Z37 1)⟩,⟨(R Z1196 u95 95),Z4540,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u109 Z2121 109),Z5316,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z5858,Z2846,Z2846⟩⟩,⟨⟨Z305,Z3998,(R Z7583 u92 92),Z305⟩,⟨Z1415,Z4769,Z1415,Z1415⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5447,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2993,Z6534,Z2993,Z2993⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4254,Z7742,(R (R Z746 u13 13) u16 16)⟩,⟨Z1761,Z4849,Z1761,Z1761⟩,⟨(R u49 Z2532 49),Z5546,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R Z6840 u68 68),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨Z999,Z4414,Z999,Z999⟩,⟨Z1966,Z5228,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z5698,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3456,(R Z7059 u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R Z7489 u24 24),(R u1 Z91 1)⟩,⟨Z1240,Z4584,Z1240,Z1240⟩,⟨(R u108 Z2176 108),Z5347,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2878,(R (R Z6026 u64 64) u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u103 Z344 103),Z4030,(R (R Z7638 u24 24) u92 92),(R u103 Z344 103)⟩,⟨(R u93 Z1493 93),Z4787,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z5471,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3035,Z6674,Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4308,(R Z7786 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,Z4871,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z5574,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3305,(R Z6876 u68 68),Z3305,Z3305⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4448,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R u103 Z2015 103),Z5247,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2762,Z5723,Z2762,Z2762⟩,⟨Z3528,(R Z7110 u24 24),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z164,Z3829,(R Z7514 u92 92),Z164⟩,⟨(R u93 Z1287 93),Z4655,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2271 108),Z5378,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z2916 u25 25) u61 61),(R (R Z6186 u24 24) u74 74),(R (R Z2916 u25 25) u61 61),(R (R Z2916 u25 25) u61 61)⟩⟩,⟨⟨(R u80 Z388 80),Z4201,(R Z7664 u24 24),(R u80 Z388 80)⟩,⟨(R u31 (R u29 Z1567 29) 31),Z4806,(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨(R u49 Z2490 49),Z5500,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6742 u68 68),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z927,Z4352,(R Z7848 u64 64),Z927⟩,⟨Z1850,Z4899,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z5602,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3333,Z6951,Z3333,Z3333⟩⟩,⟨⟨Z1125,Z4486,Z1125,Z1125⟩,⟨Z2047,Z5266,Z2047,Z2047⟩,⟨Z2781,Z5757,Z2781,Z2781⟩,⟨Z3620,(R (R Z7216 u74 74) u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R (R Z7333 u24 24) u75 75),(R u65 Z24 65)⟩,⟨(R u31 Z1165 31),Z4526,(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨Z2070,Z5299,Z2070,Z2070⟩,⟨(R u127 (R u103 Z2821 103) 127),Z5838,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨Z277,Z3879,(R Z7560 u64 64),Z277⟩,⟨Z1360,Z4702,Z1360,Z1360⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5431,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2975,(R Z6462 u24 24),Z2975,Z2975⟩⟩,⟨⟨(R Z534 u12 12),Z4234,(R Z7718 u92 92),(R Z534 u12 12)⟩,⟨Z1736,Z4831,Z1736,Z1736⟩,⟨(R u113 Z2520 113),Z5527,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3199,(R (R Z6820 u24 24) u68 68),Z3199,Z3199⟩⟩,⟨⟨Z980,Z4393,Z980,Z980⟩,⟨Z1940,Z5213,Z1940,Z1940⟩,⟨Z2669,Z5657,Z2669,Z2669⟩,⟨Z3413,Z7001,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7365 u75 75),(R u1 Z41 1)⟩,⟨Z1228,Z4546,Z1228,Z1228⟩,⟨Z2136,Z5327,Z2136,Z2136⟩,⟨(R (R Z2864 u24 24) u64 64),Z5866,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z322 u39 39),Z4003,(R Z7596 u64 64),(R Z322 u39 39)⟩,⟨Z1422,Z4773,Z1422,Z1422⟩,⟨(R u45 Z2337 45),Z5452,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2997,Z6558,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4266,(R Z7747 u64 64),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1773,Z4854,Z1773,Z1773⟩,⟨(R u113 Z2552 113),Z5553,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u127 Z3292 127),(R Z6845 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z1009,Z4423,Z1009,Z1009⟩,⟨Z1970,Z5232,Z1970,Z1970⟩,⟨(R Z2731 u125 125),Z5708,(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3489,(R Z7064 u75 75),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,Z7496,(R u1 Z102 1)⟩,⟨Z1244,Z4602,Z1244,Z1244⟩,⟨Z2205,Z5358,Z2205,Z2205⟩,⟨Z2882,(R Z6058 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z353,Z4038,(R (R (R Z7642 u24 24) u64 64) u92 92),Z353⟩,⟨(R u93 Z1527 93),Z4792,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5477,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u127 Z3042 127),(R Z6717 u68 68),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z894,Z4320,Z7810,Z894⟩,⟨Z1825,Z4883,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z5579,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3316,(R Z6900 u64 64),Z3316,Z3316⟩⟩,⟨⟨(R u93 Z1077 93),Z4452,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2024 103) u111 111),Z5252,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2769,Z5735,Z2769,Z2769⟩,⟨Z3566,(R Z7122 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3852,(R (R Z7521 u64 64) u92 92),(R u1 Z195 1)⟩,⟨Z1304,Z4662,Z1304,Z1304⟩,⟨(R u108 Z2276 108),Z5398,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u113 Z2933 113),(R Z6274 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z395,Z4205,(R Z7675 u24 24),Z395⟩,⟨Z1647,Z4810,Z1647,Z1647⟩,⟨(R u49 Z2498 49),Z5506,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u108 Z3081 108),(R Z6793 u68 68),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z932,Z4362,Z932,Z932⟩,⟨(R u108 Z1858 108),Z5195,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2634,Z5606,Z2634,Z2634⟩,⟨Z3351,(R Z6959 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z1132,Z4494,Z1132,Z1132⟩,⟨(R Z2051 u39 39),Z5272,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2785,Z5775,Z2785,Z2785⟩,⟨Z3637,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R Z7285 u74 74),(R u1 Z8 1)⟩,⟨Z1137,Z4500,Z1137,Z1137⟩,⟨(R u103 Z2057 103),Z5279,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z2808 u39 39) u63 63),Z5783,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z244,Z3861,(R Z7530 u64 64),Z244⟩,⟨Z1327,Z4676,Z1327,Z1327⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5418,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2947,Z6382,Z2947,Z2947⟩⟩,⟨⟨(R u14 Z465 14),Z4211,(R (R Z7681 u24 24) u64 64),(R u14 Z465 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4817,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z5514,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u108 Z3090 108),(R Z6800 u68 68),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z955,Z4374,Z955,Z955⟩,⟨(R Z1894 u39 39),Z5201,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2647,Z5620,Z2647,Z2647⟩,⟨Z3359,(R Z6978 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R (R (R Z7342 u24 24) u64 64) u75 75),(R u65 Z29 65)⟩,⟨Z1180,Z4532,Z1180,Z1180⟩,⟨Z2083,Z5305,Z2083,Z2083⟩,⟨(R u103 Z2829 103),Z5845,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z294 u78 78),Z3984,(R Z7570 u24 24),(R Z294 u78 78)⟩,⟨Z1401,Z4712,Z1401,Z1401⟩,⟨(R u109 Z2324 109),Z5437,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2984,(R Z6486 u24 24),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4242,(R Z7725 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1752,Z4836,Z1752,Z1752⟩,⟨(R u49 Z2525 49),Z5533,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3206 u125 125),(R (R (R Z6828 u24 24) u64 64) u68 68),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z988,Z4402,Z988,Z988⟩,⟨Z1949,Z5219,Z1949,Z1949⟩,⟨Z2674,Z5667,Z2674,Z2674⟩,⟨Z3427,(R Z7030 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R Z7371 u75 75),(R u65 Z67 65)⟩,⟨Z1233,Z4556,Z1233,Z1233⟩,⟨(R Z2159 u44 44),Z5333,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2870,(R (R Z5982 u24 24) u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u103 Z333 103),Z4012,(R Z7622 u64 64),(R u103 Z333 103)⟩,⟨(R Z1434 u12 12),Z4779,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2358 109),Z5459,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3023,(R Z6598 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4280,(R Z7762 u64 64),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u103 Z1796 103),Z4861,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2557 113),Z5566,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u127 Z3297 127),(R (R Z6855 u64 64) u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z1019,Z4431,Z1019,Z1019⟩,⟨Z1975,Z5238,Z1975,Z1975⟩,⟨Z2746,Z5714,Z2746,Z2746⟩,⟨Z3498,(R Z7084 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R Z7504 u24 24),(R u65 Z130 65)⟩,⟨Z1249,Z4610,Z1249,Z1249⟩,⟨(R Z2212 u44 44),Z5364,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2887,(R Z6106 u75 75),Z2887,Z2887⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4190,(R (R Z7651 u24 24) u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1535 93),Z4797,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2473 108),Z5491,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3054,(R Z6723 u68 68),Z3054,Z3054⟩⟩,⟨⟨Z920,Z4330,(R Z7817 u64 64),Z920⟩,⟨Z1837,Z4890,Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z5588,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3321,(R Z6918 u75 75),Z3321,Z3321⟩⟩,⟨⟨Z1114,Z4464,Z1114,Z1114⟩,⟨Z2030,Z5258,Z2030,Z2030⟩,⟨Z2774,Z5741,Z2774,Z2774⟩,⟨Z3586,(R Z7162 u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3654,(R Z7312 u75 75),(R u1 Z15 1)⟩,⟨Z1142,Z4508,Z1142,Z1142⟩,⟨(R u103 Z2061 103),Z5283,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z2813 u39 39) u63 63),Z5799,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R u14 Z256 14),Z3868,Z7542,(R u14 Z256 14)⟩,⟨Z1351,Z4688,Z1351,Z1351⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5422,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2957,(R Z6406 u92 92),Z2957,Z2957⟩⟩,⟨⟨(R Z483 u12 12),Z4218,(R Z7694 u92 92),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4822,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z5518,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6806 u24 24) u68 68),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z967,Z4379,Z967,Z967⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5205,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2660,Z5643,Z2660,Z2660⟩,⟨Z3385,(R Z6983 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7354 u75 75),(R u65 Z34 65)⟩,⟨Z1187,Z4536,Z1187,Z1187⟩,⟨(R u109 Z2110 109),Z5313,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z5854,Z2840,Z2840⟩⟩,⟨⟨(R Z298 u78 78),Z3992,(R (R Z7577 u24 24) u64 64),(R Z298 u78 78)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u95 95),Z4722,(R (R (R Z1411 u75 75) u92 92) u95 95),(R (R (R Z1411 u75 75) u92 92) u95 95)⟩,⟨(R u45 Z2330 45),Z5441,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2990,(R Z6514 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4246,Z7735,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1758,Z4845,Z1758,Z1758⟩,⟨(R u49 Z2529 49),Z5538,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u127 Z3242 127),(R (R Z6835 u68 68) u92 92),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z993,Z4408,Z993,Z993⟩,⟨Z1962,Z5224,Z1962,Z1962⟩,⟨Z2678,Z5688,Z2678,Z2678⟩,⟨Z3452,(R (R Z7056 u24 24) u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R Z7375 u75 75),Z88⟩,⟨Z1237,Z4575,Z1237,Z1237⟩,⟨Z2170,Z5337,Z2170,Z2170⟩,⟨Z2875,(R Z5998 u68 68),Z2875,Z2875⟩⟩,⟨⟨(R u103 Z341 103),Z4024,(R (R Z7633 u24 24) u92 92),(R u103 Z341 103)⟩,⟨(R u93 Z1485 93),Z4784,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u78 78),Z5464,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u127 Z3031 127),Z6654,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4298,Z7771,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1809 103),Z4866,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2576 49),Z5570,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3301,(R (R Z6862 u64 64) u68 68),Z3301,Z3301⟩⟩,⟨⟨(R Z1037 u92 92),Z4442,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u103 Z2009 103),Z5243,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2754,Z5720,Z2754,Z2754⟩,⟨Z3505,(R Z7096 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3824,(R Z7509 u24 24),Z160⟩,⟨Z1253,Z4651,Z1253,Z1253⟩,⟨Z2229,Z5371,Z2229,Z2229⟩,⟨Z2892,Z6146,Z2892,Z2892⟩⟩,⟨⟨(R u80 Z381 80),Z4198,(R Z7661 u24 24),(R u80 Z381 80)⟩,⟨(R u31 (R u29 Z1556 29) 31),Z4802,(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5496,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6734 u68 68),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z924,Z4344,Z7844,Z924⟩,⟨(R u108 Z1846 108),Z4895,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2614 113),Z5598,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3327,(R Z6948 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z4476,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2044,Z5263,Z2044,Z2044⟩,⟨Z2778,Z5747,Z2778,Z2778⟩,⟨Z3617,(R (R Z7203 u24 24) u74 74),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R Z7323 u75 75),(R u65 Z21 65)⟩,⟨Z1146,Z4518,Z1146,Z1146⟩,⟨(R u103 Z2066 103),Z5295,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u127 Z2818 127),Z5807,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z263,Z3876,Z7552,Z263⟩,⟨(R (R Z1357 u74 74) u92 92),Z4697,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2302 45),Z5427,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2964,(R (R Z6450 u24 24) u92 92),Z2964,Z2964⟩⟩,⟨⟨Z531,Z4228,(R Z7707 u92 92),Z531⟩,⟨Z1723,Z4827,Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z5523,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3183 u30 30) u61 61),(R (R Z6817 u64 64) u68 68),(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨Z971,Z4384,Z971,Z971⟩,⟨Z1934,Z5210,Z1934,Z1934⟩,⟨Z2665,Z5653,Z2665,Z2665⟩,⟨Z3397,Z6995,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R (R Z7361 u64 64) u75 75),(R u1 Z38 1)⟩,⟨(R Z1198 u95 95),Z4542,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u109 Z2122 109),Z5318,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,Z5860,Z2852,Z2852⟩⟩,⟨⟨Z306,Z3999,(R Z7584 u92 92),Z306⟩,⟨Z1417,Z4770,Z1417,Z1417⟩,⟨(R u45 Z2334 45),Z5448,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2994,Z6538,Z2994,Z2994⟩⟩,⟨⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z4258,Z7743,(R (R (R Z776 u75 75) u95 95) u111 111)⟩,⟨Z1762,Z4850,Z1762,Z1762⟩,⟨(R u113 Z2549 113),Z5548,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R Z6842 u68 68),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨Z1003,Z4415,Z1003,Z1003⟩,⟨Z1967,Z5229,Z1967,Z1967⟩,⟨(R (R Z2705 u21 21) u61 61),Z5699,(R (R Z2705 u21 21) u61 61),(R (R Z2705 u21 21) u61 61)⟩,⟨Z3458,(R Z7060 u75 75),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R Z7490 u92 92),(R u1 Z92 1)⟩,⟨Z1241,Z4596,Z1241,Z1241⟩,⟨Z2179,Z5352,Z2179,Z2179⟩,⟨Z2879,Z6030,Z2879,Z2879⟩⟩,⟨⟨(R u103 Z345 103),Z4031,(R (R Z7639 u24 24) u92 92),(R u103 Z345 103)⟩,⟨(R u93 Z1494 93),Z4788,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z5474,Z2435,Z2435⟩,⟨(R u127 Z3037 127),Z6682,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,Z7789,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,Z4872,Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z5575,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3306,(R (R Z6877 u64 64) u68 68),Z3306,Z3306⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4449,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R u103 Z2016 103),Z5248,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2763,Z5732,Z2763,Z2763⟩,⟨Z3531,(R Z7112 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3830,(R Z7516 u92 92),(R Z165 u12 12)⟩,⟨(R u93 Z1292 93),Z4656,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5379,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u113 Z2921 113),(R Z6214 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z389,Z4202,(R Z7665 u24 24),Z389⟩,⟨Z1606,Z4807,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z5501,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6747 u64 64) u68 68),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z928,Z4356,Z928,Z928⟩,⟨(R u108 Z1852 108),Z4901,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2626,Z5603,Z2626,Z2626⟩,⟨Z3335,Z6953,Z3335,Z3335⟩⟩,⟨⟨Z1127,Z4487,Z1127,Z1127⟩,⟨Z2048,Z5268,Z2048,Z2048⟩,⟨Z2782,Z5759,Z2782,Z2782⟩,⟨Z3632,(R (R (R Z7227 u24 24) u74 74) u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,(R (R Z7334 u24 24) u75 75),(R u65 Z25 65)⟩,⟨Z1167,Z4527,Z1167,Z1167⟩,⟨Z2071,Z5300,Z2071,Z2071⟩,⟨(R u127 Z2822 127),Z5839,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z283,Z3881,(R Z7563 u64 64),Z283⟩,⟨Z1368,Z4703,Z1368,Z1368⟩,⟨(R u109 Z2314 109),Z5432,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2978,(R Z6470 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R Z535 u12 12),Z4235,(R Z7719 u92 92),(R Z535 u12 12)⟩,⟨Z1737,Z4832,Z1737,Z1737⟩,⟨(R u113 Z2521 113),Z5528,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3200,(R (R Z6821 u24 24) u68 68),Z3200,Z3200⟩⟩,⟨⟨Z983,Z4395,Z983,Z983⟩,⟨Z1943,Z5215,Z1943,Z1943⟩,⟨Z2670,Z5658,Z2670,Z2670⟩,⟨Z3417,Z7013,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R Z7366 u75 75),(R u1 Z42 1)⟩,⟨Z1229,Z4547,Z1229,Z1229⟩,⟨Z2146,Z5328,Z2146,Z2146⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z5954 u68 68),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z4004,Z7606,(R Z323 u39 39)⟩,⟨Z1424,Z4774,Z1424,Z1424⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5454,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z2998,(R Z6566 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z811 80),Z4270,Z7754,(R u80 Z811 80)⟩,⟨(R Z1787 u39 39),Z4855,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2553 113),Z5554,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u127 Z3293 127),(R (R Z6847 u64 64) u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z1011 u24 24),Z4425,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1971,Z5233,Z1971,Z1971⟩,⟨Z2734,Z5710,Z2734,Z2734⟩,⟨Z3491,(R Z7065 u75 75),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3801,(R Z7500 u64 64),(R u1 Z103 1)⟩,⟨Z1245,Z4603,Z1245,Z1245⟩,⟨Z2208,Z5359,Z2208,Z2208⟩,⟨Z2883,Z6070,Z2883,Z2883⟩⟩,⟨⟨Z354,Z4040,(R Z7643 u24 24),Z354⟩,⟨(R u93 Z1528 93),Z4793,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5478,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u127 Z3043 127),(R (R Z6719 u24 24) u68 68),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z904,Z4322,(R Z7811 u64 64),Z904⟩,⟨Z1828,Z4885,Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z5581,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3317,(R Z6907 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1082 93),Z4454,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5253,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2770,Z5736,Z2770,Z2770⟩,⟨Z3570,(R Z7125 u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,Z7523,(R u65 Z221 65)⟩,⟨Z1307,Z4664,Z1307,Z1307⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5400,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u113 Z2934 113),Z6350,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z399 80),Z4207,(R Z7676 u24 24),(R u80 Z399 80)⟩,⟨(R u80 Z1648 80),Z4811,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2505 49),Z5509,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3083,(R (R Z6794 u24 24) u68 68),Z3083,Z3083⟩⟩,⟨⟨Z933,Z4364,Z933,Z933⟩,⟨(R u108 Z1861 108),Z5196,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2635,Z5611,Z2635,Z2635⟩,⟨Z3352,(R Z6970 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z1133,Z4495,Z1133,Z1133⟩,⟨(R Z2053 u39 39),Z5273,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2786,Z5777,Z2786,Z2786⟩,⟨Z3639,(R (R Z7240 u74 74) u92 92),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40559 ok40559)
