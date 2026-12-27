import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s21877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379409277394614468624) (lf 57349) (lf 57349)) (node (lf 303139) (lf 1008922876843819060) (lf 303139) (lf 303139)) (node (lf 1477220814650114056) (lf 936831195394785294) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 140204310192311)) (node (node (lf 9739988966106397196292) (lf 1008892088638734360) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577765) (lf 138004548124684) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229187940496) (lf 936838892513165334) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3391789)) (node (node (lf 1187857) (lf 7822194192156302082076) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 138000521805862) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 936856485638996004) (lf 1810587) (lf 1810587)) (lf 3375485)) (node (node (lf 118208171548823) (lf 123158188507166) (lf 118208171548823) (lf 118208171548823)) (node (lf 499765) (lf 666607513789169672) (lf 499765) (lf 499765)) (lf 16443613413) (lf 900818892459933748))) (node (node (node (lf 1597587) (lf 6715398548333900709904) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 918844288031883336) (lf 15369412773) (lf 15369412773)) (node (lf 1663115) (lf 130853696028686) (lf 1663115) (lf 1663115)) (lf 3162371)) (node (node (lf 13624254603) (lf 7895990173451506008088) (lf 13624254603) (lf 13624254603)) (node (lf 1360121175480811558) (lf 96767426330644) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 14832803989) (lf 936856484699471894) (lf 14832803989) (lf 14832803989)) (lf 3391803)) (node (node (lf 114910844559497) (lf 7896026204447548293148) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076653869361651925142) (lf 13960085659) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761885) (lf 1107993272284790852) (lf 761885) (lf 761885)) (lf 123158389719056)) (node (node (lf 31337759301653) (lf 864790096044785708) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575599) (lf 882780298318970888) (lf 12953575599) (lf 12953575599)) (lf 16040911015) (lf 116561320345684))) (node (node (node (lf 13221568645) (lf 7822239221555506102288) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 7896161336625625464904) (lf 11208532105) (lf 11208532105)) (node (lf 130305886822541) (lf 96766955618324) (lf 130305886822541) (lf 130305886822541)) (lf 3326217)) (node (node (lf 112709673787531) (lf 900825488791502872) (lf 112709673787531) (lf 112709673787531)) (node (lf 106114751783057) (lf 138000521674774) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967038151) (lf 114360349671456) (lf 14967038151) (lf 14967038151)) (lf 3375437)) (node (node (lf 46731190509587) (lf 7896161312436369653788) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526453) (lf 1130537659237564472) (lf 12953526453) (lf 12953526453)) (node (lf 1826975) (lf 1107999869891428408) (lf 1826975) (lf 1826975)) (lf 107215269888028)) (node (node (lf 828746454143238280) (lf 1008923975818592300) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 936849886690082824) (lf 565315) (lf 565315)) (lf 130307833036972) (lf 139652205142100))) (node (node (node (lf 4764917767) (lf 1144026465202438160) (lf 4764917767) (lf 4764917767)) (node (lf 3154468875) (lf 1130494775062216712) (lf 3154468875) (lf 3154468875)) (node (lf 13624729743) (lf 9076680871163843870740) (lf 13624729743) (lf 13624729743)) (lf 3522845)) (node (node (lf 7527046286980775231620) (lf 1008923974476415000) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 107762541953056) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745049) (lf 129755525972000) (lf 1745049) (lf 1745049)) (lf 3178857)) (node (node (lf 6641530511650192507012) (lf 7895990176750040891422) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548443) (lf 15839395995) (lf 1548443) (lf 1548443)) (lf 1990887) (lf 918821190502998046)) (node (node (lf 8117414155484147122316) (lf 1144031964773924910) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7822338331541218279556) (lf 1108015259832991752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13724904574675183108148) (lf 1143997877899690000)))) (node (node (node (node (lf 1138821) (lf 1008893187613507600) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 954868686333313078) (lf 1400995) (lf 1400995)) (node (lf 14027399367) (lf 828740400520101902) (lf 14027399367) (lf 14027399367)) (lf 2007225)) (node (node (lf 9740205143287027277828) (lf 7379409281792660979736) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 103915460010125) (lf 96767426281486) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309215443) (lf 1062940781591183382) (lf 16309215443) (lf 16309215443)) (lf 3408175)) (node (node (lf 18143082815497) (lf 6641611578635998052380) (lf 18143082815497) (lf 18143082815497)) (node (lf 65424767508519) (lf 138002669289510) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 1098992669294493732) (lf 1728715) (lf 1728715)) (lf 3473789)) (node (node (lf 100615985488007) (lf 7896107270340352737310) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 936830095480487944) (lf 12953559221) (lf 12953559221)) (lf 16443547813) (lf 105565331415094))) (node (node (node (lf 1409359877) (lf 1008901983706660880) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 139651400073288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495237412451287052) (lf 936856484162600974) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3285391)) (node (node (lf 1155085) (lf 864790094702608408) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 1130511268542185492) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330671253) (lf 1062958373777489942) (lf 121510330671253) (lf 121510330671253)) (lf 3522875)) (node (node (lf 936845489248256136) (lf 954868684588482588) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1515577) (lf 15973351579) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 15839396016) (lf 14832804045) (lf 14832804045)) (lf 711652308504789016)) (node (node (lf 18143619751945) (lf 7379517379178834346028) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292319) (lf 130851010773000) (lf 12819292319) (lf 12819292319)) (lf 1108016365720617126) (lf 15033958435))) (node (node (node (lf 11074183301) (lf 900825488254631952) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 139653010751560) (lf 12416589989) (lf 12416589989)) (node (lf 8707854109071898132620) (lf 114359141662740) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3375377)) (node (node (lf 112709673787525) (lf 123158188458008) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460881) (lf 138002669158422) (lf 12953460881) (lf 12953460881)) (node (lf 118211661586583) (lf 13960085536) (lf 118211661586583) (lf 118211661586583)) (lf 3490125)) (node (node (lf 29139004465157) (lf 1144031963565965340) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515701) (lf 138002669535300) (lf 1515701) (lf 1515701)) (node (lf 123709958095056) (lf 9076689904751377694788) (lf 123709958095056) (lf 123709958095056)) (lf 918841536836894748)) (node (node (lf 1302683) (lf 7379517380278345973806) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 936856483759947784) (lf 1614019) (lf 1614019)) (lf 17114718439) (lf 5756068777307456864272))) (node (node (node (lf 11208302727) (lf 1144031962760658960) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 1130511267736879112) (lf 15772000427) (lf 15772000427)) (node (lf 1071978771065159878) (lf 129756331933716) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3473695)) (node (node (lf 25840603750407) (lf 6420178592157042720796) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987297813) (lf 16846028832) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008923978503880856) (lf 130855171833888) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3342697)) (node (node (lf 7822230220957683957892) (lf 7379508364282998194206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 138005219770486) (lf 1564827) (lf 1564827)) (lf 1925315) (lf 105564660326444)) (node (node (lf 86441664234464075638292494) (lf 7896026217641687826484) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1630279) (lf 129751767580684) (lf 1630279) (lf 1630279)) (lf 1103514964915290292) (lf 864776900026007568)))) (node (node (node (node (lf 1138823) (lf 6715389541134645952528) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 7527172402059630149686) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455598217) (lf 1107963581577822222) (lf 114912455598217) (lf 114912455598217)) (lf 2056427)) (node (node (lf 9731907717) (lf 1008893188150378520) (lf 9731907717) (lf 9731907717)) (node (lf 8707655931444491223180) (lf 130852286742542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 129754184466454) (lf 1744981) (lf 1744981)) (lf 3424565)) (node (node (lf 1224996691971768328) (lf 1144009973333082140) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 1130537658029604902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 114361021808678) (lf 1663131) (lf 1663131)) (lf 810737552788455440)) (node (node (lf 7895918115861830975622) (lf 1008922875367424030) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058205) (lf 792716006916276232) (lf 12685058205) (lf 12685058205)) (lf 974951) (lf 123157517459510))) (node (node (node (lf 2483134469) (lf 7379508356586416799760) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 963886881375436884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323595) (lf 1108015260235644942) (lf 130306155323595) (lf 130306155323595)) (lf 3449251)) (node (node (lf 24740957921293) (lf 1008905282778464280) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 138004682407956) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 1107999867609726998) (lf 65426780905495) (lf 65426780905495)) (lf 3195205)) (node (node (lf 10134659219) (lf 7527172387765978988572) (lf 10134659219) (lf 10134659219)) (node (lf 171527639564312) (lf 135251742646390) (lf 171527639564312) (lf 171527639564312)) (node (lf 15101321431) (lf 7305793459875714990136) (lf 15101321431) (lf 15101321431)) (lf 900827138058944536)) (node (node (lf 10330428900450345598996) (lf 123158188621868) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17114325151) (lf 792724803009429512) (lf 17114325151) (lf 17114325151)) (lf 15906726091) (lf 17047224483))) (node (node (node (lf 1105927) (lf 123158188392464) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 139653010866262) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040730827) (lf 936838892378947604) (lf 16040730827) (lf 16040730827)) (lf 3277079)) (node (node (lf 95118293049477) (lf 7896107267041817853976) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 1130537656955863062) (lf 12282405043) (lf 12282405043)) (node (lf 1761493) (lf 882806686598234144) (lf 1761493) (lf 1761493)) (lf 3539285)) (node (node (lf 99516339626131) (lf 7527046288075924013086) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 1130537660042870852) (lf 12953526425) (lf 12953526425)) (node (lf 942183) (lf 129756332343366) (lf 942183) (lf 942183)) (lf 123155771580444)) (node (node (lf 18143888187405) (lf 963875885051199534) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 936857583271591944) (lf 1613893) (lf 1613893)) (lf 16443662547) (lf 6641512492847125954576))) (node (node (node (lf 13355835527) (lf 6420169582758764707864) (lf 13355835527) (lf 13355835527)) (node (lf 1351104630041640972) (lf 138004548091912) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1071978770662473870) (lf 747680004065984534) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3309861)) (node (node (lf 10671497359) (lf 7526983236581629083676) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025317) (lf 138005219033120) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 135253889826848) (lf 778323) (lf 778323)) (lf 3342709)) (node (node (lf 47830836387863) (lf 7379517371482252951582) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056371) (lf 138005085782132) (lf 2056371) (lf 2056371)) (lf 8929278100447367282850) (lf 123158389948460)) (node (node (lf 999886538786652302) (lf 123158188687412) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503909063) (lf 792724803277864972) (lf 15503909063) (lf 15503909063)) (lf 1684411688424226870) (lf 7895909104260166680592)))) (node (node (node (node (lf 1204363) (lf 7895981161854204739600) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 1144024268729286710) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1062940781054312462) (lf 1663051) (lf 1663051)) (lf 1148555360443678910)) (node (node (lf 13490135177) (lf 7527046284777389129752) (lf 13490135177) (lf 13490135177)) (node (lf 1433647) (lf 85222083526676) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 936849887629606934) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3424567)) (node (node (lf 114910844559503) (lf 7822230220953321111580) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802102669463) (lf 107763951951940) (lf 135802102669463) (lf 135802102669463)) (node (lf 761941) (lf 129754721550392) (lf 761941) (lf 761941)) (lf 107215269789712)) (node (node (lf 7896026205551422750854) (lf 139653010407454) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 936831194992132104) (lf 4228309039) (lf 4228309039)) (lf 7986798631) (lf 109964250579016))) (node (node (node (lf 4630814725) (lf 1008905282241593360) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 139652339597398) (lf 15503646887) (lf 15503646887)) (node (lf 130306155323589) (lf 7305586274501646270484) (lf 130306155323589) (lf 130306155323589)) (lf 3211529)) (node (node (lf 80999653353768227677749252) (lf 7527091320773662916632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751783085) (lf 137998775877654) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419007622332438) (lf 1107975676205760544) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211591)) (node (node (lf 14161207443) (lf 1144024266984456220) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719513) (lf 138002669436984) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827031) (lf 1062958376059191352) (lf 1827031) (lf 1827031)) (lf 810737553593761820)) (node (node (lf 10268893321) (lf 1144024268058198060) (lf 10268893321) (lf 10268893321)) (node (lf 106115624304824) (lf 114361021562888) (lf 106115624304824) (lf 106115624304824)) (lf 130307900154029) (lf 139651400097864))) (node (node (node (lf 4764803079) (lf 1008916277358034960) (lf 4764803079) (lf 4764803079)) (node (lf 101166882275464) (lf 698140414741495816) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027382927) (lf 1062950677061763092) (lf 14027382927) (lf 14027382927)) (lf 3391773)) (node (node (lf 6346382602072256233604) (lf 7896125281440327368728) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308953267) (lf 11812429856) (lf 16308953267) (lf 16308953267)) (node (lf 1761481) (lf 130854232195104) (lf 1761481) (lf 1761481)) (lf 3391835)) (node (node (lf 117108257235077) (lf 1144008873955655710) (lf 117108257235077) (lf 117108257235077)) (node (lf 11584834534455200006170) (lf 129755660902470) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990885) (lf 135255769612406) (lf 1990885) (lf 1990885)) (lf 819741998096760862)) (node (node (lf 846763051944411276) (lf 1144024268192415790) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747322053) (lf 129756331835400) (lf 117111747322053) (lf 117111747322053)) (lf 2007157) (lf 7526956208386795044880))) (node (node (node (lf 1122313) (lf 7379400274593406222360) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 738675560435449868) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 891795194289324054) (lf 14027399313) (lf 14027399313)) (lf 3260711)) (node (node (lf 96217938911367) (lf 6420241642551826022428) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 114360216412196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 936839992964333604) (lf 1827037) (lf 1827037)) (lf 3342711)) (node (node (lf 84022336846697872777953286) (lf 900825489194156062) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150015983770) (lf 7231754255613330292744) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 827429) (lf 123158389964846)) (node (node (lf 18144022470681) (lf 1144024268595068980) (lf 18144022470681) (lf 18144022470681)) (node (lf 4899528773) (lf 129756331868172) (lf 4899528773) (lf 4899528773)) (lf 17114783959) (lf 6420178585559972954128))))) (node (node (node (node (node (lf 155653) (lf 7526983229984559317008) (lf 155653) (lf 155653)) (node (lf 319523) (lf 139653010587700) (lf 319523) (lf 319523)) (node (lf 114912455614661) (lf 738668406630514702) (lf 114912455614661) (lf 114912455614661)) (lf 9372058511608756486326)) (node (node (lf 9740205138888510980100) (lf 1144000077459849240) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 1130538755796418572) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1062939682079539222) (lf 1728595) (lf 1728595)) (lf 3457325)) (node (node (lf 9346855575561) (lf 7895981168451274506268) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 1130504672680280102) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827019) (lf 936857585150640164) (lf 1827019) (lf 1827019)) (lf 3391869)) (node (node (lf 118209782161559) (lf 139650862923806) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 6789068426640514777096) (lf 4094009373) (lf 4094009373)) (lf 15906676933) (lf 954862082686738484))) (node (node (node (lf 7158066364012550996100) (lf 7527055287578597376016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 954873085050912840) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 1107982274886811662) (lf 1679437) (lf 1679437)) (lf 3187075)) (node (node (lf 11476787339) (lf 1008901984243531800) (lf 11476787339) (lf 11476787339)) (node (lf 1360112928808026126) (lf 138000521658388) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16443416773) (lf 1062957274265845782) (lf 16443416773) (lf 16443416773)) (lf 3440955)) (node (node (lf 792713258540826760) (lf 1008906382558543900) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9076626847213796245654) (lf 16846028976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 114362498285638) (lf 15101305045) (lf 15101305045)) (lf 139648916652048)) (node (node (lf 18143619768329) (lf 7379508371979579588652) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575583) (lf 891787497707929608) (lf 12953575583) (lf 12953575583)) (lf 16577781959) (lf 117660630409302))) (node (node (node (lf 10000375941) (lf 7896026197850478526480) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 1144030867007111240) (lf 12416589991) (lf 12416589991)) (node (lf 8707854109071898132676) (lf 828743699054985236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195149)) (node (node (lf 95118293049483) (lf 918839887301017624) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953460909) (lf 1130504671606538262) (lf 12953460909) (lf 12953460909)) (node (lf 16577650887) (lf 1107976775717404704) (lf 16577650887) (lf 16577650887)) (lf 3391821)) (node (node (lf 29139004497941) (lf 1008922875233206300) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288703129) (lf 1130538758749208632) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114587295) (lf 1108015263054217272) (lf 17114587295) (lf 17114587295)) (lf 900805692213452828)) (node (node (lf 237595) (lf 139653010522156) (lf 237595) (lf 237595)) (node (lf 581699) (lf 1062950676256456712) (lf 581699) (lf 581699)) (lf 1067481769849749676) (lf 139652204494915))) (node (node (node (lf 4765048839) (lf 7896161305839299887120) (lf 4765048839) (lf 4765048839)) (node (lf 7181033515) (lf 96767426232328) (lf 7181033515) (lf 7181033515)) (node (lf 16040681615) (lf 936857584076898324) (lf 16040681615) (lf 16040681615)) (lf 3359007)) (node (node (lf 7527046286980976582788) (lf 1144031963297529880) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339638464533) (lf 138001863180320) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843401) (lf 1107993268392067104) (lf 1843401) (lf 1843401)) (lf 3211625)) (node (node (lf 7822122132367603810436) (lf 1008901984646184990) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056381) (lf 15973613723) (lf 2056381) (lf 2056381)) (lf 1892547) (lf 954849988058832926)) (node (node (lf 1302559) (lf 139653010538542) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 5534689831825006821388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443662517) (lf 5829873768000938803216)))) (node (node (node (node (lf 1204357) (lf 1144001176434622480) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 963875885588070454) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 891790796242812942) (lf 114912455614601) (lf 114912455614601)) (lf 16510779576)) (node (node (lf 9731907719) (lf 7526983234382605828120) (lf 9731907719) (lf 9731907719)) (node (lf 130303739076749) (lf 138000521609230) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 828759098526203926) (lf 14430134419) (lf 14430134419)) (lf 3440943)) (node (node (lf 10035172900632860393480) (lf 7822203199355556839452) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424767508503) (lf 129753513418790) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056403) (lf 1107999868549251108) (lf 2056403) (lf 2056403)) (lf 3506557)) (node (node (lf 118208171532423) (lf 1008916278297559070) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 1062930885046861832) (lf 12953559213) (lf 12953559213)) (lf 15369543845) (lf 107215270101046))) (node (node (node (lf 2483101701) (lf 1144009972527775760) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 963882483328925772) (lf 1368103) (lf 1368103)) (node (lf 1495245658989871116) (lf 129756331884558) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 3293443)) (node (node (lf 24740152582155) (lf 7379508360984463310872) (lf 24740152582155) (lf 24740152582155)) (node (lf 131403519221927) (lf 1130512368053829652) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704470204565) (lf 9076689879462610255894) (lf 134704470204565) (lf 134704470204565)) (lf 3350935)) (node (node (lf 936845489248239752) (lf 963875883843239964) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339772813337) (lf 16846274736) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803997) (lf 135253890302070) (lf 14832803997) (lf 14832803997)) (lf 105564056256536)) (node (node (lf 31338296188949) (lf 1008906383632285740) (lf 31338296188949) (lf 31338296188949)) (node (lf 17114325175) (lf 1107960283042938888) (lf 17114325175) (lf 17114325175)) (lf 827465) (lf 15033958563))) (node (node (node (lf 13221666949) (lf 918839886764146704) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 1144031966787190860) (lf 11879620745) (lf 11879620745)) (node (lf 8707854107422429315212) (lf 129752304451604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3408145)) (node (node (lf 95118293082253) (lf 139650862874648) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 129752775180310) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804116164759) (lf 15839133728) (lf 135804116164759) (lf 135804116164759)) (lf 3375445)) (node (node (lf 46732801187861) (lf 139653010391068) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 129755526684740) (lf 12416622745) (lf 12416622745)) (node (lf 843877) (lf 129756332326980) (lf 843877) (lf 843877)) (lf 954848888547205148)) (node (node (lf 1269907) (lf 7896026214343152943150) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 1062957273326321672) (lf 1630403) (lf 1630403)) (lf 17114718383) (lf 5829855753602429288464))) (node (node (node (lf 13355786375) (lf 139653010292752) (lf 13355786375) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 1130512367248523272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 999913480043151502) (lf 1107999867475509268) (lf 999913480043151502) (lf 999913480043151502)) (lf 3490079)) (node (node (lf 9961376916589078724614) (lf 6641539521041959993372) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93091568025198314593337364) (lf 15838961696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778333) (lf 1107994367903711264) (lf 778333) (lf 778333)) (lf 3285391)) (node (node (lf 7822230220957885309060) (lf 7822230222052832739358) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056383) (lf 15973843099) (lf 2056383) (lf 2056383)) (lf 1925283) (lf 123156845396003)) (node (node (lf 86441664369572614550798358) (lf 1008906384169156660) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12027736550504451858498) (lf 1107962482066194444) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 2023543) (lf 7379400270195359711248)))) (node (node (node (node (lf 1204359) (lf 7379472327789397770256) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 7822320307239519846454) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495625) (lf 936838891976294414) (lf 13490495625) (lf 13490495625)) (lf 208914994659388)) (node (node (lf 10268778629) (lf 1144001176971493400) (lf 10268778629) (lf 10268778629)) (node (lf 8707709976289488486540) (lf 138004682358798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327135043605) (lf 130853696094230) (lf 64327135043605) (lf 64327135043605)) (lf 3522869)) (node (node (lf 79724190736521) (lf 864790094971043868) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669491) (lf 1130538757541249062) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956932425629850) (lf 936857585284857894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 819734301515366416)) (node (node (lf 7896026205551489900690) (lf 1144030864188538910) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12684992669) (lf 6789077433839769534472) (lf 12684992669) (lf 12684992669)) (lf 843847) (lf 123158390030390))) (node (node (node (lf 4630618117) (lf 7527082309176361648144) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 123159530963028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082829) (lf 675621310113693716) (lf 114912724082829) (lf 114912724082829)) (lf 3514795)) (node (node (lf 42333143965709) (lf 1144013271599579160) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 1130537656821645332) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104422856248672326) (lf 1108015260772515862) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293509)) (node (node (lf 12013707411) (lf 7822320292945868685340) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 138005219508342) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843423) (lf 936856486981173304) (lf 1843423) (lf 1843423)) (lf 954846689523949592)) (node (node (lf 84122774184073) (lf 7527172396562072010796) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557171377) (lf 7305658325498614562824) (lf 106115557171377) (lf 106115557171377)) (lf 15906726059) (lf 17047224387))) (node (node (node (lf 1006706695) (lf 139650862809104) (lf 1006706695) (lf 1006706695)) (node (lf 101166882275492) (lf 1130481580922486792) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027415695) (lf 7231952420594004721684) (lf 14027415695) (lf 14027415695)) (lf 3326231)) (node (node (lf 112710479093893) (lf 1008916277894905880) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 1130538756467507222) (lf 12148170899) (lf 12148170899)) (node (lf 15101255881) (lf 891813885987192864) (lf 15101255881) (lf 15101255881)) (lf 3359063)) (node (node (lf 86321931657349) (lf 7822194193255813709854) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515673) (lf 1130538759554515012) (lf 1515673) (lf 1515673)) (node (lf 106994141370981130044981282) (lf 1107999870830952518) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 123155771842588)) (node (node (lf 85837127663781805736280084) (lf 123158188638254) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734412161093) (lf 1062958372837965832) (lf 46734412161093) (lf 46734412161093)) (lf 16577880275) (lf 6715299469142098378768))) (node (node (node (lf 11208417415) (lf 6641530511643681980440) (lf 11208417415) (lf 11208417415)) (node (lf 1351112876580225036) (lf 138004682309640) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 15101206733) (lf 96767089836054) (lf 15101206733) (lf 15101206733)) (lf 3326245)) (node (node (lf 11745239183) (lf 7822131141761518780444) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 96768030367780) (lf 134702322458773) (lf 134702322458773)) (node (lf 778315) (lf 135255768875040) (lf 778315) (lf 778315)) (lf 3162487)) (node (node (lf 47832447000599) (lf 7822239229252087496734) (lf 47832447000599) (lf 47832447000599)) (node (lf 1400987) (lf 135255768875035) (lf 1400987) (lf 1400987)) (lf 1876069) (lf 139649520787500)) (node (node (lf 999903581552459926) (lf 139650863104052) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14430036103) (lf 891809492638416908) (lf 14430036103) (lf 14430036103)) (lf 17114783987) (lf 1008892088101863440)))) (node (node (node (node (lf 1335435) (lf 1008900884195016720) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 7896125297933001785398) (lf 11611185285) (lf 11611185285)) (node (lf 1679563) (lf 828759097989333006) (lf 1679563) (lf 1679563)) (lf 1148555360443547838)) (node (node (lf 7379382255801213173892) (lf 7895981166252251250712) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841409253391) (lf 137998641659924) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916741) (lf 1062950677195980822) (lf 14295916741) (lf 14295916741)) (lf 3178809)) (node (node (lf 97316510998665) (lf 7896017197248293535772) (lf 97316510998665) (lf 97316510998665)) (node (lf 135801968320663) (lf 138001864065092) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 891820490170613828) (lf 6241820701) (lf 6241820701)) (lf 900809545336029200)) (node (node (lf 1253401) (lf 7527055302971760164908) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 1062931984558505992) (lf 4228309023) (lf 4228309023)) (lf 6912794663) (lf 112163273834572))) (node (node (node (lf 9463472261) (lf 1144013271062708240) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 17047486656) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 936831195797438484) (lf 114912724033677) (lf 114912724033677)) (lf 3227913)) (node (node (lf 81000833945388945089052676) (lf 7896026202248525037592) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524526737) (lf 738675561106538518) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134471) (lf 96768163627040) (lf 14430134471) (lf 14430134471)) (lf 3293511)) (node (node (lf 7748434236364146507923) (lf 7822338307344378200092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 129754721378360) (lf 12953526455) (lf 12953526455)) (node (lf 17114587351) (lf 9076689898154307928120) (lf 17114587351) (lf 17114587351)) (lf 810733699330375708)) (node (node (lf 12416393367) (lf 7896125292435443646508) (lf 12416393367) (lf 12416393367)) (node (lf 106115624304816) (lf 129754184351752) (lf 106115624304816) (lf 106115624304816)) (lf 130307497500845) (lf 963882476215304259))) (node (node (node (lf 2617368583) (lf 1144024266179149840) (lf 2617368583) (lf 2617368583)) (node (lf 101166882259080) (lf 1130485978969063432) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040845521) (lf 7305793440084505690132) (lf 16040845521) (lf 16040845521)) (lf 3440925)) (node (node (lf 7526974222789667537028) (lf 1144026465739309080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308920467) (lf 16845766688) (lf 16308920467) (lf 16308920467)) (node (lf 1761433) (lf 1107986671322202144) (lf 1761433) (lf 1761433)) (lf 3318163)) (node (node (lf 117110136316053) (lf 6641611579735509680158) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 138004548599878) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 135255904059510) (lf 1876163) (lf 1876163)) (lf 105564056305694)) (node (node (lf 990878240020267148) (lf 7896125293534955274286) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 1098992667415445512) (lf 117111747289221) (lf 117111747289221)) (lf 7852679221) (lf 7822104113566684741648))) (node (node (node (lf 13745036271623) (lf 7526974227183351070744) (lf 13745036271623) (lf 13745036271623)) (node (lf 95119232770189) (lf 96767426265100) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 129752438669334) (lf 15101206673) (lf 15101206673)) (lf 3309863)) (node (node (lf 10671480967) (lf 6641602571436743295004) (lf 10671480967) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 138002669273124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 891809494249029668) (lf 1810643) (lf 1810643)) (lf 3449251)) (node (node (lf 84023517546404981246148614) (lf 918839887703670814) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 639585916024897544) (lf 1548349) (lf 1548349)) (lf 7852564549) (lf 139649655005230)) (node (node (lf 18144022470673) (lf 7822338320538517733428) (lf 18144022470673) (lf 18144022470673)) (node (lf 40136939708425) (lf 1108015260101427212) (lf 40136939708425) (lf 40136939708425)) (lf 17114783927) (lf 6641539514444890226704))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822131135164449013776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 900825490804768822) (lf 1351843) (lf 1351843)) (node (lf 13490512069) (lf 747675606019473422) (lf 13490512069) (lf 13490512069)) (lf 2023669)) (node (node (lf 9740205143286557491204) (lf 6641539518842936737816) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812916909) (lf 698140415144149006) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 7305658333195195957270) (lf 5839167571) (lf 5839167571)) (lf 3506477)) (node (node (lf 18143082831885) (lf 1008900885000323100) (lf 18143082831885) (lf 18143082831885)) (node (lf 65424767508531) (lf 1130511269750145062) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056415) (lf 129756332064804) (lf 2056415) (lf 2056415)) (lf 3416479)) (node (node (lf 100615985488019) (lf 7527172388865490616350) (lf 100615985488019) (lf 100615985488019)) (node (lf 499757) (lf 7231790284410349322248) (lf 499757) (lf 499757)) (lf 15906676901) (lf 963869282075697204))) (node (node (node (lf 1089541) (lf 7822203192758487072784) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 963880284305670216) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495245658989871172) (lf 936849887092736014) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 3195139)) (node (node (lf 13624270987) (lf 1144009973064646680) (lf 13624270987) (lf 13624270987)) (node (lf 1360121175480811534) (lf 1130504671472320532) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 14295802005) (lf 9076680872263355498518) (lf 14295802005) (lf 14295802005)) (lf 3473723)) (node (node (lf 936828446616682632) (lf 900825489059938332) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651826838) (lf 15839133851) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 129755661074502) (lf 15101305037) (lf 15101305037)) (lf 139647640952848)) (node (node (lf 31338296188951) (lf 7822230229749414133804) (lf 31338296188951) (lf 31338296188951)) (node (lf 17114341567) (lf 114358336356360) (lf 17114341567) (lf 17114341567)) (lf 16577781927) (lf 117660629778499))) (node (node (node (lf 11074117765) (lf 1008906381753237520) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 1008923977697640520) (lf 11879637129) (lf 11879637129)) (node (lf 8117504253868195217548) (lf 882786895388737556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3244301)) (node (node (lf 112710479093899) (lf 954868684320047128) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879686289) (lf 1130511268676403222) (lf 11879686289) (lf 11879686289)) (node (lf 14430036119) (lf 101166881374240) (lf 14430036119) (lf 14430036119)) (lf 3440973)) (node (node (lf 46731190542357) (lf 1144030864054321180) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 1130512371275055172) (lf 12953526453) (lf 12953526453)) (node (lf 15101321425) (lf 936857587298123844) (lf 15101321425) (lf 15101321425)) (lf 900827138327379996)) (node (node (lf 253979) (lf 1008905284254859310) (lf 253979) (lf 253979)) (node (lf 614467) (lf 1071957875511197704) (lf 614467) (lf 614467)) (lf 130307430383788) (lf 139652338729027))) (node (node (node (lf 9597689991) (lf 1144030863249014800) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 138000521560072) (lf 11745468587) (lf 11745468587)) (node (lf 14966907023) (lf 1062958373643272212) (lf 14966907023) (lf 14966907023)) (lf 3408159)) (node (node (lf 1171471) (lf 139653010358296) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 108862053597216) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843353) (lf 114362497417248) (lf 1843353) (lf 1843353)) (lf 3260777)) (node (node (lf 7822230220957885309074) (lf 1144009973467299870) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 16846274768) (lf 1564851) (lf 1564851)) (lf 1892515) (lf 139648916766750)) (node (node (lf 18144022421519) (lf 864791196093300788) (lf 18144022421519) (lf 18144022421519)) (node (lf 8412670170696942895236) (lf 7231790286609372577804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443547829) (lf 6420169578360718196752)))) (node (node (node (node (lf 1335429) (lf 6420241635954756255760) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 123158188703798) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 114358739009550) (lf 13490512009) (lf 13490512009)) (lf 2089211)) (node (node (lf 110510650499207) (lf 7822131139562495524888) (lf 110510650499207) (lf 110510650499207)) (node (lf 6936768500368374268044) (lf 114359612325902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16309182611) (lf 882802294054748182) (lf 16309182611) (lf 16309182611)) (lf 3457327)) (node (node (lf 1224996691971784716) (lf 7895990175650529263644) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 30239992635415) (lf 138004548337702) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728667) (lf 1108015261712039972) (lf 1728667) (lf 1728667)) (lf 3539325)) (node (node (lf 118209782210711) (lf 1144024267118673950) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 675614713043927048) (lf 12953559197) (lf 12953559197)) (lf 1099008066820014244) (lf 918834384642531382))) (node (node (node (lf 4630585349) (lf 6715425569931664982032) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199943) (lf 123158994092108) (lf 30239724199943) (lf 30239724199943)) (node (lf 1495245658989821964) (lf 130855843512334) (lf 1495245658989821964) (lf 1495245658989821964)) (lf 3318163)) (node (node (lf 15944059559941) (lf 7527082313574408159256) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403519221903) (lf 138002669142036) (lf 131403519221903) (lf 131403519221903)) (node (lf 9003002017000365523092) (lf 129756331950102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3547567)) (node (node (lf 1204243) (lf 123158188490780) (lf 1204243) (lf 1204243)) (node (lf 1405154423445291032) (lf 134152231018612) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14832738461) (lf 15973843120) (lf 14832738461) (lf 14832738461)) (lf 105563317362712)) (node (node (lf 31337759285257) (lf 900825490133680172) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819226783) (lf 792723703497785352) (lf 12819226783) (lf 12819226783)) (lf 197918938923080) (lf 15033958467))) (node (node (node (lf 13221798021) (lf 954868683783176208) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 139653010784332) (lf 12416491657) (lf 12416491657)) (node (lf 8707854109071898083468) (lf 1098959680723746836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3457297)) (node (node (lf 112710479126669) (lf 7527172385566955733016) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 138004548206614) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 15973351456) (lf 135804116066455) (lf 135804116066455)) (lf 3391829)) (node (node (lf 86321931657363) (lf 6420241643651337650206) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 138004548583492) (lf 12953526425) (lf 12953526425)) (node (lf 942181) (lf 1107999870696734788) (lf 942181) (lf 942181)) (lf 954870333855924252)) (node (node (lf 1269899) (lf 1008906383766503470) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 9002893888271801679880) (lf 1663171) (lf 1663171)) (lf 1144045712696983726) (lf 6346364587667236257808))) (node (node (node (lf 10134610055) (lf 5829873772398985314328) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 138002669043720) (lf 1417261) (lf 1417261)) (node (lf 1071978771065159822) (lf 1108015260638298132) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 3178789)) (node (node (lf 9731956875) (lf 864778000342958108) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740181) (lf 134150821412896) (lf 101716973740181) (lf 101716973740181)) (node (lf 761931) (lf 15839395872) (lf 761931) (lf 761931)) (lf 3482023)) (node (node (lf 1237015) (lf 1008905283181117470) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 16846274796) (lf 1466539) (lf 1466539)) (lf 1990851) (lf 123156846370860)) (node (node (lf 86441664369572614550798350) (lf 954868686199095348) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12027736542807803314182) (lf 936838891842076684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1684411689229533238) (lf 7526974222785304559632)))) (node (node (node (node (lf 1335431) (lf 7527046280379342618640) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 7896107283534492270646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399305) (lf 792724803412082702) (lf 14027399305) (lf 14027399305)) (lf 140204310388927)) (node (node (lf 10268844169) (lf 864785696656031768) (lf 10268844169) (lf 10268844169)) (node (lf 8707709974640019669132) (lf 698140415546802196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308438262509879364) (lf 7231952421693516349462) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3359031)) (node (node (lf 97316511015049) (lf 7379508363183486566428) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802505339063) (lf 101166882185272) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810525) (lf 1108015261846257702) (lf 1810525) (lf 1810525)) (lf 105564056190992)) (node (node (lf 7896026202252887867526) (lf 1008923974879068190) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864795044384964764) (lf 7231799291609604079624) (lf 864795044384964764) (lf 864795044384964764)) (lf 843815) (lf 139650191876150))) (node (node (node (lf 2483200005) (lf 7822230214356251344912) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 139652205379668) (lf 12282355879) (lf 12282355879)) (node (lf 130305886871749) (lf 6789077440436839301140) (lf 130305886871749) (lf 130305886871749)) (lf 3547567)) (node (node (lf 42334217707533) (lf 864791194214252568) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715651726) (lf 1130538756333289492) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12617996332616565440534) (lf 891802890870751264) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3342661)) (node (node (lf 14161191059) (lf 7896107269240841109532) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 1130511270958104632) (lf 12416639157) (lf 12416639157)) (node (lf 17114603743) (lf 9076680890955053170744) (lf 17114603743) (lf 17114603743)) (lf 139648177823768)) (node (node (lf 101715094462613) (lf 7822320301741961707564) (lf 101715094462613) (lf 101715094462613)) (node (lf 869299194305118384) (lf 882802293115224072) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040943787) (lf 954873077803057219))) (node (node (node (lf 1543577607) (lf 7527172381168909221904) (lf 1543577607) (lf 1543577607)) (node (lf 96768164659336) (lf 698139315229851656) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966988999) (lf 7305739396888977145876) (lf 14966988999) (lf 14966988999)) (lf 3424537)) (node (node (lf 112711552835717) (lf 1144024266716020760) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 90170355646496) (lf 16308936883) (lf 16308936883)) (node (lf 1843415) (lf 114361557778464) (lf 1843415) (lf 1843415)) (lf 3408215)) (node (node (lf 99516339658901) (lf 7895981169550786134046) (lf 99516339658901) (lf 99516339658901)) (node (lf 499755) (lf 114362498113606) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 1108015263993741382) (lf 1892581) (lf 1892581)) (lf 139648446259228)) (node (node (lf 85837127663781805736280076) (lf 139650863054894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681079912863791333380) (lf 9002902895471056437256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577880243) (lf 864774701002719248))) (node (node (node (lf 13355901063) (lf 6715317487938654404632) (lf 13355901063) (lf 13355901063)) (node (lf 1351112876580175884) (lf 1130537656016338952) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14027432081) (lf 828744798566613014) (lf 14027432081) (lf 14027432081)) (lf 3162407)) (node (node (lf 96217938911371) (lf 7895918118056491204636) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 828752501791981604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 680011) (lf 135255903092768) (lf 680011) (lf 680011)) (lf 3252619)) (node (node (lf 30238650327059) (lf 1008906382692761630) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056363) (lf 138005085798516) (lf 2056363) (lf 2056363)) (lf 958565) (lf 105564794544174)) (node (node (lf 999903581552459918) (lf 7822320306140008218676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8486466154191170060422) (lf 1062950676524892172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577880247) (lf 1144000076922978320)))) (node (node (node (node (lf 1597579) (lf 1144008873016131600) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 1008923976489680950) (lf 15369347237) (lf 15369347237)) (node (lf 13758980235) (lf 891809492772634638) (lf 13758980235) (lf 13758980235)) (lf 1148555359906676926)) (node (node (lf 1006739467) (lf 1008900884731887640) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 1130494775867523092) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916693) (lf 1071957876450721814) (lf 14295916693) (lf 14295916693)) (lf 3277113)) (node (node (lf 114908697043081) (lf 1008905283046899740) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 108863463579718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761933) (lf 114362364067908) (lf 761933) (lf 761933)) (lf 900827137522073616)) (node (node (lf 18143619768341) (lf 1008901985585709100) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228243487) (lf 1071939183813246984) (lf 4228243487) (lf 4228243487)) (lf 16577847527) (lf 116561118781524))) (node (node (node (lf 10000343173) (lf 7379517363785671557136) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1008918480139419720) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323533) (lf 1062931985363812372) (lf 130306155323533) (lf 130306155323533)) (lf 3260681)) (node (node (lf 86321394720907) (lf 1008906382290108440) (lf 86321394720907) (lf 86321394720907)) (node (lf 12953460911) (lf 1130494776001740822) (lf 12953460911) (lf 12953460911)) (node (lf 16577650899) (lf 828753594659684384) (lf 16577650899) (lf 16577650899)) (lf 3342663)) (node (node (lf 1220629) (lf 7896125283639350624284) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 138004548485176) (lf 12416639129) (lf 12416639129)) (node (lf 14967038111) (lf 129756332228664) (lf 14967038111) (lf 14967038111)) (lf 105564056289308)) (node (node (lf 10268876937) (lf 1144026467081486380) (lf 10268876937) (lf 10268876937)) (node (lf 106115624272048) (lf 7231952413996934955016) (lf 106115624272048) (lf 106115624272048)) (lf 130307833233612) (lf 139651667558467))) (node (node (node (lf 4764852231) (lf 7822338300747308433424) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 85221278220296) (lf 1400875) (lf 1400875)) (node (lf 16040730767) (lf 936856484565254164) (lf 16040730767) (lf 16040730767)) (lf 3473693)) (node (node (lf 7527046280383705464964) (lf 1008922874964770840) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 101158828113947) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843413) (lf 891820483057057824) (lf 1843413) (lf 1843413)) (lf 3514795)) (node (node (lf 99516339626117) (lf 7379481342685233922078) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 1130537660177088582) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 1108019664590389364) (lf 1876131) (lf 1876131)) (lf 105563720015902)) (node (node (lf 990895282651873428) (lf 1144030865262280750) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125907840311429) (lf 1107999866670202888) (lf 125907840311429) (lf 125907840311429)) (lf 7852564533) (lf 7895891089861657165840))) (node (node (node (lf 40133315338247) (lf 7822122132363240767512) (lf 40133315338247) (lf 40133315338247)) (node (lf 103915728511141) (lf 882790748511567884) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724066449) (lf 130851950297110) (lf 114912724066449) (lf 114912724066449)) (lf 3326247)) (node (node (lf 11745353871) (lf 864785696924467228) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 129753379201060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 114361021792292) (lf 1810635) (lf 1810635)) (lf 3187075)) (node (node (lf 87421443301523) (lf 954868684722700318) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074925) (lf 936826796945555464) (lf 4094074925) (lf 4094074925)) (lf 7852564517) (lf 105565197197364)) (node (node (lf 18144022437905) (lf 7896125296833490157620) (lf 18144022437905) (lf 18144022437905)) (node (lf 4899528713) (lf 675618011578810382) (lf 4899528713) (lf 4899528713)) (lf 16577781943) (lf 6715326490739862650896))))) (node (node (node (node (node (lf 1106053) (lf 7895918111459421437968) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 918839889314283574) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 96766552965134) (lf 110514274869385) (lf 110514274869385)) (lf 2023609)) (node (node (lf 9740205143287027277830) (lf 864778000074522648) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577741) (lf 85221680873486) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 936839992024809494) (lf 14430150867) (lf 14430150867)) (lf 3359023)) (node (node (lf 18143082831881) (lf 1144008873821437980) (lf 18143082831881) (lf 18143082831881)) (node (lf 31339772698647) (lf 1130512369261789222) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 130855843692580) (lf 1826971) (lf 1826971)) (lf 3441021)) (node (node (lf 118208171532435) (lf 7822320294045380313118) (lf 118208171532435) (lf 118208171532435)) (node (lf 499741) (lf 7305577260705321746440) (lf 499741) (lf 499741)) (lf 16443547845) (lf 139650056871988))) (node (node (node (lf 872488965) (lf 7895990169053459496976) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 123158725656648) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249052438445024641036) (lf 1062950676659109902) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3219847)) (node (node (lf 7453250302387237781643) (lf 6715425574329711493144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1360121175480778766) (lf 882790749048438804) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 16443416725) (lf 936857584211116054) (lf 16443416725) (lf 16443416725)) (lf 3506491)) (node (node (lf 7674638247921714299016) (lf 918839887569453084) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9076653868811560468630) (lf 16846258352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1107994371796418630) (lf 15101304989) (lf 15101304989)) (lf 702645109250031640)) (node (node (lf 31337759301641) (lf 1008905284120641580) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292335) (lf 129751499145224) (lf 12819292335) (lf 12819292335)) (lf 15503777959) (lf 117660831973462))) (node (node (node (lf 13221601413) (lf 1144014370574352400) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 1144031966518755400) (lf 12416508041) (lf 12416508041)) (node (lf 8707800064226900869260) (lf 891794094777696276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3162383)) (node (node (lf 86321394720901) (lf 963875883574804504) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751766673) (lf 1130512368188047382) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577650839) (lf 108863462883360) (lf 16577650839) (lf 16577650839)) (lf 3457357)) (node (node (lf 46732801155093) (lf 1008923974744850460) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 114362363895876) (lf 12416622745) (lf 12416622745)) (node (lf 15101305041) (lf 1062958376864497732) (lf 15101305041) (lf 15101305041)) (lf 918820090991370268)) (node (node (lf 1286299) (lf 1144013273075974190) (lf 1286299) (lf 1286299)) (node (lf 680003) (lf 7305793433487435923464) (lf 680003) (lf 680003)) (lf 17114718443) (lf 17047486531))) (node (node (node (lf 10134560903) (lf 1008923973939544080) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 1130504670667014152) (lf 11611234443) (lf 11611234443)) (node (lf 16040648847) (lf 9076689878363098628116) (lf 16040648847) (lf 16040648847)) (lf 3440927)) (node (node (lf 25840603766799) (lf 6346391615862070296604) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 138001997414432) (lf 64325255864341) (lf 64325255864341)) (node (lf 1646745) (lf 129755660206112) (lf 1646745) (lf 1646745)) (lf 3309929)) (node (node (lf 7822230218758660702340) (lf 864790095105261598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564843) (lf 138005085552756) (lf 1564843) (lf 1564843)) (lf 1990891) (lf 139648580476958)) (node (node (lf 86440483642843358226989070) (lf 7379517383576880857140) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8412670172895966150788) (lf 1062930885315297292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443416757) (lf 6641530507245635469328)))) (node (node (node (node (lf 1597573) (lf 6641602564839673528336) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 139650863120438) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027399365) (lf 130851413426190) (lf 14027399365) (lf 14027399365)) (lf 2056435)) (node (node (lf 10268778631) (lf 7895918115857467949080) (lf 10268778631) (lf 10268778631)) (node (lf 8707709976289488486564) (lf 129752775114766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8929188018558074372242) (lf 114361021677590) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3506479)) (node (node (lf 1224996691971784712) (lf 1008901984511967260) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424633159703) (lf 138004682555430) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056395) (lf 891809494383247398) (lf 2056395) (lf 2056395)) (lf 3383707)) (node (node (lf 6715326495144419672198) (lf 7896125284738862252062) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058221) (lf 6124994647185017716744) (lf 12685058221) (lf 12685058221)) (lf 1892455) (lf 954863182198366262))) (node (node (node (lf 1409392645) (lf 864790094165737488) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 139651668508748) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082885) (lf 1107999867072856078) (lf 114912724082885) (lf 114912724082885)) (lf 3350935)) (node (node (lf 42332338626565) (lf 7896017195049270280216) (lf 42332338626565) (lf 42332338626565)) (node (lf 131403384971407) (lf 129752775163924) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 130855843577878) (lf 1761367) (lf 1761367)) (lf 3178821)) (node (node (lf 1543675923) (lf 139650862907420) (lf 1543675923) (lf 1543675923)) (node (lf 171527639580696) (lf 138005085290612) (lf 171527639580696) (lf 171527639580696)) (node (lf 6376054815) (lf 135255769350262) (lf 6376054815) (lf 6376054815)) (lf 107215269855256)) (node (node (lf 31338296188937) (lf 963875884916981804) (lf 31338296188937) (lf 31338296188937)) (node (lf 17114325167) (lf 936838891573641224) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 15033983168))) (node (node (node (lf 7231862348606289805445) (lf 963875883037933584) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 139653010849876) (lf 12416589961) (lf 12416589961)) (node (lf 14027415751) (lf 1107966880112705556) (lf 14027415751) (lf 14027415751)) (lf 3490065)) (node (node (lf 112711552868493) (lf 7822320290746845429784) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 138004682424342) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 135251742343200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424597)) (node (node (lf 117108257235091) (lf 7379472335485979164702) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581241) (lf 138004682801220) (lf 1581241) (lf 1581241)) (node (lf 827459) (lf 1108015263859523652) (lf 827459) (lf 827459)) (lf 963856087936163868)) (node (node (lf 1286173) (lf 900825490267897902) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 9076680864566774104072) (lf 1728707) (lf 1728707)) (lf 7986913395) (lf 6420151563962208682000))) (node (node (node (lf 11208351879) (lf 6346382606463792283672) (lf 11208351879) (lf 11208351879)) (node (lf 1351112876580225060) (lf 129752775065608) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1071978771065127054) (lf 738672804677025814) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 3195173)) (node (node (lf 9731956871) (lf 7379409283991684235292) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 135250333057056) (lf 101716973625493) (lf 101716973625493)) (node (lf 761883) (lf 15973613600) (lf 761883) (lf 761883)) (lf 3309941)) (node (node (lf 30238650343447) (lf 864791194616905758) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466523) (lf 134156257550452) (lf 1466523) (lf 1466523)) (lf 1990819) (lf 123156845584428)) (node (node (lf 86441664369572064459407374) (lf 963875885453852724) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 1062939681408450572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13798700558169410289718) (lf 7822122127965194256400)))) (node (node (node (node (lf 1597575) (lf 7822194185559232315408) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 1008916279908171830) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 936859236700815496) (lf 936839991487938574) (lf 936859236700815496) (lf 936859236700815496)) (lf 1148555360443678942)) (node (node (lf 13490069641) (lf 7379472332187444281368) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488437388) (lf 1130485979774369812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544200348022960848916) (lf 7305739397988488773654) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3408183)) (node (node (lf 114908697059465) (lf 7527082315773431414812) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107859607) (lf 138001058758712) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 114361558761528) (lf 6241820749) (lf 6241820749)) (lf 105562780491792)) (node (node (lf 7896026205551489900678) (lf 1144031963700183070) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564735) (lf 7305586267904576503816) (lf 1564735) (lf 1564735)) (lf 7986798663) (lf 139650191089718))) (node (node (node (lf 4630683653) (lf 7896017190651223769104) (lf 4630683653) (lf 4630683653)) (node (lf 12282290311) (lf 123159665180758) (lf 12282290311) (lf 12282290311)) (node (lf 121510062301381) (lf 7231799298206673846292) (lf 121510062301381) (lf 121510062301381)) (lf 3178761)) (node (node (lf 42334217805837) (lf 7379517368183718068248) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 85222217744406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 114360215437344) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162439)) (node (node (lf 12013723795) (lf 1008916278163341340) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 1130512370469748792) (lf 12953526455) (lf 12953526455)) (node (lf 15101321375) (lf 936857586492817464) (lf 15101321375) (lf 15101321375)) (lf 139651064201240)) (node (node (lf 10268893333) (lf 1008916279237083180) (lf 10268893333) (lf 10268893333)) (node (lf 869299194305118384) (lf 891809492369981448) (lf 869299194305118384) (lf 869299194305118384)) (lf 9224444023324234301610) (lf 954873085252239432))) (node (node (node (lf 2617319431) (lf 7822320286348798918672) (lf 2617319431) (lf 2617319431)) (node (lf 101166211170440) (lf 1130484879457419272) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040730823) (lf 936849887495389204) (lf 16040730823) (lf 16040730823)) (lf 3375389)) (node (node (lf 112711552966797) (lf 7822338305145354944536) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 91269867290656) (lf 12282388627) (lf 12282388627)) (node (lf 15101255833) (lf 129754720567328) (lf 15101255833) (lf 15101255833)) (lf 3424599)) (node (node (lf 117108525703317) (lf 1008900885134540830) (lf 117108525703317) (lf 117108525703317)) (node (lf 516139) (lf 138002669551686) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 15973843152) (lf 1925349) (lf 1925349)) (lf 810734798842003486)) (node (node (lf 85837127663780156267462668) (lf 1008916279371300910) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 9076689871766028861448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9224480056519836713138) (lf 7379382255796850196496))) (node (node (node (lf 13356032135) (lf 864776900562878488) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292645) (lf 1130538755527983112) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206729) (lf 882787994900365334) (lf 15101206729) (lf 15101206729)) (lf 3211559)) (node (node (lf 10671480971) (lf 1008893188418813980) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 882795697320525860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765570287955020955674) (lf 1108019656671526944) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3277175)) (node (node (lf 47832447049751) (lf 1144014371513876510) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056347) (lf 1130538762775740532) (lf 2056347) (lf 2056347)) (lf 827461) (lf 123156980588590)) (node (node (lf 8191210140077751713934) (lf 1008916279773954100) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 936857583540027404) (lf 1646665) (lf 1646665)) (lf 17114783975) (lf 6346391609265000529936)))) (node (node (node (node (lf 1335443) (lf 6641611572038928285712) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 139653010604086) (lf 12148056197) (lf 12148056197)) (node (lf 1925323) (lf 129754184400910) (lf 1925323) (lf 1925323)) (lf 9408965512754617893054)) (node (node (lf 9597722763) (lf 864786796167675928) (lf 9597722763) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 96766955577364) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 117112149942421) (lf 7305793441184017317910) (lf 117112149942421) (lf 117112149942421)) (lf 3359035)) (node (node (lf 114910844559501) (lf 7379517370382741323804) (lf 114910844559501) (lf 114910844559501)) (node (lf 9076653869361651925158) (lf 138001998282822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 129755526856772) (lf 6241755165) (lf 6241755165)) (lf 123156242235408)) (node (node (lf 13745439023113) (lf 1144009974406823980) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575607) (lf 828737101985218568) (lf 12953575607) (lf 12953575607)) (lf 16040911047) (lf 116561118134339))) (node (node (node (lf 11074084997) (lf 7527091316375616405520) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 1144026468960534600) (lf 11879637157) (lf 11879637157)) (node (lf 130306960629957) (lf 9002686729286012026900) (lf 130306960629957) (lf 130306960629957)) (lf 3293449)) (node (node (lf 95117487743115) (lf 1144014371111223320) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702673) (lf 96767426347030) (lf 11879702673) (lf 11879702673)) (node (lf 14430134423) (lf 891803990382395424) (lf 14430134423) (lf 14430134423)) (lf 3424585)) (node (node (lf 29139004465171) (lf 1144026466007744540) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515703) (lf 138004682702904) (lf 1515703) (lf 1515703)) (node (lf 2089183) (lf 130855843856440) (lf 2089183) (lf 2089183)) (lf 105563585798172)) (node (node (lf 12416393365) (lf 1008922876306948140) (lf 12416393365) (lf 12416393365)) (node (lf 106115490054320) (lf 7305739390291907379208) (lf 106115490054320) (lf 106115490054320)) (lf 130307833233580) (lf 963886874261880899))) (node (node (node (lf 2617434119) (lf 7896125277042280857616) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 137997836353544) (lf 3154485291) (lf 3154485291)) (node (lf 16040681671) (lf 1062957274131628052) (lf 16040681671) (lf 16040681671)) (lf 3490077)) (node (node (lf 7527046286980976582794) (lf 1144030863785885720) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 101165472088096) (lf 1482805) (lf 1482805)) (node (lf 15101239449) (lf 114362363183136) (lf 15101239449) (lf 15101239449)) (lf 3309923)) (node (node (lf 117110136348821) (lf 7822203200455068467230) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 1130538759688732742) (lf 1548459) (lf 1548459)) (lf 1925351) (lf 107215269904414)) (node (node (lf 990895282651873420) (lf 1008923975952810030) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412670172896167502018) (lf 130857722511368) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852433461) (lf 1008889889078575120))) (node (node (node (lf 40133852274697) (lf 7895909108658213191704) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 129752775098380) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 1107967979624333334) (lf 123709085556881) (lf 123709085556881)) (lf 3375405)) (node (node (lf 6420178585566483398790) (lf 7379472334386467536924) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424645268) (lf 96768164585510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 936849888569131044) (lf 2056413) (lf 2056413)) (lf 3219847)) (node (node (lf 100615985504407) (lf 963875883977457694) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074909) (lf 5534689829625983565832) (lf 4094074909) (lf 4094074909)) (lf 6778560549) (lf 105565196410932)) (node (node (lf 18143888220177) (lf 7896161325630509187124) (lf 18143888220177) (lf 18143888220177)) (node (lf 4899512329) (lf 792716007318929422) (lf 4899512329) (lf 4899512329)) (lf 16577650871) (lf 864777999537651728))))))
set_option maxRecDepth 524288 in
private def p21877 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128c1f24e1d894a058a35bc0511a021adc5d7802d07fe32dc0838c1300de01c40368d131a06320472481a31c5909e6141827906f11ae635886b882f3080c0d2830702f2387411946b79a0201ac681806919f2344c02886b68d5f1b6c33d46238c461aba35bc3f90d6e39261fc85ac9c8f159c2e64e45800e00446828577050e340422080dc9c8716b4720cdbb0dc137061e584071b8138fe67f8e3d834a32da71dc5870946370a6bac3c91ae938e602a817b0006021271bc1a3196d38d61878e209c670fdc20285ad0aee3402718c02b004e2fb22cbc59709620fba717ce1300b238b637380851c571b6c31f43258b4601ac1fa432386460d941924d9f8402367a710c2031c4138a60ca8193001603c404d456d8ada1584713c4c507e938960058007031d388e00381909ba3080c1188dd1010938862ca805f0465387e101812f03420c1c119817b1c3b19e470dc6eb0ca10bfe2fc85fb03250bee17f835d05f5365e2998548832f0ebc6cb4193832e004c0c94e198bf636da2e2c41b08d5170609881608aaf17142ab85c08e131c24341c6ed0d05385e0ed81311af111be2378469014a03fa70ac8e503fe252a709c5930b591ade37086fd0d6e3752708c25f0549383e2c58228893f127c2894e0d813e03620fac36106b614dc0fa40f781ee008a705c72b03fa1d6a704c1310321381e2aa85570b9938161d183b89c07160c6c64e0180c637fe2d68dfd8c461b82689c5930b2a344a6fdc13102cd37e604f80fe9bef14e42894df58cb20de42ea82dc9be70e8c6f24d818392360428945a5840e08f62d2823c9be313e427e84689bdf0d3c1de4ded85860eea354c3590d5a1aa234cc6fb0d3137ae6f4888103f622426f4c1fd03fe23da6f3c8c903fa260207ec3ad01f937366e686e083bf071c0ef4de5869e0ed26f1cde310ee07ec4434de383fa07fc4764de1839a071c06d4ddf88c6144a6eec20904ce008a6e3c0591b8d376e1018dd9861208ca311c6230d6e0fb26ebc0150ae137562cd83ed87860fb26e9c04b02c537466b98636897f04e425f848e9b9f01946774dcd8c461adc1f64dcb810619be33786ff0c7137266b986e09b8f0f0c1f680830d6e1bf431b47078e0e1b3e37d86ce9b8b172c07f846a9b870f242098dc180820f926dfc5710c1e174c28943d587820f525f2c03100722f926dec66d1b771bf435b4c358a02144422242158402085254ac067013529660d481a3035e30d23e9c06500d611aa3e5c7dd0fa605dc3e54a55952a29640ce8a54952b06a40d18a948ba3183c2e84db9883611122e8c5d10a25367e1718579006a085a6c3c32d0cea1bf434d4cef84ca028c07f4cc18262058a071c5430762187206fc0df0012038a0bfc3a902fd0f6629483d9088932fe306853b0c02186a607c1c5073605bc0f544ed874a18342f9861a83e707240f9442d8a6a3032214c42909da10b2606c60d074a18720f4c52f038a07f40b881e90b6f12dc3188666877f23240ff892c82d7107c308853f0b8e18741b385b682cb0594005816a877b0efc1ad83bc8c4f012c1f04625800a189c31240a1814210cc06e46558572361a314c6fb0ca901f61d7861e80f7015402b805900a601f403d8109198230346058c79198e32fc15486290b1e303a65ac5790429303e11f8243196a36e4669462980a2081c121823d19a608fc18d8cb519d615e42c886288ce70f2c3394c0d821201640298c0f181a367c6774db98af218a62d686e50c521a741974db7875618622a6c5ef0a9a16b26dac2d1063d36ce02581669b3704c40ca461f8c1a187a674c6eb0d39330666083010212015c02c805300a2302c6638cbf0552081c11e85a119d13306084805700a6366c66084591809303e084805308b2115c6074d9b8602014437a810900a6366c15582a9181d366e084805900a6366a6d8c3c9040a01340114a938b0610fc1ef46ef8a52144a316cdaf0b59132631686ee88ab113c22a84c90a252a465498a910a2536be6d586e29b5b162c02683e29b571bfc3374673898a10241fa462f8c5e19ca053c1cd014d36a6292841b08e611126d3c60d047a16842d2861e9b4b081c11e4da38262063a6b3c5271acd05661c981dc829f053c0ac80229b432c8422c8b1c83bb14ac0ee4d9f88ba119c6724d9d869a1b5a6cdccc9180e116466340fd8a82072407e81f49b33071c6cc4d978c1a14fc2e5861c8deb081c2d3823c8daf0e2c1dc46458dea1912349c1c71b2d18d631a86928d631bfc35846d38e1e1b4a340c7050d0118c631886d69b3314b46cbc38d03bd365615e83b69b271acc36d86709ad314b46b44d918d221bec32d46198c1a18626c7c6b10dfe1b8a6c6c5af0b7d362e34886fb0e0d36266b2870a9b0f0e2c1da4d85869a0ed232cc20904160de2327c7050cb118ce319864e9b0708641c7828c9b0304e40f9471d879a0f3c289471b8e3a1c6c0114225890a12da06ac0d5044a0a526bfc1c30a42074a6bec48f0a2535ee1c881551abd35e60ef81db0722059a6bbc2cf062105fe0e4817f03e535d62c383e49ae71bf433a468d8dda1a32343c70f0d0d35c609880229adf07240fa47038e0a1c0a331c70f0cc519ae36e866a9adb0d7418f4d6b86820e241da4d69838e035c6b3c39303bd3596319865e9ac704346b0c6590e0a192a0eec1c702ae07726afc1c703b9) (ReplayFast.packedGroup 6 0x1ade6e485ac8bdb000c2f68c8103721adc6808d030dcb15dc2c98dfe8d6f000c71d84131cd117b66288cff1a06000c2f6865199f218fe1228cfc8bdb165c7258d0b0c0a34220bcc41b08d1000e5d781bb07ee0ffc1fe8d011a060f24001805100ae015467c8c810b4e389a001cbaf03760ffc68083c907fa340c1fb8cfd15f62be40018179037e1294025862707ca15642aa85871a1218fc25784c3098a342c64085910dd2173c2f785ed0ded18fe6be84e882f32ebc0dd83ff1a020f241fe8d0307ee05e42628075065905e65d78c510052000c0dd83fd1a0633f4640812f033e05e425784c31a161ba40bd86510bdb1bac33c8e210c7d05e60018baf03760ff468183ff1a020fdc3038d0b0bda392403b8d0919f215d40bc8e348bdb2ebc0dd83fd1a060fdc1ff8d0107920cb668383f482f319d437e86370d6e0202001cbaf03760ffc68083c907fa340c1fb85ed094a012c1f28555000632042628e8080072ebc0dd83ff1a020f242f684a507ee012c1f285871a12189c1fe8d0319fe2bec57c81a7000612bc26084c30976342c2c8830b0b9e17bc37986f90dfa1aac34d865308360cb40bd851305be04b4296816880072ebc67f81a703760ffc68083c90bda12941fb804b07ca15542b983fd1a060fd403880770d6e304c67c85950d7619d437e8cb70c6e0794040800302f117b60dd83f7175e0ffc68083fd1a0633fc1e48c51035a17b4262807507ea15b42aa85a30b4e342c67c8d871cea0b7c68486cd894617a22f6ccff175e31440d681bb07fa340c640812f0d9a12bc2618d0b061605ec2f686528d9b06ec1fb8baf07fa340c67f8c51035a0ffc6808c811cfe0f241fa85a704ad1abe38286cc8a9b081c12b44a98ba2144c09c848e893f160c68242ab8952127a0ddccfd175e1abc0dd84af098613146858c810a9a33fc37482ab0d56190432986e48dd30c3c31f46e59c6e38e22a6c30b034e0aac3558e82855716442a641bb99fa2ebc15581bb00ae18fe1218cf883770aac3578baf1c8a32040dd863f1a1616446ec8075036a0c0418b8cf904063944119463f83761abc7228c8100ea0aac5d785a30632394c71841bb8d5e39146408075055606ec1e586410c7e1b9435586db19f21ba433d82030b2a08cc1808195001616b471985730aea15dc6848e2d1a010f5e1e083d69c8b0aac72e8cf90b2a39146858e351ca319f435586e90b5a15d43048d089c8b2ebc72286af0b46394272ecbaf1c8a1abc2d38e519c6e38c2722c2ab0c7e1b6c33d86e519f238d43038d0a8dcb0aac34ec24319f90aae35783cb175e33fc7228d0b0b220aac028805719f2169c1fa8e330dca1bac34e8e51175e015c67c80510d5e33f40298c1305521bd4180832e855733fc35782ab1a0f167c6834e4599fa2ebc722805700aa014c67c8c8118260aa411e4e458d5e168c155c2ab175e3944718c6af079633f45d78001010a04040168e311a02101472283f485571abc1e58cfd175e190415586ab00a2015c02a80530dd233e46408c130b4e0aa41fa823d1cb90aae35783cb19fa190431f86ab0db61ba433d82ab00ea39ec6858591010e38cc67c85a707e939ee2d18e771c6616546838e8b19f1397e1018232855718fc36d867b0c821aac37486af0796320435d8cf900ee169c15583f51cbb39ec68546bb8406165472f42ab8d5e168c67e80771a0e0aac37a85fb0b9a16bc68246af9a063a245d780591d1e1aec36d86e71cba2fb471886af01053a3e5d780591d09397673e8e131a1215dc68084a3008e3972744ce891a053a3668485751b9b37347094e8b855608f2729c1b51ca50c6e0818082847b01cc103831b0479391672286b69cbb0f2470985731cba3412744cbaf00b23a1e32086ab0d7a3a162c983ec8a9b1ba437c854c9d0719043298e389d0301d41fa4d7d8a4a0fd4009841b0a6635f273fc0771c9233e47258d089cfb15d47094dd998a200a46ec80849cf716447194e798b5e16f203ec5cb00f9127624e851288cb11942894e77879601d426683f49c3f017c70f45ed8d561be42f64e75835a0b9c6c34e738836144a2f0c57b092617826c3c3091b0e021a323c6fd0c8d39c633a86fd0d360cba378c67d0bc21aac3784e5980c63962737c5350a911a7e387869f06b1395e72b8dc31a0139b6183859a9cd706f401e809a9a27018c0438d130cf939a66288cff1a120bec17388aa9ccf0f241f24e6598a2398e0d58cb69cb3166c04383011cb2342a730c52b03b5397e18382329cbb11041f34e5b8792011c72d4e57894a129c72b8d00862b106c23640878406021a189c313062a09e2357c109196d165e1e1830f0b2e166c35786ba9cb711041f14e59898e065272bc57b1a1139562f985708d671aac37c44c989921aca729cc511bb306a465b40898406015c043c5991bb1000604380010111366e1e0802d07ad06d60da8d9a8be3193c33245ed8be215442f6459b8406166c1194e51835e32da689c6ab0d7a375235bc6b7196e344c7288baf19fa093c67f8e3b1a1201a467c80671902001c0098307034a392c7108c510cea06f425286fd02ce1a6c16f832c9ca3041c1fe8c1300e2340a689c0511ca22ebc03580691a25394665b8051020e304c03780711a27344c6ff8d029c9f0ec42a181f29c9b1b9c2d64e4b860e0b9c6c38e209c93001c00b85871c5b)) (q (ReplayFast.packedGroup 6 0x9246864e2d8b1638b272cc05d1b922f8272bc12901bd394e29f861a9c8701745f083fd1c8512ce36a84b29ca3011c1f04cfd880a33f2713ce271a5d38ce2ba85b5805206b437543e78b1601341f3426b8b6a09aa713cd5b186201745f08e331c4e39361fe8e499ab2115c6aa4e2780ba2f84029823f1a1a00ac7134e45805a0212719c05d17c230c40298e331c8738f46aa4e3f8756186a71ecd5b08ae356271bc513026a123a719c6371b7601745f083fd1d090c6e0138053063538c626284050df538be2518e2d809a399a260c4c10976144a714ce2b1c99389e6e480829c43100c6fb4e17833e0212707c4a50c4d37fe0258cb69bef011c1f24465805a371a230c46108c937461728dd09bb31c343094dd18afa085a6e4c10719e52a560dc8a948d73108c1f686b907a9017602e8d2e8d8f018c2ca857707f237fa35dcdd90dc5121e2438df68cef10ec6ac462d86ce0a4a02ecdc9049e350c33b805d18da092c68685951b3e15e431646779b5a30c402d805d18da35641278d430cee353c01b824b1a1a15fc17182170cda35cc35d83f919663554339859f1ab519de33b824b1a1919de02e8c6d07ee3564090824f1a8638ec6ae82e71b5a30c402d80350afa085c3368d731ba21aec0338cb280bb01746aa806b081a19dc735405d80ba19de0908d5880bb06f401e82451a2a0174735824f00ce092c6a183231966343436385790cee36ac70783f91ab2353c65b84a51aba0f84172843b042e00c45fd4e0f860e22dc0d28cf280bb104c6a78dad186201741fb86e49bb336ac10b4dd58a8207ca6e8c0410136066c71d8e6b0372374267fc30719fd36b66d68d589ba332cc6368e4b1ab937360aa83910a5a357a6e4c2451a2936b622e8d5a889b16546814447888e13f422644a189f211a2158c2b10b42369224ec4a10939369e283851108d5361e2af85bc9afb0e941dd4d7987461bfa6b3c05f0d75342e14385569a131b84683cdbb152534162a18d6e9a0715dc2d64d018a4a110a67fc577046528562ba85ac8af715ec1eb497192e226240b78a1492e305cc0b8897099fb129473345038a06152267cc38d1abd03ae32380ea997f160c37c4cb7895635d20fbc54303ed32d62a081f09903002c628c0670e0908c62ca82309827167c1fa4bed82621c1205ec0bd00452f9629b8d6e8d7b149c1c881de83b7149c0ed46538d7a194c1184baf8a661712387c541076235ba382c191032a0ea437fc5411add1bf60fd89368df7169c1fa44a98e3a12a237bc06d1c511bb602b8dd08dd70ff471746e9838e385a36fc1c71af11b762ca86e88db7015c6c346d9840e369a364c38504e50f961e483e48b2f018c2cb46c780c639b2356c2011969074e0e181d283cf07140f341ed838a07b2109c2010425085e100821683ab070c0ea41d78386075a0f7c1c503dd07ae0e281ea87df0f0c1f74231840608c2330c6ad0cc11aae36e86c88c831aac320462b8db618aa361c6ed0d8d1936376864c8d7f1bec35f46918df61a4227bc70509ed188638286208d4f1c1436146958e1e1a52352c6eb0ded190e37f8642800b1bf400245538dbe154a27bc6d909ed0d6635383588d471a8c1ac46a18d4a0d62310c6a106b1001631080048c5718ac0024afb8ace16fa57cc1c71cc115b603a856c8b37018c2cd432587960c9225fc2051c1d0f3e1e784be9527018c6ea46f5806a2f92313c3c90c4d19561d086548de70f24549467380ea19ca359c1c71acd04ee0e5813a8baf183c2eb426b841209aa30bc60d0c2d186e306861a8c3b183430e41d9838e07620edc1c703b507860e381e08453081411443e187920f821f3c3c907cd0fd61e583f485bb082c16e448f879e123a0f8c1c903e107de0e481f687c70f241f143df87920f7a03ec53f00f91a6e2d18e768ca30eac65f40e38c1a038a31fc0770de90fae1e48dac87cb10ec1f142978b260f0c72183ea8007000c14b8d0307ca018c32842978c7e131414b432d867e064a14bc297000618fc03383cb06590a5e20680028467165410186b704650a46148835f052d19d627e846c8c7f18fc3798c8119f233fc1838e210cea1bf434d8e3f065d1a7600c80d88cfb10341e584c30649127e27c84fd08d50f9600186b307c910762c18e5a87cb127c6818cff083a0fdc1fc8d011cca000c02083c919fe066c25283e507c215742c18baf0d39107620e8cff093e340c57d8e64883b127c681800319f2081c034867d07ee0fe4680824719fe3994001819b0082026c1e484a507ca0f842c1841d0d39197e32f83590dba1a9a33ec67d18a2340c2c983c315f2373234ece3d190119f667c869d093e398c67f46538d5619f22f6c09d01d5127e2f68d030ca60fe468084a50006127c6e14baf807a019c04d841d8262330401180cd0a5a10742244afb95f2000c0de85930b5a1b8437e86750d76320403381311cb12be600185730aee395a37cc41b089105ee2e784b1061e05ea2f6c5ed0de7000c359c24f19f9194e2c983c31d1a000c2c983c31c7634042bb8dcc8bdb33fc6288d03000617b41fc8d011c76342437981b9190218fc7258cf882f705ec2f786b30ca51bce6288cff0006340c1fc8d011c76342417382fb00820f241fb8af90c7e33e47258c8104a6019c04d811b17da32dc0e888731cc2076c29683e08c7f18fc00146e9810e) (q (ReplayFast.packedGroup 6 0x3a860998ad89d3f19cc22c8abf1512040c57a49b382122b6247fc81311fe02cc4d94e9d83923a6e0998aea95eb01540cf8080957711645b14317839607240cd81ad033e2bd455d8317031d38be04b8254996702dc0ea418b830e062c011435585e639720c0c53d030207ca13ac5871bfe399c06981e084e309d41aa827091df0e0c05881d48e0f14642ef86130e0e3a62099c13311de38bc5138cb30a4e23040fe8d2f10913a6624284989c5f04cc7174e978bf60eac7294e8d88ea36e272ec589045135ee2fc853b0c352be60ab8af88c030e44746407d8bf201f20c1c601030528f62938d7a936f0e941a146fd8bbe0baa099ce5d11de04cc7328e9710b20d4437e838d136e28f474c89d71b2b0e846ca4e99870a0e7412f80e70cfd28f605480b51b3228f274bc4e51cb919fe71e82a50d0e19fa74ac3a11d270d44726434387120d0c1dc4e9184be02dc1394e8f8d361bec18f418383060c82746c15503b13a2e1c18bb30bbe3a26330870d196d391e2b08e469d07097c1984e81826a39fe2e9848e9cf70c5c0398da29cef0e241dc4e638d3e19fc1374e5d9cba0e344778e6303fa39941a783b9074a216a73ac5271a5d39b61a283b89cd314fc6064e639cc63972732c34f16e5398e1c6834f07720e9446a4e5d91de37bc1648e5c9cc317ec30d4e5d9cba07f40fc87ea9cbb21e40fd87d69cb719ac3474e59871a3212477c979069e25e447783bc9c9b0e341dc48ef92f20af4164895d100239344b4898d0266253c1c28979074a0ee44c5838d11de137429080b1130e38f40a586851aca075a726c979071225e41dc83a5131939260668d989c870af41dd4e3d84be09ca65bc51d0c25110e20d84428577149c29a82ba81db108407642ed8c56154a099c2ed02662632159c0f3056504ce176813311de25e41c583a51afa0b1c1dc880103fe0d44444413385da25e4176898b02662632176ccb705da2304717c4e5144d0aee23d854884cb099415d80f30b960ebc15a40ed81da029a713c7010cc607ba704c5831ccd37261758dad8c6a1b426b8c5271abd1bb61c986ec9abb198436846ed8a4e1bb26adc351058e0ef2099c38b1afa071c33b85270266357a176c2ed09ca29241d28d9c9ab30d441dc46fd8dfa21626aac15505f130c610c82f685730e2c15c8c309a9f0d441de4d2f88f6365a68ac35119e70b0c1de4693827a0bea189c5590d250bb61c58cb71bde0b1c3eb81fb10f2234c0e386770a4e357c46a8133871618341d2853504f2186c1dc85d502660bb418982dc996f066c0fc8cb71a2a34bc6794d43868a0ef2679ccb319e6149c5134d2f858e34bc6be8a489a5f0b1c6be8939019619da68ac19b196e07f442c88490a66216c1d2861b1a1b181c1dc4cf3996e32cc37688c112f207f44244cb787160e4c659c925118207e44bc46a18a6e05fa150c6a10d1a0a82642c39f06760ee2279c14303a510ae279842a98db057c6af4c3187420eea5fdc52719f12f860b9831097670df428b80b7171f052c0eb4b7385920ef2417c6c30cb91bb606581de8d27159c2de46778a4e1a4a31ec52703bd15ee1cf833907710186326866880bf15ec02f806300c22e3a02fc57b1766017c5cb457b80aa015c02c8c848a9f06cc70442b180da35c203dc06f056101766d6805c8003021403d80008a970e64255c2a50d1a1a821f3c4930af50a7601686ea8463162c2078df6840738ac37380b98b2a16b202ec20300ba2f8461880530172353c0168e5d010638ac3738d031c4e165468a421380ea13140ca42039ab601745f080b91a9e0fec72440b98172389c68a805d17c230c40298b7304062fec25282131a1a00ac1188e5901060fdc33b8626846315e4015859500a618e431b8dab1ae61ab410b82311cbe0b3c1be829b053a0cc634f867f04e5084e05c84a504062fec33b83e6840702e40258203196e35742ba805d17c230c4081809d004e014c6ad84a51cce0f842c584231a1a084c31c8e4d0105084e02e8be1004e190c6d580bb1ba2085c0e78d4305be06fc0b242039c4e345402e8be10b2a30c41fb831b0c6e35cc0298e5f1c561b9c10982031a85084e7138d150b2a02e40258307196616b409885730af215d46868d5d05e612ac11483e71ad205a2101ce271a2a01745f08c310b2a0c6c72d8d2e8173389c68a85951c86350c02e8be11862014c6368029035a080c08080811a5e18e46d58d9f1a1a0cc46a78d5900ba2f840148053035a0404040863d19d218e4321811f19e62fec0e8809d017209b410943319c86350c02e8be118da00a46188053035a080c08080811c561b9c2a5420380ba2f846188dc918da080c02e8be11c86350c0d68e271a2a00a46188053010218f47158ce90dce0cc468682131a9e16542a5c3ff1a05084e0268213097d0cc631e8ce900ba2f840d682e30661084e16f83308407080c1618d2e840735542a7854b18da01745f08e431a8606b47138d150052080c61880531a5e38bc04286ed0c720a643218dab059609b41098d0d04fe08645fd809d020602e4312813f105d084e17182129c5f35541fb85730aee15e42ba8d4f1a1a38bc6ae4d5598da01745f08e431a8606b40148e3d0dd63552721ce4318d9397672c8c309c8701745f08c311b9234bc7138d150b2a01745f080291862014c72180831cb738ac37385ad0af2) (ReplayFast.packedGroup 6 0x17821f2c1cd03920aa407f4141838e07243af81fb0e81045621e8de08213044c08a803281d7378c3ea40bb82c60bf2040c0651b4d01c628885070fa600ca018c55f0b7d00be0178b6101d602ec5ac805900622d2c0388afd007200bc1fb81c7039202040428083021237a4575410989c600ba040c0bb16b2164c02c803101022d2a05dc02f08122d82038c02f16c202ec038803f14de00c45a580590b260424040c0810c6d0426017810900e200fc5378059004a0fdc041410980e200fc5378007008a2c9453f8031169604040818109151d01c60178b6100e203ae20a8a6e80e300bc5b08071017710245ac40718b2601c42c9805900622d2c016802f07ee02ec31b8dcb010502ee02c8031169602066dd8dd080e329fc0188b4b005e0fdc0e381cd08ca040406c827f164900c6017840f16c100be0188e9d005e2a3c0388065028100be74e8031005e2b2c0338075028100be05d8b4b0062001c5b08081005e29bc015802715fa29fc2c583e4805f00c40458031010202ec5a5800716c2387453f808f005e1912040c0bb16962d8431d80bb169600c40288b610bda387453f809d15d60794311808f14de020407586368c472d8405d8b4b1c3a29fc0e381c90fc607445578031000e2afa040c0bb169600c40288007010117b631180bb169600c40038b610116190c2f6408181022bd40cd8645957e2aba321c3e5023e162c12a45ed806201440458a6f15d6068c04086370c8e07942f68a7e8c77040470e8a7f020a2baa311ce9d006201dc034814196b20ff4537410996c207340e4845901fe2d64154859307f22c2c0318622806300c45a580bb96c23a741fc8b6a806302ec5378b250c8600c41278b3b0136066c0e681cb0792008c1038b0b1c7639ac54a8b6f155e392c56540bb839a072c1e480310046081c58585950c862c945b0805701762a3c22c8b5907fa188a05dc1cd039600c43218b3114fe2d84081871b07fa2daa018cb3114fe07340e58db115fa00c45b08041009629bc557810908460f6c0a08b5908b22a3c04e810300a62bac0d481d1010202ec322863a8ca719bc6cf4141966229fc01882010c862c940e383c30b260ff402c8623151e0274081831b0fd6215c31c81410c49188e0e681c90c4504260e681cb1b620104537837316620d8414a8643164a29fc0e381c902122d642c983fd00b2204c0818a8f0c4703fc14c82a907da194c585410980962abc0208a6f06e62cc41b081cd039636c414a8afd0c8629fc5b081c706de116454781030212161c5b782fd05d21f9c40780b7106504260e681cb1b622bf40208a6f00962abc5988a7f0c862d841b081c706de188c5b782fd05d22bac08481d10fcd190e5988b2514fe2d840e581cd03920404090811914de2bac54786b50266027402983fd07fe2d645a58db115fa15e473d804b155e06a40e880810c72190c6d580bb042e108c1748b6f1d37161c3114e7b8796072c0e680230aba11d41f14b3196c20dcc0e58361038e07340e48e7b023a047c5378aeb02660ffc5a58db1008e10ec5984e7b96c239ec5b5cb5908ae2daa73dc1c91cf63a6a70ec0471c3939ee5b083fd07f229bc5a5803b1c3b10ec6f04dd187f60fb26e5c10915d536860e581cd040e01dc0114b31851e0382596c57f00722c566e5821495c3168c1fa4abf8396071c70e4a8595b200cc53d8109020a298c0328a888823160c02084111d5129f61e5846894f3051c38349b3828a2a6242ac1cb039a0f240208022902721543f580b710251ad60e581cd0d6a36c44d94623881e188a4d9c027005a29f248ccae107f62b9235ac02b004e29e21aac04906a919ce05b880c8c8318e4040405580a601543398a848c47128c1ef414f840a081c129404f8b063aa2019c0330c5e013c0128a7b164a0dcc1b0814f07ee188c53183ff07fa2c645908b1d009a012c21c828d15e62a841ef8ea7042e19c47158ea51d3d188e020803d16322a841fc8b1d15b207446d08a890126071c0e481bf157e06740f2886c837f072c0e484c50321053e0a78ead1641053e019862f004a29ec531814f0c8206fc3118b148c8326cc041462f8aee15e458c804d15e5188e31186071661188e71586e7095b16442d641bf9c561b9c31c8dab037e2c642bb8b210b5a164c75941bf809a012c5798d9f1541053e02c805700aa2c7457f8abf0b4e19cc590404f80660094006800f14f62c941b98361039a07242b985830b0a160458c828d15e62cb42568a63009e0ffc0df8491029e0f5c35a86410c5e374458a89b30106015c02a8ea2837f298c1ff8a6315e6071c0e4825b04aa06fc73d8165157e0b7c10b86711c5600040d18ad8895b2cb45798b1906c2071c280836f0a1a00f455084ad05fa124c1748919134a02440588834806707340e58eb100460f2c58e8b21164a3aac58c83f91d5a298c02c85930aee29ec0198eaf0922188c1eb4eaf96422c947558b19039a072c758802314f63abc59683cb163a0fe47568a6300b2164c0198ad90212020c71586e714293ac65928b211d562c6475883f91d672c74594c45716513ac610282071d5a0952757ceab163215dc53d80330396071c1e58b1d07f2182458a8ead14c61bac0cd81ad02c62a82756c1c9082a3a82755c583081e3aa621c83e29d4f12942518aa105d22cb2752c55f0b853a8e55f8e7b15fd)))) (q (q (ReplayFast.packedGroup 6 0x36f629686f881f7150c1d8864703e635bc2fc80fb05a60652594c54307622ca2169c2d302620bd2682c2d305ed33be68280e5054914e629c86fa886b33bc21a82fa9b6305f407b4daf8bca088417d48e1938214bc4704add95ba18826d0c2630549364e073830c9b030f4c2144d5586ca0bd2134c61104d20de2343c38f044e179417b430d838a198c343830d0d3d09be12f826e9663035c5984cfd91ee039c4874cef844e179417d4633821a18cc3424cbf933a23bc4874b6b96d626aa07bc0fb01ed32ce0b5840889e313ac29081ed11ed060e1ce81ec82b70b440c18a370a5e0eac4e980e7073a07b4334868d0bf60c7c11582a681f305540ad892d146614841c381d30cae196c33186cf03da13c424c40f581f203d2636c21904ad30c6129806904b52bd6073839d15e92dbe341865c96d723bc4914b638a8605fa594c6d900de3412470c9ab13822ca44ab489191c205dc4484b6186da0d7c17b40f581ea008a5acc1f31b02065250ec8bd143a05c44ba4b558a32184a232c465006d2d2e3b687710ae12d1e169802296771794305430d853e0c340f34b318a5a0782594c17703d52c966af81df00860372590ccef1bf2360a58ec09f1b052c661bc865904d215c253ec3cd14f92c2e00c819495ff14fc30b41f780ca07da57ec52d03be10f46644af782da0c4230fc5430762187a57ac52f03d92bce073816f03cd2a461c88a9095d705dc29781ea91df1484477423b8ae217d411d831e8beb17d42fe857095b302d41394acb8722357a372c21904b51ae61fc86e484eb161c13a4445883611122bec3a30d7112b62ba84ac822b15f408a4abf80b237420c1c3ab030529e61c08a78957700a457a44f387223552013c37f09e500060138000955f0e3c6184aa78342392a537c383150918ee2998a6e8c730e1c31d46238a7e18e21f3c5250c4506fe03a81be806f00dc1f3454f80ce153a550c385196d2a462958c6c951f012c67e4a8d80ea38c2544c3a317c907761c681dc808b161402246fb80ee1bea25fc04d097d06061d18180950b147c659441d87d610741464a7f8a3205141c381d294f714d471f4a6f883611cc236427587be14b413a4a638a3623ba21fc51f087d111665f84448b6f16dc0f547eb86ce0d6c162828e8c8b04cc1d886448fa707b4087c061021d1c6e297817103d51ae616383ba8d6b1504337c0f11add191e2a183b10c3519166b781328c7714840ea46398b9217dc30b4623883611cc22445ed89aa289a28ac3a5144e0ebc4e783b112f2212407383ab140a04cc1cb85ed1442188c28a8527124a02cc1c381d50cae198c0f681e70a5e05bc51284d7118118de2fc86168c5f01bc2d24623874a17b45108a27075e273c1d889791092039c099839706b61354512852f03da19a4326810d015202cc0ef89248bdb0e9451385350a4a14a623985488a23012c1558e088a1b14b40ef44418b8e15c221fc0b303a910d62f18570881317dc72a41f7876207da1f6c303053d0116022828b04510dce20d8513086e11b219ec435087e144a18bc02b0af21baa15ac5290836121a0a0c067026206cc0ca411585d2085a084c3070465041e21c85bc810301b40cc407180ca0422029c1410e3100ce18b805300d60234019802f022a2c82029c05314c601c401781c9020e0204019841d1d422d541fc8b4681030204083c02f08222c7458c83f91d5901c618b8413082a01c4046c007007600ca038c10700e2023415a803280e300bc0e381cd00e20a2c06c410780e20fdc15a8af3163200e408342b58a22141c15a431780a6298a15ac11308d5045608e8114842b00e42bf82148377005c6eb4107805e071c0e680db01b2108c136828b15e615fc1ea8d930429015602a87d1028a1f9a02ac14b028e1f22029c02f0bda014c1fb841d0c45014e2f68079005e071c0e683ed0796014c012802d005600a46d0863b0c5e038402a828b0375014e1f682b50bda0fb4029802f16322d8c02ac5831c41014e2f6802f038e0734029800700a22c8421e811501c20404136828b00a9014e02983ed079617b403c8aff1642015c083804504a9041e017843d0396071c0e6811500460384080820504da01565968af280a70fb40298b2108b22a240838ad880a717b41f683cb1b42010c55083ed079636842f680450aee01e401781c700a618e43588dab08820f5c02a846708ae000c356826d1cad0ad622b8b2080ab01dc1e58da1008a15dc18b807906e6071c1b48abb056a18fc12d833d15e62c8410b8409029621e2029c5a70106014c02a84670a19015602980551519143628885070a02143455d8a90862f0c5c0a382168c5f2bdc5538585051608a4177825887db0fb42f644418846100c31d43ed805e071c0e68b1d00b20fb422080830c7238ac6d586e70c6e1914070862f1c25191621e8b208c6f00bc136828b0d5a2bca220c1c7039a18da1f6c059005e071c0e6810107da009401680db08822c621f6c101005e0fb408a8b2087db04042c981c7008a2bcc1f68047163218bc2c986b887db037c13686ad1b7a0fb2321cdaf0d5918ee21e8441168d18de012802d00562c645798441051603822f6c5ed163a18dc0138a7a8c6f164c1fe8a851b8d100e2bb83d4809f100c027462387fe2c622f6cb291641178619a834b03250f9603783e48993012c55f44658992) (ReplayFast.packedGroup 6 0x70405680ab032e252a055c905007624741c088f7038a1d4c3a8890f19fa097c1ce8d611d2e248c1678d9306b2188473183310e0219ac3448211041e02ac27881e71b420a7c309817505d902b613889b1137e070413882a7133a270c4d883a512ae039c01d89a713560b3c1cd876f0ed60e1c29081c31af6238433286690c9e1c0c310868d0c7235fc1308263054602b409f822f045a18ac30985dd0bb6154a153c2711d2e270a138c1c1054e2b7401d89cd13e2065c13849cd832e0e9447786570cc635ec4e68cbf13be2bac4b14add9ac228ec4f189bf857a37ba153ce971ac2278c51d8337054d1c26384865a8d2b177c4e045a986562832138ca0d1b2a274a0e0c271125a070401d89f083831a544df8add136216a40e08bf095bb28344d882cf070e23bc32d86910dfa27062708a32937f00ec1ca8a3b055f072430683b10a861c3c0718d7b03e608e40ca813706f2028e15780a28d2b372c51d4357866e0ef2138c2711b960d3c153894b04e20d5c477865d0d0602c46e589e304be1b221abcdcb138509c607e8271135626741cc803b134e24141bf852107460d5c4df803b134e198438686130bbe1a524dfc1d30d2b13844df43578076269c1678905113a371c19586570d2a270c3238d7b0bd62f844e0427181fa00ec13889c5197e2472138c38501fa0d3c1d189cd059e09c4487894b04be0e6438780e5054a1a2434087030c422b7413784ef05ca184a138c2cf016223bc13886570cba302c4f186950d06150c32386c9038207cc2f5835715ed27364e6892318622daa176c5db05d90a9e15e83bc83830b940e042a3854e0d5c15146fd82961bf26e3c5211b8d074e1bf851b0296074a6e3c02711de2272575c39b15d5070605881c111dd3656167827184be0e1413888ee97e314841c38bf10c7116a64d880b112590fc61f885a895fb2604464816f14192bce0a28b808b631a4c6e880dc88e316c42384aa1800e058a4cac2f900920bda349c011000e037201dc3490d26065c01d4693947600ec1c48d9488971764349441982e605bc4ca426b8832112a0c4c5850b7d06160c48185004500ee1a4803a8147028c13541f783ee026a50fc6670e1318a40d841998756398201dc199007604041658dc70722332c57e855684e70e1413987090c250fb65508a4c8333371c1c88dd71b8e0e447028999033200ec6e383911386278c1dc8e0517620e7c57980e704be07140cd8101070a287c0b783ed181231d40368df91b4607620ccc3bd11ca040401d8dc7072238140aa857b1b9a18041a1836505ea087c12580dd002200640cc4d9981523662725c4f306ca0d0a275c4eb0c2538fe129825b00d23692579caf3143d042e12f8aa080c301840854e3181be2fa26eccb6f04e5371e6e38dd912593886115831e9c3b16146c64dc7807637646e342ed845e08b41764e0d80da063a6ecc03b1bb20e246eb8d609bd3011c7064dd98712375c4f14b4b8a7e18742e385c91695371e4e98cbf136130c612f80b118612a861c28aa10e122b626d8c0e50dfd0c0e181869e9ac3270c4a58cbf84be02c44778c318cba1a0c36443ed8cca19a4310868d07d9302e4878cbf0a420e1c5f8c6611bb12ec61ce89988cbf252c05889c284e30e640e1865e8383197434182708333070426d81988187030c1438c31004516de242852f0b6d2c866b08110963b146c0a281d2955f051474c40f9801e00840b1403b807603e41d083af147519561c3843e81f30d2401d8655074a274c1d88981075628343d587af072e0d941c78219155e0bd42ec813d01f2232457986650d5e1a1c31185e30bce14fc2b88a330b8e146474c86170bf228da07cc13d007619541d289d307622604073839701f1195632a8a3a950f0e1c6bf4655868a33ca220c309197500ee01d8197088228ea29ec3f917a111061a2865500750b4e168831c80770d2401d41f780ce07da134c14502e62dfa11cc1f300da35ba11bc067031d062e18b831082072ec460a810317e103ee1b6828c807703ec1c7803b181608dc1da89d30f561ebc080818b13022c840738a870471062e1c783b50f561ebc0e482388077086412d838f076a283410c8c0b13a61eac3d7810100d209a4464803b13022c84073816f17fa0b4c0c7403b9baa00ec10c838f05a6378429e818b1add00ee10c838f007a00ec6e3418b8316377458e4269981601a4134838f076a28344e98101012611044c08b2101ce3044604830b03722ff2605c21904a51b6601d809a88831eac3d7815a81f70d2407d4435801203fa1f2c53f0c46110430e43178d2a195a0adc54103e636c46b740fb858608644e980fb048a10d44c080e714760f940cd815b0c7e14fc36c806f1816300c18b8b7a87cb0b0c4e98435130203ec51d80e70f561ebc08088c91bd208e41f28a869bd3274c0738a0d02de14fc36c806f00e62ff221ac0fb058628ec32385fb165103ee16189d30f561ebc10c8a3b01f637a4506853f0c4618742e3843504ae01e40de88c91302043e073839d021e2bca07dc2c314761eac3d78219071e150c07d8257012607cc6b782d301ed03ee6e58219071e03ea6f4c2d10bf60c7a6f0c0670329375e1d283b89ba3002c0ca45a587ee16b211cc2d1155e0e3c34385e3047109a603485a4847309a42b885f504720c7a6e5c5fb0c8d371e6c1836d05e9)) (q (ReplayFast.packedGroup 6 0xec42a180ab0c1a05fc11c81f304f20c661d88dcb1af6065213cc393038e04dc098827903b1086e32185ac82ff03d40ee810103d905f62d489f081eb0774055838d1c0a0d14051c647071a38141d8854303e60c6411c870f01c6071c306817d06f2028c13c81d91af606d2055c0ab069a1eac3d788a3077e077407a83b102b6086c049c3530a8605fc071870f00f60ec40ad809304ad0d3607a875103b9006600c801301fd06ee0dd801d01fd0d1e50681931192106463a421f86a609642738093152907b611682ca82fb04dc16e41059d2e077207ac10503da077430680ab1146072432380e30a860ec4387817f03e605f4051834d01ea0e544d840f58156228c1d8854303e605f40bf80e30e1e01ec116821f0f5e1eac07a421f868e087c0498250872b0e140ee88a30e1e039449680b1141a14ac4e9434d872a37d216ec5d505b904160f681dd074a02ac1a18105134e1d4c48e83850a861c3c058817f01ca0d344f583bd057a2714295c25f073219fa275c22d1a9d0a96167837f0386097612f854a820b07740558105117a191c0f6834d077a0af42a1817f0e1e18bc1d286470be61db43b884eb1695041605581ed020a0d341de82bd0d1e097c4a181dd074a0ee41ae83811af60a9467e894711ee14bc1ce825d113a0b3c0bb829b0cca07ba12ec39d0bf60974190816d03dd0a961a683bd057a1a3c12f81fb0a4202c413985df09c22642082c1ed01560d341de82bd03ba0e9432380e30a861c3c2f5817f03e603940b681050e1e18bc2ce85f30a5504161c0890f1246097c1cc82cf020a0a9427786890d161a04381869904de184c17283108a57070c2e38553020a1de43bb852a820b0e6408245538f261e44295c57109d7056c1f6c0930446095a0f6c1ed077e02aa0f6c1ed1bd602aa0f6c0ab0aa607741d2854303e605b438780e50cd618840f6852b045a37ba0f6c3850c8e17ac12f8dcb09d60b3c1cc84ab054a070c34588810d321daa0eeca3b03ba34540f641dd8cbe270c0f681dd149e14644a583ed04be3a544f1494b86a2252a1f6c3ed1b3209ca4a5c1dd149e17642ef8e4b140507b60f688e503fa26640c5865f83da252c0fd81ff133223941d18d9d03da252c0ff88e503f626641d183431406197c07e89c30a42278c12f82730bbe1384527495786fe255a4b1c0fd0595255e28d8b8e820b097c167837d0956041419849438386071447b48bd920a07ec4ab48a3925a07ec4c0489d924607ec4ba475392da07ec48e468f92c607ec487466b868239da310c8b103fe24722a9c89d03fe2412295c90f03fe228a275c92303fe22f2243c3931661111e0598b21087d0f761d18dd486b3050c1ac42ed8a56121a170c6930db10a9e2d18dbe853f051c74c429b84be0df43104289871a37ca142c4151cd50a0e1c0861284fb15542c28e3e84230cac1754009801200640b341ed815608440f68a3a841f36342d782ac83db0d3c67980ab071a083c4e189990076278c5018bb101ce097c1c281c509560a94344868f0d021c0c335826f03da0b84275425d8cca19a4310868d059a388414f42119476062e1c683a302eb0d3c1dc40ab8156065c15340ab8ea624b43a9803b015627c2081c45d0c3902ae3a980ab04ba0d6c15385531302274c29f81750c3502ae3a9803b13e2062c12e82a701561d4c2a1835b0c3607cc11e870f01ca372c10881c306f6274c1418a0d145a0b3c1cc84ab06f610fc32e864d0166274c086811101ca0a6c03c827d02050a0e594835b0a86186c3d587af06b617cc13e82830b760f92141c5f30f561ebc148821d07c909f61a9828904a5062e3a9803b13e20974055828504fa0a0c1ad8753054e274c1ee82ed0a422674506839903150f7612e80ab050a0a0c1ad82a70ea6274c4a18521141a0e641ee818b8a86186c2f5818a87bb1eac3d785430c3617cc387861d08ba0f940ad83dd088d267651680b317e22fbc1a982e517e908462a183b1047207cc6bd81950262084446444f18036005407f425d8ea624b43a9803b13e2154c3a9825d13a62604073852109e22674332864f03a627024cecaf50c57136c51b44f1930228341cd8afd1192079c2f8802682eb28341cd8521070e17ac2fc8a3715ea05dc33286670c9e1c0c34c8d7f09e205d22a9ce97054d09763a9892d0ea600ec4f882a70ea6250c1bf81c3076200ec4e98a0d07320b3c2a9825d0c421a2467745538c8e17cc1d8860d0392150c1bc855305b9062e167862b119207cc013816d0315250e6e582a691c30e2c6be476f871637b23b5c32b06211d4e15380ab0ea30e2c1618d7c854f0a9c51d467586fe074c6c886fc8c5716a446442d985b20c7a27cc4f90ce9177626c81928817102c04d448d891a175a06dc01901b5154e09b81f2854f0a9c15c80aa854f0a9c0558a3b1296278c4cc834f0586154c01d8a0303a6293c290802709c223922a9c03b1406039c32b865d0cc2198c326870d15ea29442a98a4d016604322a9c38b0a420dfc1db836906d60ad452785df0c2513c6173861286b3051c4a142ed875200ec49689f1145a0dfc059843f0cba19346d8810c854f0a9c51d42ad8aaa1732153c263015509c61d18d8484c70b0c1d1838b1bc908be1a98cc4845b038c156870e8423050c620420f8742390a0e0ca9f0c4105d66bb8a0c815b38f45b78a848157) (q (ReplayFast.packedGroup 6 0x2a4c58f4643849609043708b010b2a285459785ad0aee38ec58d4621835622d230ac6110c1e08141e4858b0ae117562c98595160d16a659e84111671169e2bb857516a113062a384c082d3058c1a181688b4315dc1fc8e128b33168412a446585ce11922bec1450e122c722a9c3a50c35153629b83a303e5152e20d86ee8a570dbc1b4831c8a1b019404d40838056020a157c389055e0eda277c013154112ae29381e0891b2a1c2f881ea88df009c2f8871a82af0ffc1fe8d1a822b0e6c0ab4035806a0452220c38b0af90b6e16d848c82f7018c0bd443580ea3a3a20cc4c5069907561c181d4872b128c17c418381ce060a1bdc5050a1e11b21a6c07507e90d1e008800701b10c462d3857085cb38b412b42278bca089c2c642dd976a0fe45db42b38aaa0fd2157c36506b60bda144c13502c509ee1f583df0c4e161c17d427584ea0f8213cc92f145e02cc42942758722057402381d884df08142a642358166239a064c0c9004508be2aa8ea4845714fc30f83b10d3607ca111c38f1631087e2c183de83df0d941ad82fc83db02d405888f083cb0fd42b0848e83bb0e440e38659168e0de20dec0cd0a1906ee1fa846882ff004458541598be22baa0abc52f02ee07ba0aac3a90d69053e078870e81eb0d6c30d40ad816e02b2049ce650125028e0b88a1f0e35024e07a853f074a065c00c88391052066442282cf0732024c40481c501460cac3ef8e930fe61dbc40d825f020b0dfc290869f1cc61c041728282814706644228839074a186c0e088090bd61fcc3b7881b04be0dfc0e28399059e148434f86a30956398c32b87010d320a0c18882e903ca35fa049c53f0332211441c8093020a028c14440938e421c7c29f8c0d0b8e0e9430d832b0fbe024c204410590721fcc29f8199108a0d3c0cb88290e421c7c29f83a50c3617ac60685c71af6102443381050fbe024e049822302b504160e18399059e05cc188869705361b5c40d40f5869e03d207fc541074619ba07ac0f5077903de11a82b281eb0b2400c886a8157160430540a582fe287204cc3a50cd5023e27881bb0ae102060328435013500660ee819703ba006429f861b06b6185c0cc862301ea02ac07b8155020a379c1a9827b141a020460d8c2306120c2c60a815717fd0206080807b06a609640de808f1bf2076200cc0f503ba02ac07b81050bf217ec0aa8de706a61ebc4e9827b141a28dc1cc8019130205dc29781ef0cd21a340a78e11136100662fc85f30bf605546f383530c1a040431780810a7e09640808019038e023c04c8df901fe2be4052848f0a2614b42408d11191e0c1c68b415780e63692082c1dd015603dc0aa80f504f6301c0ee80f501ee02ac0aa827b02ae041450681590a7e185c03d8ccf088208ba0acc101199e301c29f82790c2e31cc03d830f1975055e07a81dd015603dc0aa827b020217ec2fc8a0d02ae0d4c6038cc50c5e020465d830718e5053e2fb85fb029e38fc10e8c21183e16bc2044157832605fc6394155871a35f207bc1dd032e04140f680f501ee09ec08082cb015628340aa80f51bce0d4c0ac8d690726182c26d84e704ea04cc2408157185e30a4612830907fe305c1228b7c82af28dc50680f5015635a46f3839303ba0404040853f0c2e186c2e3807b06ce0d1c2de898102ee32b20aac0f504f6040416580ab0f5e077407a8de702b235a427381330902055c0aa8a33145a30ac1e985af0b7a160c61441558c1a0e4c0e386150cb217cc1a982af07ca05546d741578202055c08084811859055e2fc83530c5e14fc137821f04ad03de0f680f504f603d40f6810501ee0d4c08082cb0156055c0ee853f0c2e186c50689d306ce171c6b483930c16136c27382dd0cd21a34151822b18220c24604422b845604042408081068e16f469e8309060e31fa1a3c21d0b02095c14a808f1bf10b764e98a3715ea2602157c60d0c2a006403d826f05ba0de46e7825684df081410e82811965087e0478099064a12042374081803202020abc1dd0bf204140f680f5141a28dc0ab81771301055e0f68105141a274c1cc81dd0bf228dc2f580f701ea02ac10f8157130216dc519421f815607b408082cb07262cc40ee85f901ee00ec07a89d3146e26044f88a2d15ea0e0410dc51d0cca1c0c34a861281ef07b408280f504de03dc1218249049e0404165826d119209ec303821b08ce09e457e8c6f171a31fc6388c790b2215e403f8e00843730446028c0316f61664015857900fe086a07bc0f5043e040401d80f7141a336c13d8c0900f609e465e830f18e909ee4e980e7130109e600c8e0c84df077429f861701ea07742fc82ff141a05fc63e421f81ea00ec0ee85f901ee0d1a0f6c0ab03ba07061c683a502e905fe20c8890826f0d246d740f5826e03d40ee81c10a86038c387807b076207cc080821e826f07741d88d7b0c1a02ac2a180e301ea1c3c0e0807b03e608e432381c7032a04dc098817f07260de40ec827b0c0e094a0bfc1dd0382065c05580f505120774157839101ee0dec1d8854303e635ec11c8195026205b432385eb02fe28320e0cdcb03b905fe4e98399136227c412f82cf06221a5c34087030536070413784ef05d20a0a07bc17d119103d607a81dd0762150c05581c70c1a04040bf81ed0e1e07cc1c982790cb21ebc07b815381a2054c0ec417f83ba) (ReplayFast.packedGroup 6 0x2c440bd846515390426000805f027602241ff81b70212084c58880371539084e1ff85770c1e183402b823302820c040d684cd155506de2bb83ff1b361244000805f02760224098817b00ae08cc0a08301033606bc1098ae682f704c402486110a1e0ddc28284ff040a2c1c58983cb0d360a9c273822102cd02261ff857706d60dc42f58591063e16b437186e10d6235cc0448b07162201d401b8a9d098a04c40db819482770ffc2bb802d0c22183c2c4813b0b2216b437186e10d6235cc6cd83d50112124421185e90432170c586413b8b120ffc2bb86110a1e183c1bb850509fe081409d83cb0ae20a9c2c785ad0dc61b9c3588e2b1b36042424882f30bd104ee3028b5e82132c4c55a8057035a0502031c10900c60ff402c813b02f62c442518e2d081e2c220bdc6150b1e37f450a413b80c6042430a805f02761674302817b16ea38cc558417b894a38b42078b648277042403183fd0c2a163c02f813b02f62ddc6848a1482f7128c716840f16d104ee1fe8d1280c70424097805f14c2018c251817b1c59018e0318615025e29d42ba817b1c5a12442528a5705ce04ec53b80870b9e1bc20bdc40f14d904ee2ce8a72821304bc12c802516b618542cf8b6c80bf04bc12c802516790006097860f06d618341b8831d0002299c5818ac30b2a017c5a1810902f62cd4681822902762cda114c59500ae1b843738d731b7638ac2cd83ef02e605020bdc6150b3a2cfa084c3ff07fa2cd459b85a30c29017e097800114ce2c0c02b8ac306c60dc471a867b1ae638ac370805f02120fdc1ff83fd166a2cdc1bd84bf072a38b2084c4ad16820d5455280291c2d017e120800105022cf2000c05f048204241b8836b063a0094586802500022b32012c61102f5000602b80870cf638ac0d386db05be0a7436e8085000215cc0128229050209fc540429d834e1b6c16f8057010e19ec715814107ee0ff414e830f169e38b41bd84a315622a9c5ba430f8b3e18542d3429d8bd6141428584cf168a38b424884a509460fc2084c12f14c2296c2ca810914e6167c535859709620cba0bdc2810311042671a8d730dc204bc308860f040a185453485a114d60f2c2b8858514e1017e120837106d60c74097860f0c1a017c084813b14ed0426307860d02122c4c09dc5a30275042602b81090b1e168c5698d67034e19ec6b98e2b0dc205045a985db07ee38b425284a302f505061ff8e448213015c1e586110c1e183410286150ae215cc0a0813b02122b4a0a0c60f0c1a0ffc5a9813b8986180a02fc37106d60c74097860f0c1a0c3c30a805f028204ec30185d5095e0a74183c3fd07fe2d1214ec12f065e29aa02fc05f0bde0a745308cff14d10a762f78307053917be307860d15a62b1c56285d50c0612bc1f78e410b410c1e18381a71ace183c30686790cf6386c7158e39010a12bc016860316a50a7655e8b07160a069c2bb829c861f0c3c589859d161d0c3e2c7812f00be0904187859d14ee2b4c5af83fd1ace069c33d8d731c561b842edc001010a2854541802916ee09fc1aa8ab4861f04bc02f830f060e2b3a197c3f7025e296c1fc8e1f14d2295c2528e2c861f163c72f867919d204bc5678a73034e0cba120c12f04b1050653b8b5f07f62d4a09dca61160e0fec582412f8496190c097867d027618542ce8b2a82772c7c1fc8b1a825f050432183f7049a092c120813b025e2c7c1fc85fd15c504be282850b099e00fc1b183710b1638b41f18e3b0922129417c8229090e04bc5a18b1315a605ee55a8aa716ed04be1b1837105f217541b5831d07e22c0c5618b37154a2d0418784b1025e05ec4f4814312410fc62ea83f1157a2c1c54e8b11061612c417389e887e30c241f88ad1152e2b1c2ba82e70b9e1bc42cd43f19ace19e435283f109622d745538aaa87e30c2470f89e90bde176c559413b82820934120813b15d22b2458483f1167117f65628b05166a0fc66b38307034a39c21bdc58b151d04ee03581410c860fdc126824b007e14141b5813b013607cc56d836b00d60d8c1da84ff07ee39ac6af84e51146214209dc06b08ae0f2c1b8824d0282190c1fb803f06ea143c2858205012a045c08e80a7004604ec1f8837a8b532324253c98103f224b21f8c24d04821844307820507e215c42c4860a86f711ec27484a70c15050632183f7049a090401f836b06e2019c0a0869b063e06e42628a950cde304c0c985a906f5169e22b8b488283092c120824d0c860fdc01f81410bfa38b454a84c7094a169a2fec06707ee0d8c1b583710cfe06e454a84c70b520c7c1da8da30c420fe459b8b0716be2aac2fe8ae68c430d8c1b583b506e20c7c5a98b05166a2aa457185fd861218820a0c3f7007e0dac1b885fd063e05040dc8a950326169c2d4867f96ae0fe45a445a98a0a0dac08b8d6e8b4f17541fb803f06ea0d8c1b8858b1c5a0f8c71d849105f208a4067829308222da42d385a90cfe2c245568b670612173c72f82e70de117f658f83f707f217f430a8b1a8bfb17f42aa803f06ea0d8c1b881410c0a0be41148b1b164610446fb82928b4f15d42d38b6708222dc232fc13109a2059a266c5a3099a180a321c2410496093432f86428cff2c240318b568cbf35cc1b5837116022c5c6b38ac10cbe0c7c5998309010e166c02d8b1f151619be20684c503721bda32fcdbb0cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x14d42a943358a76185a0f5ca1f03d50cce27a84b485df146c0a582ee865f1b3c33342e38b92171c042414180321c7a083c2e3020d015e2bb805704060502007c09f0086003a183cd6f06b6077a11dc55f066a0b442b0855504750bc62fd8a7a85cf16bc2cf80848563149423f8548801f003c1584223801e088a0eec00f03b906160078184853b003c1f240c3801e030a0adc00f02b509a600784088477003c11d4233801e17d205cc00f1bb9021600785708047003c011402b8b2a015c2bc802b0466397c134808506561aec05c42698af238a2119c5950af21ada109c389060d078629d863683670cd46da417b918221240ff892482d301041f041078342229c4428177115d020e02b80828193026c01e81e0818f047436c40c1807a019c0d9809a817b0d6c6af4089889214446dc405386da0d7c17a4037801e0304064402d801e031c05e4021804231d45cf819f1885008652c8b83033a2e4a00ec00b1c45003e00782e6802f1b3c362400f89ca0b9c0108169001e014c00b85470a8a1c7404483cb04260f24271802d0f71005e007802102d2005c397871903fa1d7a00bc00f063200840b480530a6e09a438e400f8042005c007801d0c1a13fc28284e3013600dc3dc401d803a0f2c299832f00421c742a481c70426137401b84e304661edc0bd89b30e61022600e808906d21872010c2e704d2008429b81c905e1008626e84d502d2008400b81910e5e1e9c3d0875f02e2041c119829d07aa1d02083c1690e5e0ccc26a87a70ebe05c40108017032213741fb85690ab6003c1e485270dda1b7c06681070b86328a199c2e702d2138c3cc432f8a8e37c218cc4ff0a0a15220b4c16905cd0b1e2588cc684e30e2c161827085270ccc6da428187062c7213fc2bd07ad084e00b800f082a026a0b4c01d07960f34109816884d300741e683cb0427151c25041698042005c27284d5042615140b481c90a9a1c740ca8363190905a6109854509ca138c13f84d502d200742168021002e06443dc803704d21c7452a873684d30f2c1e4802c806f0f2c1e48037065e1c72109c01d042505a60b482338042003c27284dd02c505a6697838d1abe071c00e83cb002e0f24109853308e611dc38e82931cd600b2083c2330f3103e668e83f91a4500761bb801d020e03e41738281058d03e607c837707de0b9a083c3770762150c010801703e60c64173401d85ce0e5407f8269020e0ddc1d280f90ad2156c010800f079200740b485bf1a5e14942a380e117f231a46a583ef03a21d243a683d309c604ca1cac0f9072a0dda1f7c5690ab616fc306853507de151c67643ef8ad2156c2df83f0872b15a42ad85bf0c1a0b9c29a83ef072a0fc6017871c872b151c1ca43ef8042005c2a6831989ca0c62134c4dd05cd041e083837681f30ddc07c810785020b9a07cc2e701f20ddc23d810704d20b1c1628cc8858f139414e4269858e238207cc37705ce1d443a0853f0042005c00787190332139427184dd09aa1e2c0ca872f01f2026c3cc87a10f4e01fc13443778ac615a42e683ef07960f34173853308d603cc00b800f09ca138c04d83770f710fbe22d83ef05ce11dc239854707960f2414983f10e3a00b400b800f09ca026a1f8c5690ab616f4017432f87960f2419743ef88f60b9a056c38301590f5e1c683b487ab051461943bf82de039c5fe43b7874a3a4a1cac53f0796005c1e6801d1b8a11a21bbc3c906ee0fe41bdc3fd17910dde1e583c902763512197c91914b90c461d88d7a861f198c57543079aaa0eda178c71d06d61ad2177c1d31aba1262173c0190e4239943d742dd8592350a156c2d106660e7c18e429d853a1d7a153c3a31cd90a7639781f90e810a4e2b4855b0b7a00bc04487b88503071c293808884ff005c00782419cca026a119c79b07a61e82118c53f0aa508a621e828701b9084e2998a7c836f14cc289417b838e138c3a2413b87fe14f2097c2c504320a42083c3cb079a150408341098cb61b3c24b410781e211aa044c60d0a6a1c72043c05900562c52031c15705b9017e2d782ad0b7901363708dbb0b262afa014c059005206b4042403795ce297c1fd8ae2805b0c1c53583f914d100961df8850800300b40128001047e2c7a016c205000200b42c2823f164d00b6308860f07960c42012c12f004a000411f8a64804b000411f80250b16184459381071645009602c86b9000208fc58d400180020924580812f000209245328001049200b41ff834916362c8c25f804d06ea0d8c012402d8002092402f859500ae2c6c016857700c62cbc2d685770dc61b9c3588e2b1b3600dc0a084911546066c02482ef02ce04c456081a315b5018e2bb860f05e216242f4849107ae363c05c405f8002092430a805f0b3e2caa02fc05f163e39f4597858b0c1e0bc4366405f8c2a015c3708dbb1656167c7428b1e804b08c475582928003017c000812f00c600945308a690d8e29ac043805b14a6119c5394087825e1b1c53585950c1e183404486e11ae6021c72f8a7706021332044c12f0d8e29ac03a85770b2a13140448a770dba0fdc6098a728113169434d402580c604bc12c808900b21ae4012408980c604bc12c8089004b00945a64089825e09642bb83ff01121ac437180b9004a2c32044c00100be04ec04483ff0aee366c24881091c561b9c2d680b90aa2) (ReplayFast.packedGroup 6 0x8ac13786f708ba0a9c3c1816507c2050c23b4335871a13743e1836d074a343218dc5450a4e33e40e3860d085a114424e43178a4e365a181c1f90e350b9e28b8427002f005c24b42e387820f14059851f084d08ee1e383c3047508ae387846704550a763138e510955082610484b284d30f841ef8007056509061e083c7078a145c2128017092908fe29383930d66003c6af423b84121b5425a41098a420f041e381ff028a042453f42338a6e149c2a4422d8da61b2a10fc52f038a0f1c1e283e50daa0f1c1e181710969082e0138317082908261e283c709ed058e2398bae81b7010c06d8162828314dc0a081f2840f10e410f4205816a097c31983be83bb36dc0ee41798a6611cc0bc41dd8c3e0cd40c941b98372077443c814b119d07760a18147126506e648a88ab028a27d201bc5af08e100360068036801f0034007418f801a0b9a0c2c00d05c50586006823a82b700341e4402d801a00b20a0c00d0309030e006829c81770034061408f801a056a042c00d04d1013e0068232809b003442a4035801a0212011c023001b00d40068207040a10f412940359bde003600682c90f621eac73a80ba803f11d40668dbc8037181417b4015879e144a006c04f009a00d40068209002a006c3d881410c1a09041c783cd032e02ec51e81dd1c16007a027c04d006a0034104801500360b2c027808f0f6218341d781dd02c1023e00c803480b301fc5d3404f809a0b2c01a855d0ad616fc22d875b045a1ec2026c04d071209040a0404d806a15ac2b2855d0ade082c1028019009e0ee41cb839f074a0e8c1d087950eca1dec04781c501ce090417b85d90bce1f0428c82c30ad6157410385bf0ee60e1412f8613184e30641818700806b00d438a83b30099013e1a28240806b00d438a404d8ad6157416185bf005e063c3914035806a0e241dc83a50e4500d6120871e805300a4671803519e20fe4027403599e200a4671803517560164026804e80b300a467185771c26013e21b8cea806b333c18d80351972092c6674035809e1b8c01a404f8052338c01c86b11b56100c356842304da155c02e403580521134671402b83720f2a014c4ad0052012c2528e0900b900a60158ceb00b2013c63f823f006a336c6678c4f005233dc2da8aa706362eaa014c059005633ac01a8cdb189e38ec2518bab1c5a0ff40148653197101660158ceb006a336c62783f708262eac02c84cc809f013c11fc5790aea32e42618cf6809f00d466d8c4f005633ac66785b517560104027402b806a336c6678c4f080a00ac65c823f1c5a330c2518cf7154e31fc20c859f19e900ae202803519b6333c627802b1756010471d8cf7009e31fc553831b848a330a027ca95024233c2015c03519b6013c66184f50055013e01a8cdb189e367c3388e2b080a2bbc5788a8d0a721bec63f84bb157612fc0808cf108ae113c2608373090100d666784e7189e13c465c850b0a1e2eac027804717d6182467b80350cda19c4715831b19e2304468384a0809f13c465c850b009e33dc2c384a31cce12b62078cf0809f313c01a866d19e2013c256450f849e333a285cccf09ea093c5d544f587fa33ac21b8cf0809f013c02e44f18492333a273c2431985133674380288987128c71644bf88b233c2256cd0719d5128622c8cea886f115c67a43e387c6399c21b842f0936144a153c00b000e065205dc0bb04810a4e1c482a681ef0e9c07b4105873e0a4a068c1c30209030e06880c287e708e45ac42bf82fe16c207bc2bf01ed0f6e1c386fc877f0e1456c4275952209d201bc475056a369c0e681cb07e600dc01183db18690de61d28d7a831f0824105860d074a0de200fc7150e561dd400a801f07560f343c4818f09e20efc3ad443d8f560d2412040f589360f3a05dc53509ca10f407a80ba887b003400f820509ca13740b182fa817710f4006801f0416081426e860901750bf617e860905e90bee303860505f50bbe24282ee893303c438243cd83920f32232c6070c8d0f3630683b10cb109be29283cc848300342728465002a138c120826e88d306ac5bf426f88ca0d3c137446588ca1df426e84d50f3a29e43d1418d86c6357a0b0c10102c214cc29384d5038e1394006801f0ade13742a481670dbe123c6af836307260284289416189ca05840c6872b03fe1cf20c6c4dd08ca1e74250818c82c304042728de3003e139400681610aca157400a856f09ba135427185e908ca0fd404d8e670f3a128424c8c4d0bbe1e02232c4e50e55116e3b48101001a006c39e80d908d202c45f4418d8922066c3be873d08ca146c2ef865b0d9e3a643d1818d0f12116c1678674831b081c10583a9031a17fc19344a1828a051c39c44998932051c250807f07fa311c0d78c55069e1c52250cb8707f22e1224cc7110e7201fc0ff8af288ef2e2463183fb18b911a639e81fb0e29119639e81d30f39116e3be832b0e5510f6006801f0416081417b82f50bce058a18ec35b06391056167876a881302d4059890687e301b403a849e87df0fbc5cc8c99035a30ea1f7c3ef1712069c62b43ef8342067c5e043e58a3213da1d6c3ad17c90f5e0788cb487ab0e8415e8d6a84ff0e8413f43cd8a6614a21e4c38d0a4e18f41e48d5e84ff0d3c13f43cb9bc2002c54a43c98a9a003c544432f9d320cbc38d43958e1e0dde22e80e286db)) (q (ReplayFast.packedGroup 6 0x245c0a3893a886f050c0a289fa88573994087431f8712321216bc17302e225ba093c323063e0b5c0c84045808a049a14fc5df053d0bae0b981710ff909de175891b028e2502029c27700a506c619581b0884f1f8c05b87f6883b097c1394235816a08d2043c57907fa021a20ac2c906ad102e1268002881303bc6d2440791aa0f4c46f4405880a02cc05a88f8880b19cc3f243a788121fd405b881c8137391c04d42ed838e0bb2108c37f0421074620381d082c30e9c0b040bb851602ea201c1f908dd10066d184ce814f029c011418f828a27b204dce07031d015e1ff8056807f094c12c803f01350fae1f5841d051d0fb610c80531b050f3613e8e78879709542cc8da48793069c5c043c78aaa361a1e2c21916c2360a1e1ce091b710f06262849e84230b3c0a18210877f282450383d3140903561c780d4876701543f787db028620d214ace2d1c120a52044c089090d0dee10c8e3e81af0e4c6af4089838e14b406b841b011100d62dd85b90069088e3438222827704ec1bd8d44875f15542f443738912175a19cc06b08150b9e04d8a9500ca07c20b3c013000e059a15fcde908850ace00983f48363051c0d842a58ba604e4247427f8b82310a10fc55915f5043e10f84e5021d054e1c98152811f0d441d18b631652030c1f6808e84c704d46d942138432084a084c195057e04c40ed400582120012120c1090c49043e0878241032e238a120c10f043e231c13788a10412090443f852111b209fc44785371512039447181990526098c45d88af054a226a13fc0b303f60ba2120c2b311c5043e13f810f05cd082e34e819083cf126c2a5410f843e09bc087418387ce38246d4410f8306043c1d0820905720ebc05980b11375060e104810f03fe087c1b98183149602cc19c8996830708240ff8521074a14d41b681990bd6060c4ed898f14360e74073816f03ce082c33289fd0c9e35ac1618240830708240ff86550cba1b0c32b8663016614d40cc85210ea2060c4b080ad12a9060e2158183181e272a1b9c209021e07fc1d183af01660dcc52543af83fe1dbc1cbc5571c610dce10f8a89074610b41b6845d0c0e0ee41c5855719d90bae0a1814513fd081628c85df0505043e10f8209129214d4102893d0a4a0bac08788f485d710b4544845d1cdd081629a819912420bac47a837303fa039c102875112050bae14984dd123625041c0832b028e0b3c2ef82eb072b362c65b410f832e24340cc84e31242043c49a4373832e2432173c20904fe24ac10f82e704de28aa1a1c39b02de0c860a2848c8637358c31c42e783fe1954059865d0c9a0c84088427f85ce0c6c10f826f043e09fc10482b30cee02a44cb81fd0673278452583358a3a0ba218dc2e7043e0c6c0cb8a38863708244bf89d114720bc4505831b021f07f403f810e864301fc18dc4e314490ba6073810d0c92192c33186a70856060a173c21f02b608cc1ca8a38804f1484013424191de19544dd421f80320826427820905860902104c2090482258c40c820910ce056c26e87f10526218c41b8e8b043d082610484e510cd082640382090fba07e442787f110ce21a4159cbfb0a4e071c3068535085a0db4737845106363a0428942419bde213a0a0c5270c7a357c021809f8752050404f8be48413213c4338869074a0db412082090fe10906434824110d21d44433886905e2210c1cc83870a42070c40c825f056620dc167869f05c7398c32b8701150e0ba430942b3813221a2061c53f0c3617cc0614241832e209a10fc26f10bd0426084821f0f8d08ee23a8314843f04243d68109074a19ac04940c5818a034c01141d180d60acc6e04109843e135408481d10f8a1d3c115c36d074a08220e8c109043e0cd40e887550a4e19dc67c80a9027a0dcc1e083c7078a0b9a0e8c21f06da0e940e882098c0e39320e8c21f06da17ac084833509c60f041e383c3078a1d0c28c826f0e8e109412086c10d8a177c36986bf0d9e1cec25c8401092e26dc0cf87268213042426a821f0f8a0cd428d83c1078e0f1413787bb084a1b1404c86cf0f0a052c24b4109821214bc0e8822b041205c439a4209843e04240e8852f045605dc3cb839f02da0cd428d81c3067215ec1ae8209064108ae19a851b038608ea0e8c52f066a146c0e1821f04120db2084c3350a36087c1e083c707860f141cb81090ece0db42f5826f0ec2109412086c10bbe1b4c3ab84b9136e05cc3944109843e0cd41d181d1021209bc07f83430f7a1c943c380b305c620bc4ab41d1843e2a2419a83c30a9a05b429b851b09c60f041e3842d06da08ac2f584b90daa1abc24b845d066a124427183c1078615246728d450a4a07447288bf6872f0cd410f849109c60f041e1839715120ebc3cb842d045609bc07f845d0f1a1c4c6cb8d4501661bcc7288bf8875f1a846e58109843e0cd439a80ff02121c921cbc76705e21d62104c5eb0411087e10f84e50e59087e26a87a5072e1cfc19a87b3043e04243ae814f0e2d0e5e3d983af066a13543d283c1078e0f0c1cb875d1c9e05b428c84970d961b4c25c85eb0c8d0ebe2938335027a051c565877e872f0cd426a821f0f490cd619a84dd0f3d0cd626e833486e709bc3de4209878e0f0c104433589ca1ccc26a84e30f6a1f0c19a874b0a4210b40e187bf05e21e3c0b9823b0a5e1d8c544854d0526) (q (ReplayFast.packedGroup 6 0xe0c6ec81d483ef06841e441d780e609520e9c5590aaa180a066c60d0a7e39ca00fc52d003e03341e1417d812a0962074c0cf1b0503462588028815702ac6c6400d8592003401bc14f147500361628a3b13e200dc074800c81070e04383400d936228ec4e9817d13020e7412f81c5070224b400685a91d2e283416786a301a21a441ed89c0801b14841ce825f038a0e0400680e51d2e2834167830d05c5003630681c50702097c1ce8e97141a0b3c14d869f0cca1c045758083146e0034519417d819a14b40de835b08ea111406140838bbe2d5201bc2c9006e28ea03dcbc319ae06a462c4037829e024c0a4803700f6046c0e98e9702fa020c66b41d3829200dc0cd807b0236047c19f81d309b2289c5ec83ff09a239446a54083833605f45e181a90346316464d8e250cbe064a03dc2c5010600dc0a4807b0242075c29f83f70c1a06640be81f7178607841fe84571a71075e01b8e970336289c0be8bc319ae068c2ee8c9a824f01d40c8407b810600dc0cd814900f6022c12281d7075617ec328812683af066c0e98d7b06b633b425381d91b4634f40d28cac80f7020c0a48e97006e066c0e981e10bf2182c03d82571cba0d5471283ee80f701ec09240838292090c124824f03ae0cfc01b819b0c1a04040418a270a7e07dc0f08d7b0bf2115c228835b0406129c0ec82ed03be059c27d840084072e9c1fe8ce683ef00bc0cd80a503262e6c63d83fd07fe06a46548ca3187a113c15584e88107066c1fb84d9014a064c6448c831736020c2bc820283af0cfc1278037033605240eb8a2703a62f641fe83ff09a235446a584c50c4e32b40cf8c6883af0cfc26c81d3814a064c6564149858a155a09fc35d0639045608a81af034a2e7208acbc503463272081c3831d2103ce08a8e5b1c2103a629f80f30b9608ea01bc0371459015e0778022806f005c02b815b002e015c1628095147609940a789811d2e28344e989f1006e040c31583810a3a1ea408081d30152032c074892c82070e0434a8cb681d30b3c1ce81c50e021c2c331869f1aca045413081d701d204fc0a48103177500de29f8265029e260474b8353012a0b14506827d0b7a157c26d8a3703a60a2c128863f1b4a03bc01b41d38702048c072821b0229015e51d819713a63a5c50683991362097c1c2851d029e26040e281d3125a015c364827306621a142ec82cd059e35944f881d7069604f417c835b026e030a0e9c3850a3a074c4f8834b0c0202a413983310bb20b3427941d3870a0b3c19886a901521c3457c8cb70bbe28ca0adc34b058a0254372410384821902076c3870bbe3a240e940af84ce03b202bc9b1016e24b200bc057015e040c11f84d509ba005c46b87d911b610b429a822b10f607ec4458a890a9a066404c82a7115a05940a5845d08ce138c0fb88cd07c211da00bc4dd002e056c149851d05061f8446f8883061e22ca141c5370a9a0664153836d085a0a4c54483a302b6119c22e84e30c0e07dc1f083b902760e2c14e4017821e005c15183a50a6a0db40cc809905fe0ae428b819701860aec188886d10e221cc165852f073a039c2ef8e2705050c4628b81fb110a0c3e05985df05060ba66c48956859721b40bb8874857705943e587d1076630f42ef8581187d005e33b8bfb045602a409e88df0a3a12142718133080e005c6c042b9911a1f6c0fd887c85471f8444181fb11250a7644b8879119e3a2c455423f9cca040a0f1c3d701e20fc427c8c13093d040e05780570206078c14e88cb0e1e393c11f8e4f06220bc415384dd01c61c3c22e846709c605ec0fb83e102750a76057805702060ae40f1c8cb110e230c0f180eb07261acc17884e309ba135445a81930266231414e810f02ee0f4c64682871945078e46584dd118a0bc445a8887118611ec69784d509c6231c0c9813302ee0f4c65686f31941040e05782a303c614dc46585570e1e0ec408180fd113d040e14c82cb020634a215cc14f11950a8e05781e30aae221c46584d505e2043c45a819302ee065c1658c9083c7230c05781e3113e065c46541e38a3a2254465838504be0aec43b80b71c7a09cc3428d650d56075c26e88c5092610a2057c0af119100b61c88acb02a200b40ef411181ca2f9203ec877118a052c454405780fa015c057c0191cca1f7a03ec057015e155c088889911b608ac178837910f622e446c8e650fb202c4477807d0cae0c3c445411180ae02bc2ab81e302220e340ad822b1126135464288e30326116c45f411181be2fa408880b5016621ba0f1c2c9199504463e480b70f9902be057875111b502be28e8e65022219dc0ad822b01520ae40578892822304443a888930fc2220c54480b301ca0c6a088c51d05721d4405787e10166220a057c8a505d21f8203ec15b1c61015e46588c911860bc403e87d500ae221c22188770caa02cc32e864d0d8610a408883ff09c6230202bc7d5032e227c27188c100ae135446340578a3a0ba405780e705e222d41cd852f15d605dc3e986650cd2199c353868d0c620a8c02b85ab0dd60ccc212407d889a230c23788950aae01f444f80ad1cea21da03ec1e305e222d403e8463118d11be17888b503c61354463819302ee11ec1628c8e88c7064c22dc17718f5110e07183110a4e110a226c14f110d110e2a183b10c1a1c3c23183f2887b0b246b54437886e) (ReplayFast.packedGroup 6 0x3dc121827f03d208d42ef84dd148107a657581e884ff023c4688aeb03d603b2121c09301ee023c02f81b904fe234426e8243119d09fe04980f705be023c02f81b9053e15340138dcb01da0a9c232832b04fd0a7e049865b0d9e03dc4c480bf053b13744c342358cb61a4402f81b9042207a607682f1004d060611a898681ef135404940cf8126023c10940939492006442c82a31316024c076839b011e234c02f81b90a420e946bd8a45080610f44fb409380be06e400c88590a420a8c4c5808f11a603dc4eb839d149219445228403063e27da047c0930266060407e808f05c5024e6a782c90586024c02f80cf072d024e13781e91a9e0a74006405f81260a7c02f8e4903d10c46018821f0c050a7e513809384de017e02f8a2701260a7604c8a488127017c04941e980322162049c093144d017e73a81e914520a741ad863d1cea07a40c583a102660a7c665805f19990a7673a81e9053a0e340c5867707760a7e054813300b228fc42d833513190a7673a8a2903d3149c0e3860d045614d428a88490a92187430d823f0b96117422885eb002e273c387851312f2120c25e80e703d2043a145c47305161be414e863a842709bc00b41f78a6a0ac20f5c29f11a5009e52484dd148628a452381f711aa0b8c01381b90a322924293818b19f239644c6813d01da25c4297839b0b6e07ac19785eb06521764305402785c607dc46a8a471452009c4fc8293131a084c732885a804f2924013865b0d9e02fc26e8a42842705c429783d513b22bd4332864f07aa27641ce834111de12344dc813d0586084a171ca49026614dc0fb88d5148e28a40c584dd052606e452189f903fe02fc42d86d1056211043308a3f176626e20fbc4e514910566510815912f107b60f684271005056e5c483ff18b90086010815b034a07da0a5c2e3110222c40a588dc85c70d64171891c83ab25fc0fc892a819f033c47f41b9927224dc0ea8879063624541c08311126a0bc426e80ed126606e4167832b017e177c6e4431b92720264492431192720de449241d589ca24da076ca05062228440ea8a17054604cc50c822b0132137448f89e701da284a188c26f142d075650b883d140a0754099818b123e07fc27288b683ab281450b81d5123e08ac50c41d5907a148418889c9063626a4058825f03a90c6e502875114310c460cb8a18861f073c0dc8a86804b009401b85a8861b21ac186809910a10c36049885085f3086416a41f58a4e076c6af86d900ca07d217bc385136109fe0cd81cf028609fa074c0e91cf10bbe31f853f083611d4311840908d50b6e16d81a3033e311a16dcc79035230e2160c4dd07c1080e0d18b8a81ef0cdc1d082c1076a0d7c07b41b786e60b6c0c841538a4a106c0db414d84da054c10140cf84da033c40980b11261051e0a681471225033e067881285db214c174c1ff125d00ee00c803a85c7051450040cf816602d4102403b806e2144049803b06f20b8a01dc03709b6033c0c5886b1c2a00ea171c037019d0a6e51189cf124a25e40a2839d144a2494297829a85ab0e3c16a85e305ed0aee15d897a859731ec1658ba6859b06fc04a42cb833e312a15fce9714750aee0fc8926850707e414142b989fa140a155c14303f2123201bc0ff006d0a8e0a780ff14510a7e17888d484e711ec139429b82e2123211dc45307e50816102886f09ca2412102c90711fa0de4481890511fa137404c890114f223ea0fdc2bd0592016400c88288137106c239853302c6026c236405985920b0c15e8059040a08ec4a6826f101a23e40fd85571336101414d423b80b20b0c15e8205059208ec4cf428b88e6149415f83e684772a24216845d04de155c06f899b080a2fe2102c2bd05860164115899e80b30b2416182bd040a08ec33b822b04de20ac4b284e309ca155c00b82e113b207f402c423b857a0b0c16482050a660a2c41587f903320de4410810f0a5e13743f2882504761f3c4db826f05450a2e15e82c305920814137828b0aae0a6c26e829f013225940fd8910853f0a7c0fd81fd09ca21c2102ca8903160e8c137866b0aae037c102842d08ba39bc29182a305162fe2151c7e5103e208c7458824840b062c4158911138e1374145820513b90a7e4af88e9040a256a14ec3471826058a018c55500610a6e1378e30851702c448884d509ba139404c810f121621c453c890882b700840ad84691719056e0d68a591865054e1d380b1127d025652a8a9914ba067c55b4083822a336203dc07b01062e9c0d58b8a810706b40d78c4a80af356c26d82c500ae056c041405782a60254065839300ae076207dc35d01f50a0e2978171064109f61c383810fcd09ce29883d701e20f042a4426783f205146244263892e112c24a415982b21952130c35b0c590816174820484b301ac1fa4251820208fa124c5271595020e49689f1146e1384519814b0105090e2ef82ee848310ec728423f89ca006442883b710d5033e00c8850819b0d6c0f940898a5a121c0e380cf0c1a14fc23a841b019a0f6404440cd9d1a098c06641bd868e1b62033c0670321063e0de85a881e70e74079414d80fa063c0a3c143028e24a2091c9d50732283a02bc123029a02bc02b423b83f20d0a00fc475003d08d628d8aae817f146414f40af817e02ba10dc40f07c5080e1d3886083db08d40f6895083ab)))) (q (q (ReplayFast.packedGroup 6 0x31f2056c1f9015903b6167837d04b903a610786f881c713742718e08819700741a3820a816325f44c9875112a603644028991045623cc05881c30a6a06644b980cb069e0ef404c81fb12d60e641678e8281b339944be40d58562155a067c59f0699032e1c383850409030e72780e30c8e1c3c0458dde808b037c02240b3870e111a057c8eb0bbe23ca055c3c71a51009e1ff8026814f0ff401340a587f6009a04ec3f9004d00e61d3803880fb017c03e40918c1a214a047c11f045100de0cd8036807709cc01d408b89960a92044c19d03563262043c52703b600f436f407f89aa001203bc0190619018e26e85470a8a38da02bc18b09aa39640c9405180fe009a022c55703da2fa201cc14d137900de0e381c9004b378c3ff81f90fd1007e0ad8026801b001c00584990321001600c830d00ae00141a4800c800b0064186808f1476001470c81e1006e007c0c980a51925007e1a98056800b0064186808f00ae0d240068a3b006e00cc0678025000a34a422b8d24800b0c341a4800d06a60cfc306801f0aae39e4136821d0b0602bc02280050c7e115c12a8d111c5e000c68e808b042a304c33685f9098a35cc6958e35191d00166918bb719f6346c22e82470122022c08e82010072085460e8d0f00462fcc336805b025a0274002404580f20f2c12a805100ee33ec68d81571659007e006801f00f2018c691863f04aa119c022406388ae018a00fc475001a2ee469180970122022c60982b5003e16a40b2814b1881009600c830d00ae0d240068353067e00dc1f480a70112021c257826d004a155c6c68e0308ea15cc07c8296804b0064186808f147600dc02b833f06a60d2400680891af60d6c6948bbb012e04740138ccb07f200940c78d1f1c1e0762053c019061a00341fe802708f213640c980a5191d021e04383e900320c3402b8349001a0d4c19f80370112029c2058bb8814f0064186808f147635ec1b3835b00ae0d2400680a7049a02aa053cbbb175a16bc0c4821d1cf2018e23e843900c6009a043c3e900320c340478057069200341a9833f147600dc1068087011235ec2fc853b06b60d9c05984d1099e1364284848b004e030c0538bbb040e018a053c0910116045c08e80a6818734a407c8bb90173160c6e140b3811e015c00c830d067e00dc0678349001a00cc1a98a3b0c1a02cc04b82370156009c09c8d2901f2380c19e83ea8167075c1e540ab80320c3404780570692003408e828d136102260c980a51922323c5c880970822009c1fc8c8c80af023c51d8197011e00641868037130203545068057136228ec4e9808903c228dc0bb853f0c2e02cc2ab816b01560212059c475062a03940794089811e015c4d889d304be0064186803713020354506839b05ee071451d853f0b8e02242fc8085146e05dc07980e50156155c70e847505de171412b840d064902ae4c085f9146e14bc2f580ab001a088409b85e50b1a0f442528a330a321214131822d096d02ae648823d02fa0bfa044c019061a02ac02e80891a320c2418282a08113003459d80d880af023c51d8057032e274a02bc019061a0b140478037130228ec14c80b3019602e44f88e97141a015c04488c902de0cac07483cd0522098410e80c281d307840c98c8a817300641868a3b0196071c162860d04320fb46c183c5025e0b5407d815102ba0d9c2d980b90bca088c042808b0b321862059c08f00320c3401b8981073a0b1451d892d0a4203a446485a9198a03b44f88e97141a05bc63982ff032607740598d7a81db100c1958a370ca22832074c01900ae0c3206cc1850be6178c30540d5811e0afa067c08f032e28ea059c219058a0d941b387eb0d0e03a2049c39b02de0aaa047c0191cca0c3202fc19b028d01660a181451349003e6b781f307e60164007818c80b305fc15380d880a7105c09d8026806b0f4c013c027006a17b45124035804e28a451382f100a6108c2578035004e289c514805f037203b402c897902b22bac42486650c9e29bc4d6826509ba0a6c27288c080b3009c5148059029e212202cc02714520ec4029803500be06e41c38a27087e02cc32e864d02220432029c0271442009c51384730a4a39bc5144035804e28a409986471c9e131c513853500be00d42a481e309ca05ea01ac027144e28a429a864506ee04ca013c093004e04cc07f808f0426009c09984dd052603dc087805f037207fc42b88310bbe02fc3688635042203b417882e2804f024c01a8027011e017c0dc829300a500d601a80270126023c02f81b900a71374187403585ba016406783450126017c0dc80270c7202a4543813d0712023c0e18103002e235446787d703d6149429a836d074a0de427685f714c603b46b5810f112e014c575852f090a00d406a82950cca09ac1f24103819e017c0dc802714fe290c42b83a511de35ac16189b4819f13740494059804e024c047805f0372222453f829c804f033c04982350cba1a0c32b866300be06e412184af03d2009c4b483870746153426e816d13ea15f419483b9077a0e2c4d1805f0372399402c8831016238f2013c0930cae198c12184af03d2196c367829303020d1425783d512ba009c4a782c304320aba013c05f03720e1c32e8683020638f44c28027016207dc400418180be06e42ec85e70301090e04984d5085508d632b86630126) (q (ReplayFast.packedGroup 6 0x144429411d94d60274534411b86320012080c0bf10a503b66b8800481cf365c00240e5862e001206fcca1013a329a05fc1fd130502de22a8bec81631acc00240a986920dea03bc03b0082046a00cc0770202006433b80a904a2084c05f810f016201840fd40b3816e2e92058c01904a202cc05f81fb0586084c080810f0cee02a41158077071a062c6428057069e02c413782e08163030c26e80b101be0c445cd40df8c1617644ac85190839030e0b98976817f135400c40b7834a2f02030c0e703fa018457a40b389c6006203bc10100ee0404059823f042502ce2718050815b07fc0594055861a137402a80ad016e20b442080bf002e29e403f8208817f015405680b7105a210404983511d1620441c58dd7108d02de05f80ad039e05941d9830d05e2024c642838b01be155c1d38be6815b0c7c186829300aa21043fe80ad002e07e453f86570da6211c1b6807f0bd60824175852f044902b64db884680ab0c3426e80ad00aa2192056c11d015a0a4c02a80b6815b02fc00b80c300aa024c6a182c303f62074056880a818702fc02a8017016f20ec2ef837f01260e5410840558602073c0498099016e030c02a87fb1d161d443fb405589220c342168a890a9a139402a816500fe0a9c22e84e30dee0b0400f40c3816e026418683a50386047c41a80b11512039406180171ab213ac1c5882501da205a061c099016e0c3408f80b10392183429a80c3106a073c0cd8143065605942a3846518ad047e26e830c816f01fc104839b0132024c28f80b7002e07e420183030cca193c5378751101d02de04c81cf04fa047c1cd83a5061a070c0498d4f1ab213741c58835102e0b3c05b8e8303f5047e03f820907360c3414184e5002d024e04988331096026443040938126047600b80bf89ca0c32049c0bf10060c3443082f100fe20fc104852f01261fb4115884a817f0c3405f883f05e2218205fc11f1066047400b832b059e212c0c587ed061a137403f885d021e02fc6d683da823f0a4c425411d9096218408e82711029047618683b1047e1fb40e183870d4220fc5f280e5109626dc41982cf09d60974411411b808e04aa08cc4ef1cd50416012801681a72efc04e811a8193027463b40c58db20322041c4e309aa074c57084e3023215142a3851308a2020a05ec6fb0209027e1868a3d002e2fec0af86770456062c405886110ca13546a1805709c6043c13a803502e2342c651404f809e0c9a007c5270a6e034c0628433013e04c40c380bd001d046e5de80a71a61036604e8b9681ab07fc49340a599c20274673409b970631540528c5280f7005c0d781ab17a2318c01e850c8077001426e80051cea00ec092807b00fe0b240ea892b00f601fc1648a39000a138c03d82c500fe0b244d78a31024a0a0432d8629070600ec4bf819b05e2282c0c9816f036215f44f7832904de05240aa40899a66009c5e0402d8a4e00b203dc11b000a138c26e82c501b205b42ab812501aa05c4257803b0112026c0cd8c7b003a1784660807a813704940cd803b000a092413a815118f6049c04d40898236001427182c501b205b42ab812501aa05c4257819b0076022412486bd04ea054408f8d4b17b232b405281271aa1046e00284e309ba0b1406c816d0aae049406a82c9023604840b486bd19da07e408e8d4a82db09bc00240898112049406a82c903f224ba044c0050a6a0ac406c816d095e00ec092819b000a0bc40c9814f01aa05c416482c50aae31ec27181f9011204743138ca282db001429386bd023e39ba0aacc9b024a0b2413d8ca318f607e40d7811d02aa2e6a06cc16b0592049406a800502e212bc0b684dd01b224ba0b6c125033600ec16480050a6a0bc40a782b10326059402f8089186505ae73a800482ab001401d811b0242076c2a78cac81b30b24092805f02e214bc00281f9091a2a1c1cd865b01b21b3c05f8a3505e2282206cc12505920b140028913134227cc0fc838305e2053c4f289ed181e17c458e40d582aa035401d82c9000a23b429386bd023e39bc4c140d580760b244c182c9007612bc092819b000a0bc40a7819305ae03640a280d509c600ec06c80050a6a0b2416282b10aae25ec3138035194503560028535058a035461e41558076053c06c812500760b2453c8966829f13740024125800a139409940e98a4a03a41f381830062001c1fa817881ef009c5ed40f1804e2f62070cbd7004e352204dcba719c2029467340978afe352a01dc00508f600ec00280f7029e025c29b81e30a91025e00286b506d6026c0aa80f107ae025c269812501e60b14006817f01c103de07b815d84660012044c2c50aae056c090824f011231a20adc2cb02b606a40ce8b9a82b7080c61e4117822e2e920accbcb0352338202cc0590409055e6a884191959053606c81f912510416156869b0209052e669809d19a1051e699809d1a6d04ee2e8860a81fb339404e8cde813714cc0e480fd01e2026c65a41338426001204dc47308360c540a9809b1a02391c07a412f9d1a11146e1812a825b084c472411d925200d4493411980a613747334117804e337a088c111174202745d140fb8cfa03ea08acb8d09622e8a088c0a7004e3372086c4730009040e23d800481f71bec19140f989b609a207bc0050a4e14dc08f8119060d03ce2728004810704540418ba9034e) (ReplayFast.packedGroup 6 0x26c0d581a901a50116086800900020244090807f01e6053c0228d790746047c22983cf01160b641f94045829e03cc03f802d0012003c0c9839f0239010e03f80f305260c7c0c9400f877a040c122800e80130ef408180f3005a05b4004824b05860b840958045008604f41c482fd06ca19aa021c103029e03cc016807f026605b400483bd05860b8409581fb00f20f7408780450766016421b810b016a02b403080ae8013053c079802d026605b41de81030042020c09580190086027c004808f0035020e016814f01e601fc099816d004200040b2838907720da404180991676178c031841f0b7a006a04cc60b010703cc0998021029e05941c483b906d20d9404c831f09de000430289950512020a062c12d071a059c0624045877a040c01680f30586053c08c807f021e03cc1ee8133021a155c022803918b101166198171008904fe09f8c84801f02440908a9500560074007808b023d026e01080d5013604440d78b85013a2e1a06ac001037e0352061c1710185058e6ba860a81e305b405bc017005f00bc05b40e381c61bcc078415b8a26055e254808b0c1505560c08c6282a72e640138ca0829b0b4437d843505a5047e0e48d7908a605d208ec3b9071603e62ab801a81eb00dc56f40f1803a02fc05140b79782058c5d2402f805e315c0d78c48805f06a40d68cd4803700bc00d8bd9014e3542017c01b01e20534017810d016d038600080910242383c02584a5087610bc10d81750ab2038409a811d091d00be07c8091024200bc0cd81a901ea383c252843b085e03840ba40f9814e339a07ac0a718c9015602a87e281e30434079801714e2006c017814d1c1e056c074845117bd03a604881210a2605f407a855907bd038602581350dbe0a2200dc01b01d2009c22b8bde81ab024403a80e102b2066c06a40e981e2006a05bc0f3002d006e05b8bcb003613140748e0f02b603e2074c01b097629c40178152803729c4017801b14e200bc13480e90936044c289845f17bd02de01780b7023e05540b68e0f04d203a424d815918d2067c0ab41598226113c0ba415787d2055c2cf8d5682ab047c262816d1c1e056a08fc16d01f1006e00d849b02a5006e00d8153008e399c2ac85550566123a07cc017023e03e205bcd4b016e0492070c091024215b4227810d02ea005c08f83ce816f02445a6802f033603840ac80b718bd05360a68bcb014e351a0a6c027013a2f4a070cca319c2068c5e540c7882605a201cc02d002e06940d78b7f007230e404e8c370082055201cc017035e06945bf832900d619f461d810308ae031c090812717c6185c01c8cf304f1017661b81a5188901460358050809f01740a6805d009e040c01480e1013a061469d824f1a4d06160d281ab030d038608180e11a6a06940d5818481c3093c690405d809e01740b6816880bb00a402e84a518d6013c0d58d41049e34aa02ec04f08220172027c04f0312038404e80a7179d013e0278d528313053c103805c830f32ac0608c66830b32940608c6083070da41b083b9006d06060538b8882ff0d240b2417d81d2048424d817482f70f3c0ba4085810a2bfa0bccc47013a31120bbc33f054d05d6289800186c6000207fc0bf03c6028a006c19b0076003407f8357032500360cd814f01ce05ac00681e31982064c74b8983125e099c51a416f859a005a0b1c1ab171103de07b8bcc829b354c04e8d4c8273053415d803518ba067465040eb8672031c005808681ab04e4075409381aa024a075c45908aa1c1205bc07508b202da03dc017035603ac03d415f98c603ae04e8c5c804b0094075400f990a0e7c6b64005801e0012084c1090009020e041800481c7038c002405780ae0012043c0870009018e031800482a7054c0024155858200120a8c1f50009052615c80048287060c002414182c60012097c3ad000904b65fd8004825719dc002412783b60012091cda9000904862a28004823f137c002411d89ae0012089c533000903a62918004817f14dc00240a38a920012048c547000901c6293800480bf14940024051800a11fc08d80511b52017c0898c130c75017e00285251d1a044c0b14051800a11fc292803b0a6601440b1811300e2079c0974051800a14cc03581d1009a079a027c0a717b900c6002841b08e6149429980e905160d1c10780310375006e1f380048003001402780050002006c27284dd06d605d40b2860d11961834174805f1535013e1b5817508f60242016c4e300090006002801b00020dac1b88e6d05fa11ec00284e509ba13bc271860d050a0244465860d05d2014452f401b800a0dac0278a3d017e39b40028a3d09fe357c0a884d5023a138c0ef80430c1a28e40518983007600b40b88ac1000a1354000836b06e201cc2f08193003606ca08ec0050a0a0dac0a081f304720652051c60d0122260c02881fd01462a5452f40bf8c1a04b2027c00509ba0014271804e814705c40fe8ab8809f0014282836b09fe077c6af8043020608fc6fd81f302ce002409e80010c220dd4307837109aa043c08e86fb18260fd422c8473056e15542d183c7164a005c2f4804f0c160a3c194811f0c1a02444c18123017e028a08ec00509fe077c120850506d6357c0218103047e37ec0f98167050a0024087811d042632141dd808f023f00641758acc823b1834096811d0c1a))) (q (ReplayFast.packedGroup 6 0x84006811100531324070400d800600b4079814f06920032010c0030c0e00a4081807f004200ac127810f058e31ca015c0210006181c0148103005a01fc079810f022a04cc05382da8043040c016807f01e6053c00881110042024409082a70326399c1f081c90ab210bc0bd4021867e000a008c003005a01fc19f802a801b059c735400382da000a004c06b00a21b6409140038012000c016807f01e6053c00b80110df600340188021012200bc33e806b04b203ec30585610aaa17a4020803d034200e402e403d802e00f401740419cd60bcc026403d80d6304c69f4039834a00a418583be805f02240d380b280430034018801101e6000c016807f01ce008400b8103021e03ec22c80568043039c081800d0062004407980170006008401e80f50306069c52e400f801e28e2006c011005a03cc06a800d023600ba006c039002200b420c85550ada053c34d860b0bd201fc37d8219001a095a01cc02d00221064117801b001b00b403f8011019e03cc06a84190aaa15b40a7869b0c1617a427c80170cde05840a683a9001a0202017c02d0022044c0a7856d079e03cc0df84610a261084017802d01e6004406a807f083200e46408a94807300ec055402f805a03cc00880d500fe01d437d801704ae00bc0988049004500c600880f3002e0024016803102a6040c0108039007b0004048812100fe053c227815900c604d473f813a8073060c55b40318022000c016807f01e6053c03580fb022600e40818091050a03ac22c8339006207c4125800b020a01140f28158807300b4008807f00d6304c657401982d6043a008c011001200b407e8009002203cc00c802d028e005c0d280de802300640798017001200b4023804100b2004401c8043192d00e600b81ab00710046081802d01e6000c00b80370002002403f814f050a046401e80110026059c0328cb5010e037417c80bb044e018c20f8451010a040202cc059035e03645ca4059992e029c5c94041808e03cc00b81a3034a067400c8009000600b402080d300fe040c0878171050a01640328cb51d2e260a020c04118a9016603f8103021e0a140328057996a0b5a023c00300fe040c087801901e6005c004802d029e011c0b88111029606840bc8285023200f4008801302ce019465a80871306037474b8623032e02a414380a4808f0064004802d019231e2021c09d1929010604e8c5280330104004802d0032010c08840418006006408180f3002e00dc023804300fe02440a780410206114c2108bed000e01cc27781670dd231b406e40478032010c0798017001200b402c4043820600b403f80f3152a002c00e8c510392114c020c0010122048403f814f02ae05d200cc0f3002e0024016801900820304021815f035603f2021c02d0012051a020c0f3002e00b403f800c803300240294015814e329a004c009005a01fc079814f003203840208015021a005c0b48020802b00040488121003a399c1f08559085e0052020c019000202440908009005a01fc0a78041075207cc37f8043085e056a021c00108a603a2020c0f3005a00640818121008601041734043803200b40a78e2d00fe03cc12b825b0086011c65a82a7047a058a023c62f00f2182a021c2a9025d00fe023804b024d006607980190082012c0784019805a053c0b683e0801f04cc0b88982801300b40a78e2d000601fc07981c9039a071c0e584c9001e064c0048045004a040c03b802300d20062004c07f039203cc00781930a0e14040048003007e010c051404d8076094a022c1c903260d841b782f5156e2a6456a810715bd010e0e381c90206043c0128ab701a22b9201fc60500fe0724079800f032613242838501000604cc05181c70392040c01280f5156e2a645768aa715ad003e0e581c9005a053c716807f01e6003c033819100e6095a007c0f309920024016814f0a56003c0268019812a04ca007c00700de05041f04009805a053c716807f03a21bec12b4003805a01fc0a78b73000600fc37d82e516e6000c0078009005a054c01f83bd16e6000c00783dd001203cc03f8133005a053c087804305d600641f784ef0186304c7344043805a01fc01f8b730006003c00480f30266053c72c80bd02ca0fba01fcb7300060024029802d029e38b45b98003001e0024079807f02660fbc0258dff1cce182c01f8e590382074a01fc1651ba60e24682400380060ef2018c06b0df600fa001c02d01e6003c004807f0266053c1618003006206f402180570cfa09643058561075d010e016814f018e01040a1403180e20312001c00901ca01fc08782df001e0f7401680f3057a0204004824b00060b0c12280430266053c0de811905f604dc02282311b86096437a80310b1e08bc04b8217018619b464c8cb1190e30046b9805b1bb50116007800901e604cc016814f026e370c0224043801e010a02bc165008b057c0a381a101bd010e1de8245027d003e00480f300fe00b40a78057001e010c0b28045017e35e41d183bd01460ee401d805f06ba00ac0b4843501fa01ec0a34045803a064c20a8a94801f03cc02b8009005a01fc0a78149077a010c01d8165016e017c05180bf032632141c580cb0246038c2244009877a0af4079800900ae053c021816500fe00b400780d50266011411e860b00c201e60868e9a80c300b407980598222) (q (ReplayFast.packedGroup 5 0x3c00b800b000a0004001802d00fe03cc0a7817f002a002409c4017869e000a00ac0df033a057a005c001005a01fc029800b002a04a40b680ef01560fd200ac0f30266000c1a78001000a03cc00a80e5004900560028001000611940ae82ec801700b40018001000a182403f80f3029e00ec0058153002a03dc092819d01ce05b4038810f02e2005c012809308ca00bc00f803501b609e45bc4017800a000c0a7834507ba01540ff80ae802b0004016800b02a6001407981a30265002e0008003005a03cc0a7800f000e0d241a7815d1bf601f400f4007800601fc0798176800b0004016807f01e6053c002800b000e382408b825900120f1a007c00300fe03cc1964007805a01fc00383f502da0f1a005c005024a0004016814f0016014c70486f3007e028c05f8001005a000c029804b02aa053c71686090c0e01fc079801d0026003c1a2833b0462030c13b400f80fa003c0f78e52802700545cc400b800a0004016814f017203f2002c003005a006c1278cca8003053c079807f005a000c000801701220434005801900420a1c18983c701620fd4277801302de0012010c00301e600b4000814f00fe005c00d401980060004079802d021a053c03f801701f1002e03f802d00020434005801307ea115c1e38d2c801700b40488001029e03cc03f8003002e0434090800b0032056422b848f0ab2159c2de8d2c803307340e381cb02de13bc011400b889e002c00381e5006605d200bc0910206093c12c83390ac2002c0468005891e0562000c0910206000c01680f300420004006834f000a009406b8127021a0b82002c003020600b40798001069e0034010846502a20434176801680030004016814f040e006a000c103004200a401880910242000c3048607005a01fc079814f0002006406b812701da04cc1ae804f000a00ac00e80a102ea0f3c0db806d02821a4a002c35b0242040c001807f01e6033411c833f000a0422000c0f3026600a401081030006182401680f3029e00040128465005e009c01b8145125d00de0538036804f00e45c3802718b500e60d48bd509262f1a017c84d03fe2512000c0030c0e00b40278103004200a40008091024201fc079833b021e00e4015c02b05b600bc0ce8b868073064c6bc83a3047500de04e8b848063000c03f80f30392071c01281330676064c52a40298042040c00180f3029e04cc01481c7006e0d140b24029800600b40798029020601fc08780210c0e053c1a4833f069e05940b38133036a013c015802f034605cc5e383bf000200b403f8d69003610c410f8062805f2e5c0138c9e805712c4053809d17290086081802d01e6) (ReplayFast.packedGroup 2 0xf30266000c0028001005a01fc0a7800902da09a41f08627000e05540ce80128013000c0a7816d018d000e0028001000600b403f80f3001600240068011069e04cc00a806b04b21b64311812705d900260798133005a000403f80ff02d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21877 : (runProg 6 (evenMask 217) (s21877,get4 s21877 0) p21877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h52 h56 h62 h64 h80 h84 h103 h108 h124 h126
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u120 := (R u56 Z2840 56)
  have u55 := (R u64 (R u56 (R u52 Z2845 52) 56) 64)
  have u54 := (R u64 (R u56 (R u52 Z2851 52) 56) 64)
  have u40 := (R u64 (R u56 (R u52 Z2857 52) 56) 64)
  have u24 := (R u64 (R u56 (R u52 Z2858 52) 56) 64)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s21877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5633 u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z7060 u40 40),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,Z3044⟩,⟨⟨(R Z162 u20 20),(R Z4916 u48 48),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1134,(R Z6084 u54 54),Z1134,Z1134⟩,⟨(R Z2082 u120 120),(R Z7312 u40 40),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3528⟩,⟨⟨Z353,Z5095,Z353,Z353⟩,⟨Z1360,(R Z6404 u24 24),Z1360,Z1360⟩,⟨(R u109 Z2317 109),(R Z7523 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3873⟩,⟨⟨Z545,(R (R Z5263 u32 32) u48 48),Z545,Z545⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6749 u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2553 113),Z4430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z924 84),(R Z5708 u32 32),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7114 u24 24) u55 55),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3317⟩,⟨⟨(R u65 Z227 65),Z4973,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1170 u24 24) u55 55),(R Z6186 u24 24),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨(R u108 Z2175 108),(R Z7354 u40 40),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3591⟩,⟨⟨Z398,Z5132,Z398,Z398⟩,⟨Z1409,(R (R Z6462 u24 24) u40 40),Z1409,Z1409⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7650 u24 24),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,(R Z4032 u48 48)⟩,⟨⟨Z568,(R Z5432 u32 32),Z568,Z568⟩,⟨(R u93 Z1581 93),(R Z6783 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2614 113),(R Z4528 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1018 84),Z5768,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1969,(R (R Z7190 u24 24) u80 80),Z1969,Z1969⟩,Z3359⟩,⟨⟨Z277,(R Z5002 u32 32),Z277,Z277⟩,⟨Z1235,(R Z6248 u24 24),Z1235,Z1235⟩,⟨(R u108 Z2220 108),(R (R Z7415 u40 40) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3671⟩,⟨⟨Z466,Z5172,Z466,Z466⟩,⟨(R u84 Z1450 84),Z6524,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7710 u40 40),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z4148 u32 32)⟩,⟨⟨(R Z612 u80 80),(R Z5494 u48 48),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6831 u40 40),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2784 u120 120) u126 126),(R Z4670 u63 63)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4875 u63 63),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1056 29),Z5980,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2016 103),Z7255,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3458⟩,⟨⟨Z298,(R Z5042 u48 48),Z298,Z298⟩,⟨Z1316,(R Z6310 u80 80),Z1316,Z1316⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z7448 u54 54) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3793⟩,⟨⟨Z506,Z5229,Z506,Z506⟩,⟨(R u93 Z1487 93),(R (R Z6610 u40 40) u54 54),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2512 113),Z4219⟩,⟨⟨Z722,(R Z5576 u63 63),Z722,Z722⟩,⟨Z1760,(R Z6876 u54 54),Z1760,Z1760⟩,(R Z2970 u60 60),(R Z4750 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4779 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5656 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u108 Z1849 108),(R Z7071 u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R Z167 u20 20),Z4927,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1138,(R Z6122 u24 24),Z1138,Z1138⟩,⟨(R u109 Z2121 109),(R Z7327 u54 54),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3538⟩,⟨⟨Z364,Z5102,Z364,Z364⟩,⟨Z1369,(R Z6420 u40 40),Z1369,Z1369⟩,⟨(R u109 Z2322 109),(R Z7543 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3877⟩,⟨⟨Z555,Z5271,Z555,Z555⟩,⟨(R u93 Z1527 93),(R Z6756 u40 40),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2557 113),(R Z4470 u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4821 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,(R (R Z5716 u32 32) u63 63),Z934,Z934⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z7129 u40 40),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,Z3324⟩,⟨⟨Z247,(R Z4980 u32 32),Z247,Z247⟩,⟨Z1180,Z6196,Z1180,Z1180⟩,⟨Z2180,(R Z7365 u54 54),Z2180,Z2180⟩,Z3596⟩,⟨⟨(R Z404 u80 80),(R Z5141 u32 32),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1413,(R (R Z6478 u24 24) u55 55),Z1413,Z1413⟩,⟨(R u109 Z2360 109),(R (R (R Z7662 u24 24) u40 40) u54 54),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z4055⟩,⟨⟨Z576,Z5444,Z576,Z576⟩,⟨(R u93 Z1591 93),(R (R Z6789 u55 55) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2626 u116 116),(R (R Z4533 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4849 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1026 84),(R (R Z5782 u48 48) u63 63),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1974,(R (R Z7194 u40 40) u80 80),Z1974,Z1974⟩,Z3392⟩,⟨⟨Z286,(R (R Z5007 u32 32) u48 48),Z286,Z286⟩,⟨(R u84 Z1244 84),(R Z6264 u40 40),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2230,(R (R (R Z7426 u24 24) u40 40) u80 80),Z2230,Z2230⟩,Z3677⟩,⟨⟨Z476,(R Z5182 u63 63),Z476,Z476⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6540 u40 40),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7739,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z4156⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5522,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6840 u40 40),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u103 Z2830 103),Z4733⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4893 u63 63),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z5992,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2024 103),(R (R Z7267 u40 40) u54 54),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3464⟩,⟨⟨Z317,Z5059,Z317,Z317⟩,⟨Z1327,(R (R Z6320 u40 40) u80 80),Z1327,Z1327⟩,⟨(R u108 Z2290 108),(R (R Z7457 u55 55) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3800⟩,⟨⟨Z510,Z5237,Z510,Z510⟩,⟨(R u93 Z1491 93),(R Z6624 u40 40),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2516 113),(R Z4326 u32 32)⟩,⟨⟨Z746,Z5592,Z746,Z746⟩,⟨Z1765,(R (R Z6941 u54 54) u80 80),Z1765,Z1765⟩,(R Z2997 u126 126),(R Z4757 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z901,Z5663,Z901,Z901⟩,⟨Z1857,(R Z7080 u80 80),Z1857,Z1857⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z179 84),(R Z4932 u48 48),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1144,(R Z6154 u55 55),Z1144,Z1144⟩,⟨Z2136,(R (R Z7338 u24 24) u54 54),Z2136,Z2136⟩,Z3566⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5114 u63 63),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1383,Z6440,Z1383,Z1383⟩,⟨(R u109 Z2326 109),(R (R Z7570 u24 24) u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3998⟩,⟨⟨Z560,(R Z5293 u48 48),Z560,Z560⟩,⟨(R u93 Z1532 93),(R Z6767 u24 24),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u52 (R u49 Z2577 49) 52),(R Z4494 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z959 u20 20),(R Z5732 u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1953,(R Z7165 u54 54),Z1953,Z1953⟩,Z3333⟩,⟨⟨Z261,(R Z4986 u48 48),Z261,Z261⟩,⟨Z1193,(R Z6220 u55 55),Z1193,Z1193⟩,⟨Z2209,(R Z7375 u40 40),Z2209,Z2209⟩,Z3633⟩,⟨⟨(R u65 Z434 65),Z5148,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R Z6486 u24 24),(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2409 109),Z7688,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z4084⟩,⟨⟨(R Z588 u44 44),(R (R Z5459 u32 32) u48 48),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1595 93),(R Z6806 u24 24),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2713 113),(R (R Z4550 u32 32) u63 63)⟩⟩,⟨⟨⟨Z88,(R (R Z4854 u32 32) u48 48),Z88,Z88⟩,⟨(R u84 Z1036 84),(R (R Z5856 u48 48) u63 63),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u103 Z2006 103),(R Z7207 u40 40),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z3427⟩,⟨⟨Z290,Z5015,Z290,Z290⟩,⟨(R u93 Z1281 93),Z6284,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7434 u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3715⟩,⟨⟨Z491,Z5213,Z491,Z491⟩,⟨(R u124 Z1458 124),Z6560,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2496 49),(R (R Z7771 u40 40) u54 54),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z4169 u48 48)⟩,⟨⟨Z682,(R Z5536 u32 32),Z682,Z682⟩,⟨Z1712,(R Z6848 u40 40),Z1712,Z1712⟩,(R u113 Z2927 113),Z4738⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4907,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1118 u24 24) u54 54),(R Z6012 u54 54),(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,⟨(R u103 Z2029 103),(R Z7294 u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3495⟩,⟨⟨(R u103 Z335 103),Z5064,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1348,(R Z6344 u80 80),Z1348,Z1348⟩,⟨(R u45 Z2302 45),(R (R Z7466 u40 40) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3849⟩,⟨⟨Z519,Z5248,Z519,Z519⟩,⟨(R u93 Z1495 93),(R Z6680 u54 54),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2521 113),(R Z4352 u48 48)⟩,⟨⟨(R Z772 u80 80),(R (R Z5603 u32 32) u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z1808 103),(R Z6959 u24 24),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z3024 u60 60) u63 63),Z4762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4807,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z920 84),(R Z5671 u63 63),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1871,(R Z7102 u54 54),Z1871,Z1871⟩,(R Z3259 u128 128)⟩,⟨⟨(R u84 Z187 84),Z4957,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1148,(R Z6174 u80 80),Z1148,Z1148⟩,⟨(R Z2159 u44 44),(R Z7345 u40 40),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3575⟩,⟨⟨Z389,Z5120,Z389,Z389⟩,⟨Z1396,(R Z6454 u24 24),Z1396,Z1396⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7638 u24 24) u54 54),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R Z4008 u32 32)⟩,⟨⟨Z564,(R (R Z5306 u48 48) u63 63),Z564,Z564⟩,⟨(R u29 Z1564 29),(R Z6771 u40 40),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2590 49),(R Z4516 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4833 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z971 84),(R (R Z5742 u32 32) u63 63),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1962,Z7179,Z1962,Z1962⟩,Z3352⟩,⟨⟨Z268,Z4993,Z268,Z268⟩,⟨Z1229,(R Z6236 u80 80),Z1229,Z1229⟩,⟨(R Z2213 u44 44),(R Z7409 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3644⟩,⟨⟨(R u65 Z447 65),(R Z5156 u63 63),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1445,(R Z6504 u40 40),Z1445,Z1445⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7700 u54 54),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z4138⟩,⟨⟨(R u108 Z600 108),(R Z5472 u63 63),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6821 u24 24) u40 40),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2770,(R Z4588 u63 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4863 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 Z1040 84) u116 116),Z5966,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u103 Z2010 103),(R Z7243 u54 54),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3452⟩,⟨⟨Z294,Z5023,Z294,Z294⟩,⟨(R u93 Z1293 93),(R (R Z6302 u24 24) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z7440 u55 55) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3735⟩,⟨⟨Z500,(R Z5221 u63 63),Z500,Z500⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6582 u54 54),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2508 113),(R (R Z7810 u40 40) u54 54),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4207⟩,⟨⟨(R Z718 u80 80),(R Z5550 u63 63),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1749,(R (R Z6858 u40 40) u54 54),Z1749,Z1749⟩,Z2946,Z4742⟩⟩,⟨⟨⟨Z141,Z4911,Z141,Z141⟩,⟨Z1124,Z6046,Z1124,Z1124⟩,⟨(R u103 Z2063 103),(R Z7298 u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3503⟩,⟨⟨Z343,Z5088,Z343,Z343⟩,⟨Z1356,(R Z6370 u40 40),Z1356,Z1356⟩,⟨(R u109 Z2313 109),(R Z7493 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3857⟩,⟨⟨Z533,(R Z5258 u32 32),Z533,Z533⟩,⟨(R u93 Z1499 93),Z6721,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u52 (R u49 Z2526 49) 52),(R Z4404 u48 48)⟩,⟨⟨Z778,(R Z5616 u63 63),Z778,Z778⟩,⟨(R u52 Z1821 52),(R (R Z7011 u40 40) u54 54),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u124 Z3031 124),Z4770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4775,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5646 u48 48) u63 63),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1845,(R Z7068 u80 80),Z1845,Z1845⟩,Z3051⟩,⟨⟨(R Z164 u20 20),(R Z4920 u63 63),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1135,Z6096,Z1135,Z1135⟩,⟨Z2083,(R Z7315 u54 54),Z2083,Z2083⟩,Z3531⟩,⟨⟨Z354,Z5096,Z354,Z354⟩,⟨Z1362,Z6408,Z1362,Z1362⟩,⟨(R u109 Z2319 109),(R Z7531 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3874⟩,⟨⟨Z548,(R (R Z5267 u32 32) u63 63),Z548,Z548⟩,⟨(R u29 Z1508 29),Z6753,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2554 113),Z4443⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z925 84),(R Z5710 u32 32),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1924,(R Z7116 u24 24),Z1924,Z1924⟩,Z3318⟩,⟨⟨(R u65 Z232 65),(R Z4974 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1171 u24 24) u55 55),(R Z6188 u24 24),(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨(R u108 Z2176 108),(R Z7357 u54 54),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3593⟩,⟨⟨(R Z400 u80 80),(R Z5133 u48 48),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1410,(R (R Z6464 u24 24) u40 40),Z1410,Z1410⟩,⟨(R u109 Z2356 109),(R (R Z7652 u24 24) u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z4046 u63 63)⟩,⟨⟨Z570,Z5433,Z570,Z570⟩,⟨(R u93 Z1582 93),(R Z6784 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2615 113),(R Z4530 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4843,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1020 84),(R Z5773 u63 63),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1971,(R Z7191 u80 80),Z1971,Z1971⟩,Z3373⟩,⟨⟨Z281,(R Z5003 u32 32),Z281,Z281⟩,⟨(R u84 Z1238 84),Z6252,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u108 Z2223 108),(R Z7421 u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3672⟩,⟨⟨Z471,(R Z5173 u48 48),Z471,Z471⟩,⟨Z1451,Z6528,Z1451,Z1451⟩,⟨(R u109 Z2424 109),(R Z7725 u54 54),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z4151⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5502 u48 48) u63 63),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6834 u54 54),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2785 u126 126),(R Z4671 u63 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1057 29),(R Z5982 u24 24),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2019 103),(R Z7257 u40 40),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3460⟩,⟨⟨Z299,(R Z5046 u63 63),Z299,Z299⟩,⟨Z1321,(R Z6312 u80 80),Z1321,Z1321⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z7451 u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3794⟩,⟨⟨Z507,(R Z5230 u48 48),Z507,Z507⟩,⟨(R u93 Z1488 93),(R (R Z6614 u40 40) u55 55),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2513 113),Z4227⟩,⟨⟨Z724,(R (R Z5580 u48 48) u63 63),Z724,Z724⟩,⟨Z1761,Z6901,Z1761,Z1761⟩,(R u124 Z2976 124),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4783 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5657 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,(R Z7073 u80 80),Z1851,Z1851⟩,(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩,⟨⟨(R u84 Z173 84),Z4928,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1140,(R Z6124 u24 24),Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R Z7332 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3539⟩,⟨⟨(R Z374 u24 24),Z5108,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1370,(R Z6430 u54 54),Z1370,Z1370⟩,⟨(R u109 Z2323 109),(R Z7544 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3878⟩,⟨⟨Z556,(R Z5272 u48 48),Z556,Z556⟩,⟨(R u93 Z1528 93),(R Z6759 u54 54),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2558 113),(R Z4472 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4825 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R Z5719 u32 32),Z936,Z936⟩,⟨(R (R Z1948 u40 40) u54 54),(R (R Z7147 u40 40) u54 54),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,Z3325⟩,⟨⟨Z250,Z4981,Z250,Z250⟩,⟨Z1181,Z6200,Z1181,Z1181⟩,⟨Z2182,Z7368,Z2182,Z2182⟩,Z3613⟩,⟨⟨(R Z405 u80 80),(R Z5142 u32 32),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1416,(R (R Z6480 u24 24) u55 55),Z1416,Z1416⟩,⟨(R u109 Z2362 109),(R (R Z7665 u24 24) u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z4078 u32 32)⟩,⟨⟨Z577,(R Z5449 u48 48),Z577,Z577⟩,⟨(R u93 Z1592 93),(R Z6791 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u56 (R u52 Z2640 52) 56),(R (R Z4534 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4850 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1027 84),(R Z5806 u63 63),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1975,(R (R Z7197 u54 54) u80 80),Z1975,Z1975⟩,Z3393⟩,⟨⟨Z287,(R (R Z5011 u32 32) u63 63),Z287,Z287⟩,⟨(R Z1251 u120 120),(R Z6274 u54 54),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2231,(R (R (R Z7429 u24 24) u54 54) u80 80),Z2231,Z2231⟩,Z3707⟩,⟨⟨Z478,(R (R Z5186 u48 48) u63 63),Z478,Z478⟩,⟨(R u124 Z1455 124),(R Z6550 u54 54),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2490 49),(R (R Z7743 u40 40) u54 54),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z4163⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5526,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6843 u54 54),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u103 Z2833 103),Z4734⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4897 u48 48) u63 63),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1091,Z5996,Z1091,Z1091⟩,⟨(R u103 Z2025 103),(R Z7270 u40 40),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3465⟩,⟨⟨(R Z322 u39 39),Z5060,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1330,(R (R Z6330 u54 54) u80 80),Z1330,Z1330⟩,⟨(R u45 Z2297 45),(R Z7459 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3823⟩,⟨⟨Z511,Z5240,Z511,Z511⟩,⟨(R u93 Z1492 93),(R (R Z6674 u54 54) u55 55),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2517 113),(R Z4349 u48 48)⟩,⟨⟨Z747,(R Z5593 u48 48),Z747,Z747⟩,⟨(R Z1786 u39 39),(R Z6944 u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2999,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z904 u20 20),Z5665,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u108 Z1859 108),(R Z7087 u40 40),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u62 (R (R Z3183 u54 54) u61 61) 62)⟩,⟨⟨(R u84 Z181 84),(R Z4936 u63 63),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1145,(R Z6156 u55 55),Z1145,Z1145⟩,⟨Z2156,(R (R Z7339 u24 24) u55 55),Z2156,Z2156⟩,Z3570⟩,⟨⟨Z380,(R Z5116 u32 32),Z380,Z380⟩,⟨Z1390,Z6444,Z1390,Z1390⟩,⟨(R u109 Z2328 109),(R Z7597 u40 40),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z4003⟩,⟨⟨Z561,(R Z5297 u63 63),Z561,Z561⟩,⟨(R u93 Z1534 93),Z6768,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u52 (R u49 Z2578 49) 52),(R Z4496 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),(R (R Z5733 u32 32) u48 48),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1954,(R Z7173 u80 80),Z1954,Z1954⟩,Z3337⟩,⟨⟨Z262,(R Z4990 u63 63),Z262,Z262⟩,⟨Z1195,Z6224,Z1195,Z1195⟩,⟨(R Z2210 u44 44),(R Z7390 u54 54),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3639⟩,⟨⟨(R u65 Z440 65),Z5150,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1440,(R Z6488 u24 24),Z1440,Z1440⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7689 u40 40),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z4095⟩,⟨⟨Z593,Z5464,Z593,Z593⟩,⟨Z1643,Z6809,Z1643,Z1643⟩,(R u113 Z2714 113),(R (R Z4551 u32 32) u63 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4858 u32 32) u63 63),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u84 Z1037 84) u116 116),Z5960,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R u103 Z2007 103),Z7238,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z3430⟩,⟨⟨Z291,(R Z5016 u48 48),Z291,Z291⟩,⟨(R u93 Z1286 93),Z6288,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2273 108),(R Z7435 u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3716⟩,⟨⟨Z496,Z5215,Z496,Z496⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6564,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u49 Z2505 49),(R Z7774 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z4171 u48 48)⟩,⟨⟨Z694,(R (R Z5537 u32 32) u48 48),Z694,Z694⟩,⟨Z1723,(R Z6851 u54 54),Z1723,Z1723⟩,(R u113 Z2933 113),Z4739⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4908,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1119 u24 24) u54 54),(R Z6016 u55 55),(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,⟨(R u103 Z2058 103),(R (R Z7295 u24 24) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3496⟩,⟨⟨(R u103 Z336 103),Z5066,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1353,(R Z6354 u24 24),Z1353,Z1353⟩,⟨(R u45 Z2303 45),(R (R Z7481 u54 54) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3850⟩,⟨⟨Z522,Z5251,Z522,Z522⟩,⟨(R u93 Z1496 93),(R Z6681 u54 54),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2522,(R Z4366 u63 63)⟩,⟨⟨(R Z773 u80 80),(R (R Z5607 u32 32) u63 63),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z1809 103),(R Z6973 u24 24),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u124 Z3026 124),(R Z4763 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4808 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z921 84),Z5674,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7107 u24 24),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z189,Z4960,Z189,Z189⟩,⟨Z1160,(R Z6176 u80 80),Z1160,Z1160⟩,⟨(R u108 Z2164 108),(R Z7348 u54 54),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3581⟩,⟨⟨Z391,Z5121,Z391,Z391⟩,⟨Z1406,(R Z6456 u24 24),Z1406,Z1406⟩,⟨(R u45 Z2336 45),(R Z7643 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z4010⟩,⟨⟨Z565,Z5422,Z565,Z565⟩,⟨(R u29 Z1565 29),(R Z6774 u54 54),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2591 49),(R Z4520 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4837 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R (R (R Z5746 u32 32) u48 48) u63 63),Z980,Z980⟩,⟨Z1963,(R Z7180 u40 40),Z1963,Z1963⟩,Z3353⟩,⟨⟨Z269,Z4996,Z269,Z269⟩,⟨Z1230,Z6238,Z1230,Z1230⟩,⟨(R u108 Z2217 108),(R (R Z7411 u24 24) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3649⟩,⟨⟨Z455,Z5158,Z455,Z455⟩,⟨(R u124 Z1446 124),(R Z6514 u54 54),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2420 109),Z7703,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z4139⟩,⟨⟨(R u108 Z601 108),Z5475,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6824 u24 24) u54 54),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2779,Z4599⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4867 u63 63),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u84 Z1041 84) u116 116),Z5968,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u103 Z2011 103),Z7248,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z3454⟩,⟨⟨Z295,(R Z5028 u63 63),Z295,Z295⟩,⟨(R u93 Z1299 93),(R (R Z6304 u24 24) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z7442 u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3756⟩,⟨⟨Z501,Z5222,Z501,Z501⟩,⟨(R u93 Z1484 93),(R Z6584 u54 54),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),(R (R Z7844 u54 54) u55 55),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z4210 u32 32)⟩,⟨⟨(R Z719 u80 80),Z5553,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1756,(R Z6860 u40 40),Z1756,Z1756⟩,(R u62 Z2953 62),Z4744⟩⟩,⟨⟨⟨Z146,Z4912,Z146,Z146⟩,⟨Z1127,(R Z6054 u24 24),Z1127,Z1127⟩,⟨(R u103 Z2065 103),(R (R Z7302 u54 54) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3505⟩,⟨⟨(R u103 Z344 103),Z5089,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1357,(R Z6372 u40 40),Z1357,Z1357⟩,⟨(R u109 Z2314 109),(R Z7503 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3861⟩,⟨⟨Z536,(R Z5259 u32 32),Z536,Z536⟩,⟨Z1500,(R Z6733 u80 80),Z1500,Z1500⟩,(R u49 Z2530 49),(R Z4418 u63 63)⟩,⟨⟨Z779,Z5618,Z779,Z779⟩,⟨Z1822,(R Z7029 u54 54),Z1822,Z1822⟩,(R u124 Z3032 124),Z4771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4777,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5653 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z1846 108),(R Z7069 u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R Z165 u20 20),Z4924,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1136,Z6106,Z1136,Z1136⟩,⟨(R u45 Z2084 45),Z7323,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3533⟩,⟨⟨Z355,(R Z5097 u48 48),Z355,Z355⟩,⟨Z1364,Z6412,Z1364,Z1364⟩,⟨(R u109 Z2320 109),(R (R Z7541 u40 40) u54 54),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3875⟩,⟨⟨Z550,Z5268,Z550,Z550⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6754,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2555 113),Z4447⟩⟩,⟨⟨⟨Z35,Z4819,Z35,Z35⟩,⟨Z926,(R Z5711 u32 32),Z926,Z926⟩,⟨(R (R Z1945 u40 40) u54 54),(R Z7120 u40 40),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,Z3319⟩,⟨⟨(R u65 Z233 65),(R Z4978 u63 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1172 u24 24) u55 55),Z6192,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨(R u108 Z2177 108),Z7360,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3594⟩,⟨⟨(R Z401 u80 80),(R Z5138 u32 32),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1411,(R (R Z6474 u24 24) u54 54),Z1411,Z1411⟩,⟨(R u109 Z2357 109),(R (R Z7655 u24 24) u54 54),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z4047 u63 63)⟩,⟨⟨Z571,Z5436,Z571,Z571⟩,⟨(R u93 Z1583 93),(R (R Z6785 u40 40) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2616 113),(R Z4531 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4844 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1021 84),(R Z5774 u48 48),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1972,(R Z7192 u80 80),Z1972,Z1972⟩,Z3375⟩,⟨⟨Z282,(R Z5005 u32 32),Z282,Z282⟩,⟨(R u84 Z1239 84),Z6256,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u108 Z2224 108),(R (R Z7423 u24 24) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3674⟩,⟨⟨Z472,(R Z5177 u63 63),Z472,Z472⟩,⟨(R u124 Z1452 124),Z6536,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2466 108),(R Z7733 u40 40),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z4152⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5516 u48 48),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6835 u55 55),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2786 u120 120) u126 126),(R Z4691 u63 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4888 u63 63),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z5984 u24 24),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2021 103),(R Z7260 u54 54),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3462⟩,⟨⟨Z300,(R (R Z5050 u48 48) u63 63),Z300,Z300⟩,⟨Z1322,(R Z6314 u80 80),Z1322,Z1322⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z7453 u40 40) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3797⟩,⟨⟨Z508,(R Z5234 u63 63),Z508,Z508⟩,⟨(R u93 Z1489 93),(R (R Z6616 u40 40) u55 55),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2514 113),(R Z4250 u63 63)⟩,⟨⟨Z729,(R Z5587 u32 32),Z729,Z729⟩,⟨Z1762,Z6907,Z1762,Z1762⟩,(R u124 Z2987 124),Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,(R (R Z5658 u32 32) u48 48),Z883,Z883⟩,⟨(R u108 Z1853 108),(R (R Z7074 u40 40) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z174,Z4930,Z174,Z174⟩,⟨Z1142,(R Z6138 u40 40),Z1142,Z1142⟩,⟨(R u109 Z2128 109),(R Z7333 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3540⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5109,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1374,(R Z6432 u54 54),Z1374,Z1374⟩,⟨(R u109 Z2324 109),(R Z7559 u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3879⟩,⟨⟨Z557,(R Z5276 u63 63),Z557,Z557⟩,⟨(R u93 Z1529 93),(R Z6764 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R Z2574 u116 116),Z4479⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z953,(R (R Z5720 u32 32) u48 48),Z953,Z953⟩,⟨(R (R Z1950 u40 40) u54 54),(R (R Z7148 u40 40) u55 55),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,Z3326⟩,⟨⟨Z258,Z4982,Z258,Z258⟩,⟨Z1184,(R Z6204 u40 40),Z1184,Z1184⟩,⟨Z2187,(R (R Z7372 u40 40) u54 54),Z2187,Z2187⟩,Z3620⟩,⟨⟨Z406,(R (R Z5143 u32 32) u48 48),Z406,Z406⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6482 u24 24),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2364 109),(R (R (R Z7678 u24 24) u54 54) u55 55),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z4079 u32 32)⟩,⟨⟨Z579,(R Z5454 u32 32),Z579,Z579⟩,⟨(R u93 Z1593 93),(R Z6794 u24 24),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R u52 (R Z2652 u20 20) 52) u60 60),(R (R Z4535 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4852 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1029 84),(R (R Z5810 u48 48) u63 63),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1976,(R Z7199 u80 80),Z1976,Z1976⟩,Z3395⟩,⟨⟨Z288,Z5012,Z288,Z288⟩,⟨Z1254,(R Z6276 u54 54),Z1254,Z1254⟩,⟨Z2235,(R (R (R Z7430 u24 24) u55 55) u80 80),Z2235,Z2235⟩,Z3708⟩,⟨⟨Z486,Z5208,Z486,Z486⟩,⟨(R u84 Z1456 84),(R Z6552 u54 54),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2492 49),(R Z7746 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z4164⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5527 u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6845,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2835 u120 120),Z4736⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4904,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R Z6000 u40 40),Z1095,Z1095⟩,⟨(R u103 Z2027 103),(R Z7285 u54 54),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3488⟩,⟨⟨(R u103 Z330 103),(R Z5062 u32 32),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1336,(R Z6338 u80 80),Z1336,Z1336⟩,⟨(R u45 Z2299 45),(R (R (R Z7463 u40 40) u54 54) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3830⟩,⟨⟨Z512,(R Z5242 u48 48),Z512,Z512⟩,⟨(R u93 Z1493 93),(R (R Z6676 u54 54) u55 55),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2518 113),(R Z4350 u48 48)⟩,⟨⟨Z748,(R Z5601 u32 32),Z748,Z748⟩,⟨(R Z1788 u39 39),(R Z6951 u40 40),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z3022 u60 60) u63 63),Z4759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4804,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z906 u20 20),Z5666,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u108 Z1862 108),(R Z7095 u24 24),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3255⟩,⟨⟨(R u84 Z184 84),(R Z4955 u32 32),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1146,Z6170,Z1146,Z1146⟩,⟨(R Z2157 u44 44),Z7343,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3572⟩,⟨⟨Z385,Z5117,Z385,Z385⟩,⟨Z1393,(R Z6450 u24 24),Z1393,Z1393⟩,⟨Z2329,(R Z7625 u54 54),Z2329,Z2329⟩,(R Z4006 u32 32)⟩,⟨⟨Z562,(R Z5298 u48 48),Z562,Z562⟩,⟨(R Z1552 u126 126),Z6769,(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u52 (R u49 Z2579 49) 52),(R Z4510 u63 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z967 84),(R (R Z5737 u32 32) u63 63),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1956,Z7177,Z1956,Z1956⟩,Z3339⟩,⟨⟨Z263,(R Z4991 u32 32),Z263,Z263⟩,⟨Z1198,Z6228,Z1198,Z1198⟩,⟨(R Z2211 u44 44),(R Z7402 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3641⟩,⟨⟨(R u65 Z441 65),Z5151,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1443 124),Z6496,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2411 109),Z7695,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z4119 u63 63)⟩,⟨⟨Z594,Z5466,Z594,Z594⟩,⟨(R Z1653 u80 80),(R Z6819 u24 24),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2720 113),Z4563⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u84 Z1038 84) u116 116),Z5962,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u103 Z2008 103),Z7239,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z3434⟩,⟨⟨Z292,(R Z5020 u63 63),Z292,Z292⟩,⟨(R u93 Z1287 93),(R Z6294 u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z7436 u40 40) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3718⟩,⟨⟨Z497,Z5216,Z497,Z497⟩,⟨(R u29 Z1470 29),(R Z6570 u40 40),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),(R Z7789 u54 54),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z4187 u63 63)⟩,⟨⟨Z695,(R (R Z5541 u32 32) u63 63),Z695,Z695⟩,⟨Z1735,Z6853,Z1735,Z1735⟩,(R u113 Z2934 113),(R Z4740 u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4909,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1121 u24 24) u54 54),Z6020,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,⟨(R u103 Z2060 103),(R Z7296 u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3498⟩,⟨⟨Z340,Z5067,Z340,Z340⟩,⟨Z1354,Z6358,Z1354,Z1354⟩,⟨(R u45 Z2306 45),(R (R Z7484 u55 55) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3854⟩,⟨⟨Z524,(R Z5253 u48 48),Z524,Z524⟩,⟨(R u93 Z1497 93),(R Z6692 u55 55),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u52 (R u49 Z2524 49) 52),(R Z4378 u32 32)⟩,⟨⟨(R Z774 u80 80),Z5610,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1815,(R Z6987 u54 54),Z1815,Z1815⟩,(R u124 Z3029 124),(R Z4767 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4812 u63 63),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z922 84),(R Z5693 u48 48),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 Z1906 109),(R Z7109 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u1 Z195 1),(R Z4961 u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1165,Z6184,Z1165,Z1165⟩,⟨(R u108 Z2166 108),(R Z7349 u55 55),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3585⟩,⟨⟨Z392,(R Z5122 u48 48),Z392,Z392⟩,⟨Z1407,(R Z6458 u24 24),Z1407,Z1407⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7644 u24 24) u40 40),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z4012⟩,⟨⟨Z566,(R Z5426 u48 48),Z566,Z566⟩,⟨(R u29 Z1567 29),(R Z6775 u55 55),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2612 113),(R Z4526 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4839,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,(R Z5756 u48 48),Z988,Z988⟩,⟨Z1966,(R Z7183 u54 54),Z1966,Z1966⟩,Z3355⟩,⟨⟨Z275,(R Z4997 u48 48),Z275,Z275⟩,⟨(R u84 Z1232 84),Z6244,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u108 Z2218 108),(R Z7412 u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3651⟩,⟨⟨Z459,Z5159,Z459,Z459⟩,⟨(R u84 Z1447 84),(R Z6516 u54 54),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2421 109),(R (R Z7707 u40 40) u54 54),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z4146 u32 32)⟩,⟨⟨(R u108 Z606 108),(R Z5480 u63 63),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6829,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R (R Z2781 u120 120) u126 126),(R Z4619 u63 63)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4869,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,(R Z5970 u80 80),Z1042,Z1042⟩,⟨(R u103 Z2013 103),(R Z7249 u40 40),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3455⟩,⟨⟨Z296,(R Z5037 u48 48),Z296,Z296⟩,⟨Z1304,(R Z6305 u80 80),Z1304,Z1304⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z7444 u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3763⟩,⟨⟨Z502,Z5225,Z502,Z502⟩,⟨(R u93 Z1485 93),Z6592,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R Z7846 u54 54),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z4211 u32 32)⟩,⟨⟨(R Z720 u80 80),(R Z5571 u63 63),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1757,(R Z6861 u40 40),Z1757,Z1757⟩,(R u62 Z2964 62),Z4745⟩⟩,⟨⟨⟨Z148,Z4914,Z148,Z148⟩,⟨Z1132,Z6062,Z1132,Z1132⟩,⟨Z2069,(R (R Z7303 u55 55) u80 80),Z2069,Z2069⟩,Z3506⟩,⟨⟨(R u103 Z346 103),(R Z5091 u32 32),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1358,(R Z6382 u54 54),Z1358,Z1358⟩,⟨(R u109 Z2315 109),(R (R Z7504 u24 24) u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3866⟩,⟨⟨Z539,(R Z5261 u32 32),Z539,Z539⟩,⟨(R u29 Z1505 29),(R Z6740 u40 40),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2531 49),(R Z4426 u32 32)⟩,⟨⟨Z782,Z5619,Z782,Z782⟩,⟨(R u52 Z1828 52),(R Z7053 u80 80),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u124 Z3034 124),Z4772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4778,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5654 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1848,(R (R Z7070 u24 24) u80 80),Z1848,Z1848⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R Z166 u20 20),(R Z4926 u32 32),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1137,(R Z6110 u80 80),Z1137,Z1137⟩,⟨(R u109 Z2110 109),(R Z7324 u40 40),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3536⟩,⟨⟨Z358,(R Z5101 u63 63),Z358,Z358⟩,⟨Z1368,Z6416,Z1368,Z1368⟩,⟨(R u109 Z2321 109),(R (R Z7542 u40 40) u55 55),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3876⟩,⟨⟨Z551,Z5270,Z551,Z551⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6755,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2556 113),(R Z4467 u63 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R (R Z5712 u32 32) u48 48),Z927,Z927⟩,⟨(R Z1946 u40 40),(R Z7123 u54 54),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3320⟩,⟨⟨Z244,Z4979,Z244,Z244⟩,⟨(R (R Z1173 u24 24) u55 55),Z6194,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨(R u108 Z2178 108),(R Z7362 u40 40),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3595⟩,⟨⟨Z402,(R Z5139 u32 32),Z402,Z402⟩,⟨Z1412,(R (R Z6476 u24 24) u54 54),Z1412,Z1412⟩,⟨(R u109 Z2359 109),(R Z7658 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z4051⟩,⟨⟨Z573,(R Z5438 u48 48),Z573,Z573⟩,⟨(R u93 Z1590 93),(R (R Z6788 u54 54) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2617 113),(R Z4532 u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4848 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1023 84),(R Z5778 u63 63),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1973,(R Z7193 u80 80),Z1973,Z1973⟩,Z3382⟩,⟨⟨Z284,(R Z5006 u32 32),Z284,Z284⟩,⟨Z1241,Z6260,Z1241,Z1241⟩,⟨(R u108 Z2225 108),(R (R Z7425 u24 24) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3675⟩,⟨⟨Z475,(R Z5178 u48 48),Z475,Z475⟩,⟨(R u84 Z1453 84),(R Z6538 u40 40),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2472 108),(R Z7736 u54 54),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z4155⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5520 u63 63),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6839,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u103 Z2827 103),(R (R Z4707 u48 48) u63 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4889 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z5988,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2022 103),Z7263,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3463⟩,⟨⟨Z308,Z5058,Z308,Z308⟩,⟨Z1323,(R Z6316 u80 80),Z1323,Z1323⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z7456 u54 54) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3799⟩,⟨⟨Z509,(R Z5236 u32 32),Z509,Z509⟩,⟨(R u93 Z1490 93),(R Z6620 u40 40),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2515 113),(R Z4251 u63 63)⟩,⟨⟨Z745,Z5588,Z745,Z745⟩,⟨Z1763,(R Z6912 u54 54),Z1763,Z1763⟩,(R u124 Z2988 124),Z4755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z900,(R (R Z5662 u32 32) u63 63),Z900,Z900⟩,⟨(R u108 Z1855 108),(R (R Z7078 u55 55) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z175 84),Z4931,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1143,(R Z6150 u54 54),Z1143,Z1143⟩,⟨Z2133,(R (R Z7335 u24 24) u40 40),Z2133,Z2133⟩,Z3542⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5110 u48 48),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1380,(R Z6436 u55 55),Z1380,Z1380⟩,⟨(R u109 Z2325 109),(R Z7569 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3881⟩,⟨⟨Z559,Z5279,Z559,Z559⟩,⟨(R u93 Z1531 93),Z6766,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2575,Z4487⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4827 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,(R (R Z5724 u32 32) u63 63),Z954,Z954⟩,⟨Z1951,(R Z7150 u40 40),Z1951,Z1951⟩,Z3328⟩,⟨⟨Z260,Z4985,Z260,Z260⟩,⟨Z1190,(R Z6214 u54 54),Z1190,Z1190⟩,⟨Z2189,(R (R Z7373 u40 40) u55 55),Z2189,Z2189⟩,Z3632⟩,⟨⟨(R u1 Z408 1),(R (R Z5147 u32 32) u63 63),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1438 u20 20) u32 32) u60 60),(R Z6484 u24 24),(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R (R Z1438 u20 20) u32 32) u60 60)⟩,⟨(R u45 Z2395 45),(R (R Z7680 u24 24) u54 54),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z4080 u32 32)⟩,⟨⟨Z582,(R Z5458 u32 32),Z582,Z582⟩,⟨(R u93 Z1594 93),(R Z6798 u40 40),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2708 113),(R (R Z4536 u32 32) u48 48)⟩⟩,⟨⟨⟨Z87,(R Z4853 u32 32),Z87,Z87⟩,⟨(R u84 Z1032 84),(R (R Z5846 u48 48) u63 63),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 Z2004 103),(R Z7200 u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z3397⟩,⟨⟨Z289,Z5014,Z289,Z289⟩,⟨(R u29 Z1255 29),(R Z6280 u55 55),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2241,(R (R Z7432 u24 24) u80 80),Z2241,Z2241⟩,Z3710⟩,⟨⟨Z489,Z5212,Z489,Z489⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z6556 u55 55),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u49 Z2493 49),(R Z7761 u54 54),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z4167⟩,⟨⟨Z671,(R Z5532 u32 32),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6846,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2895 49),Z4737⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4906,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1117 u24 24) u54 54),(R Z6010 u54 54),(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,⟨(R u103 Z2028 103),(R Z7293 u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3489⟩,⟨⟨(R u103 Z333 103),Z5063,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1347,(R Z6342 u80 80),Z1347,Z1347⟩,⟨(R u45 Z2301 45),(R (R (R Z7464 u40 40) u55 55) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3848⟩,⟨⟨Z518,(R Z5247 u32 32),Z518,Z518⟩,⟨(R u93 Z1494 93),(R Z6678 u54 54),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2519 113),(R Z4351 u48 48)⟩,⟨⟨Z750,(R Z5602 u32 32),Z750,Z750⟩,⟨Z1789,(R Z6954 u54 54),Z1789,Z1789⟩,(R Z3023 u60 60),Z4761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z907 u20 20),(R Z5667 u48 48),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1867 u116 116),(R Z7099 u40 40),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u84 Z186 84),Z4956,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1147,Z6172,Z1147,Z1147⟩,⟨(R Z2158 u44 44),Z7344,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3574⟩,⟨⟨Z386,Z5118,Z386,Z386⟩,⟨Z1394,(R Z6452 u24 24),Z1394,Z1394⟩,⟨(R u45 Z2334 45),(R (R Z7635 u24 24) u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z4007 u32 32)⟩,⟨⟨Z563,(R Z5302 u63 63),Z563,Z563⟩,⟨Z1553,Z6770,Z1553,Z1553⟩,(R u49 Z2589 49),(R Z4511 u63 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z970 84),(R (R Z5738 u32 32) u48 48),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1961,Z7178,Z1961,Z1961⟩,Z3351⟩,⟨⟨Z267,Z4992,Z267,Z267⟩,⟨Z1200,(R Z6234 u80 80),Z1200,Z1200⟩,⟨(R Z2212 u44 44),(R (R Z7403 u40 40) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3642⟩,⟨⟨(R u65 Z446 65),(R Z5152 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1444 84),Z6500,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2412 109),(R Z7697 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z4120 u63 63)⟩,⟨⟨(R u108 Z595 108),(R Z5468 u48 48),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1654 u128 128),(R Z6820 u24 24),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2731,Z4564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1039 84) u116 116),Z5964,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u103 Z2009 103),(R Z7240 u40 40),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3451⟩,⟨⟨Z293,Z5022,Z293,Z293⟩,⟨(R u93 Z1292 93),(R Z6298 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2275 108),(R (R Z7439 u54 54) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3719⟩,⟨⟨Z498,(R Z5217 u48 48),Z498,Z498⟩,⟨(R u29 Z1474 29),(R Z6572 u40 40),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7808 u40 40) u54 54) u55 55),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4203⟩,⟨⟨Z696,(R Z5546 u48 48),Z696,Z696⟩,⟨Z1736,Z6854,Z1736,Z1736⟩,Z2942,Z4741⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4910 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,Z6024,Z1122,Z1122⟩,⟨(R u103 Z2061 103),(R Z7297 u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3500⟩,⟨⟨(R u103 Z341 103),(R Z5068 u48 48),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1355,Z6362,Z1355,Z1355⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7486 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3855⟩,⟨⟨Z531,(R Z5257 u63 63),Z531,Z531⟩,⟨(R u93 Z1498 93),Z6704,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u52 (R u49 Z2525 49) 52),(R Z4402 u48 48)⟩,⟨⟨Z776,(R Z5612 u48 48),Z776,Z776⟩,⟨Z1818,(R Z7001 u40 40),Z1818,Z1818⟩,(R u124 Z3030 124),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z923 84),(R (R Z5701 u48 48) u63 63),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7113 u24 24) u54 54),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3263⟩,⟨⟨(R u65 Z221 65),(R Z4968 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),(R Z6185 u24 24),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2171,Z7353,Z2171,Z2171⟩,Z3589⟩,⟨⟨Z395,Z5128,Z395,Z395⟩,⟨Z1408,(R Z6460 u24 24),Z1408,Z1408⟩,⟨(R u45 Z2338 45),(R (R Z7647 u24 24) u54 54),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z4030 u48 48)⟩,⟨⟨Z567,(R Z5430 u63 63),Z567,Z567⟩,⟨(R u93 Z1580 93),(R Z6782 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2613 113),(R Z4527 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4840,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1016 84),(R Z5760 u63 63),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1967,Z7185,Z1967,Z1967⟩,Z3357⟩,⟨⟨Z276,(R Z5001 u63 63),Z276,Z276⟩,⟨(R u84 Z1233 84),(R Z6246 u24 24),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u108 Z2219 108),(R Z7414 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3654⟩,⟨⟨Z465,(R Z5164 u63 63),Z465,Z465⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z6520 u55 55),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7708 u40 40) u55 55),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z4147 u32 32)⟩,⟨⟨(R u108 Z607 108),(R Z5489 u48 48),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6830,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R (R Z2782 u120 120) u126 126),Z4651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4870,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),(R Z5972 u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2015 103),(R Z7252 u54 54),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3456⟩,⟨⟨Z297,(R Z5041 u63 63),Z297,Z297⟩,⟨Z1307,(R Z6306 u80 80),Z1307,Z1307⟩,⟨(R u108 Z2281 108),(R (R Z7445 u40 40) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3773⟩,⟨⟨Z504,Z5228,Z504,Z504⟩,⟨(R u93 Z1486 93),Z6596,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2511 113),(R Z4212 u32 32)⟩,⟨⟨(R Z721 u80 80),(R Z5572 u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1759,(R (R Z6874 u54 54) u55 55),Z1759,Z1759⟩,(R u62 Z2965 62),(R Z4746 u48 48)⟩⟩,⟨⟨⟨Z159,Z4915,Z159,Z159⟩,⟨Z1133,(R Z6082 u54 54),Z1133,Z1133⟩,⟨Z2071,(R Z7305 u80 80),Z2071,Z2071⟩,Z3527⟩,⟨⟨Z347,Z5092,Z347,Z347⟩,⟨Z1359,(R Z6402 u24 24),Z1359,Z1359⟩,⟨(R u109 Z2316 109),(R Z7514 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3868⟩,⟨⟨Z544,(R Z5262 u32 32),Z544,Z544⟩,⟨(R u29 Z1506 29),Z6748,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2532 49),(R Z4427 u32 32)⟩,⟨⟨Z788,Z5632,Z788,Z788⟩,⟨(R u52 Z1834 52),(R Z7056 u24 24),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u124 Z3035 124),(R Z4773 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21877 ok21877)
