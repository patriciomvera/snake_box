import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s40025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007273) (lf 9445399573259522048008) (lf 57349)) (node (lf 6510092313) (lf 1144000075715338268) (lf 9445831940813982957616) (lf 6510092313)) (node (lf 4362592303) (lf 8264952078723155656732) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 698139315498287116) (lf 1827019) (lf 1827019))) (node (node (lf 1122313) (lf 3391773) (lf 7674521151578461880332) (lf 1122313)) (node (lf 15772000427) (lf 900827139937992756) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 1080973872335487006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 1130517865612050452) (lf 1990885) (lf 1990885))) (node (node (lf 663561) (lf 3391821) (lf 6789194534027151147028) (lf 663561)) (node (lf 12953460909) (lf 1144026463994478659) (lf 12953460909) (lf 12953460909)) (node (lf 114912724033677) (lf 8265060175009817395246) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908967) (lf 1130537658029604902) (lf 1908967) (lf 1908967))) (node (node (lf 7896026205551422750854) (lf 3539325) (lf 9002947939163911618582) (lf 7896026205551422750854)) (node (lf 1405154423445291032) (lf 7084360455804573614104) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14295916741) (lf 1080980471687053376) (lf 14295916741) (lf 14295916741)) (node (lf 132507057856721) (lf 1062958374113345606) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1204363) (lf 14093889002893308969022) (lf 6789194527430081380360) (lf 1204363)) (node (lf 15369281669) (lf 918841536971112478) (lf 8707800052675719594040) (lf 15369281669)) (node (lf 12819226783) (lf 7822320292945868685340) (lf 12819226783) (lf 12819226783)) (node (lf 761933) (lf 1044920335097200652) (lf 761933) (lf 761933))) (node (node (lf 13624270987) (lf 3162407) (lf 9076680866765797359628) (lf 13624270987)) (node (lf 95119232770189) (lf 954863182198366262) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 8264925065921484406828) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 1130511268676403222) (lf 7047258181) (lf 7047258181))) (node (node (lf 83418980840616371656237074) (lf 3539287) (lf 8707745989688981749780) (lf 83418980840616371656237074)) (node (lf 31339638579221) (lf 131956429054048) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040730823) (lf 7822284277342989189172) (lf 16040730823) (lf 16040730823)) (node (lf 7315742797) (lf 1071953478740197424) (lf 7315742797) (lf 7315742797))) (node (node (lf 10268893321) (lf 810731500307120152) (lf 7305703376888051138596) (lf 10268893321)) (node (lf 12416622745) (lf 7896071238244798824472) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856248672326) (lf 8265105227498765598796) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577896691) (lf 1130534362313244752) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9463472261) (lf 17249067201) (lf 7674728314962298044424) (lf 9463472261)) (node (lf 127005875364007) (lf 810742495423397932) (lf 9002947964452679057476) (lf 127005875364007)) (node (lf 1153027620231151792) (lf 1080987066340999196) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8523603999) (lf 738675560569667598) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828891447050372) (lf 3506485) (lf 7231799294908138962958) (lf 918828891447050372)) (node (lf 61026184060967) (lf 963875884313002048) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 7822284272944942678060) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1130504672546062372) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136348821) (lf 3228009) (lf 6493992586751244533782) (lf 117110136348821)) (node (lf 134702322458773) (lf 7822122132363240767512) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978770662473870) (lf 7527136373262611120182) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826438324271) (lf 1130531062167699512) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 846763051944411276) (lf 131951596429336) (lf 8560226089090658467876) (lf 846763051944411276)) (node (lf 1548459) (lf 8265105198911463276568) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 698140414741495816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1108015261108060268) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 9076734907762302648328) (lf 1543626759)) (node (lf 15637880997) (lf 1144021519279570988) (lf 8707908152260916215888) (lf 15637880997)) (node (lf 97926681115941660810297348) (lf 6715425577628246376478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 1130534357884059662) (lf 15101305041) (lf 15101305041))) (node (node (lf 122893) (lf 3408193) (lf 8707800029585975410702) (lf 122893)) (node (lf 8781442908838841073806) (lf 963880284506996808) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 7084360467899201519662) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 792724804284579878) (lf 15638257831) (lf 15638257831))) (node (node (lf 87421443301523) (lf 3162487) (lf 9445561710542689075222) (lf 87421443301523)) (node (lf 101717107859607) (lf 6715389545532692463640) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 8265105215404137693238) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 1130531062973005892) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4362330141) (lf 864776894858919964) (lf 9445669805729839185958) (lf 4362330141)) (node (lf 532541) (lf 6420241642551826022428) (lf 532541) (lf 532541)) (node (lf 1843401) (lf 936833943771676680) (lf 1843401) (lf 1843401)) (node (lf 16577781943) (lf 7231754255613330292744) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 286739) (lf 2105529) (lf 7305586267904576503816) (lf 286739)) (node (lf 1351843) (lf 783715955963707422) (lf 8560172056890246201400) (lf 1351843)) (node (lf 4228309023) (lf 7822239228152575868956) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 1130493675819008012) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370119) (lf 3522845) (lf 7674584201973245181964) (lf 110511187370119)) (node (lf 1417261) (lf 963869282075697204) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 9371864810638310735902) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 1130533258775068692) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3539277) (lf 9445525680646158417940) (lf 1204243)) (node (lf 1080969475564880044) (lf 1008922871206674499) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130305886822541) (lf 9371900848231422787630) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145161) (lf 828759098861748272) (lf 16175145161) (lf 16175145161))) (node (node (lf 31337759301653) (lf 3441023) (lf 8781695096670051434518) (lf 31337759301653)) (node (lf 12416639157) (lf 7896017195049270280216) (lf 12416639157) (lf 12416639157)) (node (lf 117112149942421) (lf 9371909865326282195008) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419314385) (lf 1130537660177088582) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1597587) (lf 9445881521099734106334) (lf 9002803816279254106120) (lf 1597587)) (node (lf 1368103) (lf 963877533244899358) (lf 9445777902016500924472) (lf 1368103)) (node (lf 1581121) (lf 9371846795140289593372) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 1071941932861472780) (lf 15101305037) (lf 15101305037))) (node (node (lf 5167620109) (lf 3326247) (lf 8560226075896518934540) (lf 5167620109)) (node (lf 130304007577765) (lf 1008913531129298998) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532526851584983048) (lf 7527082324569524437036) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7852564549) (lf 1130531059885998102) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190675) (lf 3473755) (lf 8707754996888236507156) (lf 99516071190675)) (node (lf 64324987412501) (lf 1144037459110920259) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040730767) (lf 9371810779537410097204) (lf 16040730767) (lf 16040730767)) (node (lf 132507057873101) (lf 1107982275759226928) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12416393353) (lf 864774695835664408) (lf 7231952429390097743908) (lf 12416393353)) (node (lf 1581241) (lf 7527172385566955733016) (lf 1581241) (lf 1581241)) (node (lf 103367511432038389123694614) (lf 8265105231896812109908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16309182643) (lf 1107999867945271376) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 10000375941) (lf 17248952545) (lf 9002893888271801679880) (lf 10000375941)) (node (lf 11208532105) (lf 900814488306286627) (lf 9076843027138708570180) (lf 11208532105)) (node (lf 565315) (lf 7084324430306089467934) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 1130500273023090702) (lf 1827031) (lf 1827031))) (node (node (lf 1171471) (lf 3424567) (lf 6789140487533087719438) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 1008911876090257472) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595131529) (lf 9371810775139363586092) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986815079) (lf 1130512369127571492) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822230218758660702340) (lf 3178861) (lf 6494001593950499291158) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 9371648634557661675544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 7527172402059630149686) (lf 6510223437) (lf 6510223437)) (node (lf 1648386740300103726) (lf 1130537659237564472) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 8117414155484147122316) (lf 1144021517937393688) (lf 9076734923155465437220) (lf 8117414155484147122316)) (node (lf 1564843) (lf 1144046256949018648) (lf 1564843) (lf 1564843)) (node (lf 14430150809) (lf 747682759421771784) (lf 14430150809) (lf 14430150809)) (node (lf 13798732086116386390102) (lf 1130538762373087342) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4764917767) (lf 3211529) (lf 9076842994153359736840) (lf 4764917767)) (node (lf 15637815433) (lf 878307492130979886) (lf 8781713142954398154832) (lf 15637815433)) (node (lf 112713432342661) (lf 7084369466302363254814) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 698140415546802196) (lf 843877) (lf 843877))) (node (node (lf 3288457225) (lf 3195205) (lf 9076861011850404134926) (lf 3288457225)) (node (lf 1450033) (lf 131954818703432) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 7084369475098456277038) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 882796796832153638) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171548823) (lf 3277175) (lf 8707745990788493377558) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 7822194189957278826520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 1144046258962284598) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 1130534361507938372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6509813785) (lf 918820090991370268) (lf 9445831935316424818726) (lf 6509813785)) (node (lf 4094009373) (lf 7895981168451274506268) (lf 4094009373) (lf 4094009373)) (node (lf 1008923978503880856) (lf 1062934733338279944) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249001717) (lf 8707502788712033533960) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1138821) (lf 2056435) (lf 9002686722688942260232) (lf 1138821)) (node (lf 1351717) (lf 878300893987373086) (lf 9445615772429915291704) (lf 1351717)) (node (lf 8523341855) (lf 7379562406379015110684) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956932425629850) (lf 1130500272888872972) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13490135177) (lf 3473695) (lf 7674638245168773726220) (lf 13490135177)) (node (lf 59926403915789) (lf 131953476263988) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 1080981568916996126) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 1130538756333289492) (lf 1925315) (lf 1925315))) (node (node (lf 12013723795) (lf 3473749) (lf 8560117993903508357140) (lf 12013723795)) (node (lf 12148170899) (lf 1008923975214694486) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 9371954891426951331886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 891809493645049904) (lf 1925227) (lf 1925227))) (node (node (lf 1677893641) (lf 16107724835) (lf 9445831926520331796502) (lf 1677893641)) (node (lf 106115288719513) (lf 7084369463003828371480) (lf 106115288719513) (lf 106115288719513)) (node (lf 16443416725) (lf 1080976074177347656) (lf 16443416725) (lf 16443416725)) (node (lf 9445818464107210014928) (lf 1153030364848504859) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1409359877) (lf 9408965512754617893054) (lf 7674674271766769500168) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 131952335372318) (lf 7674737355146901635140) (lf 10847144912192639614982)) (node (lf 8657575985) (lf 1080976071224557596) (lf 8657575985) (lf 8657575985)) (node (lf 14832738461) (lf 1130537656284774412) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093899) (lf 3506477) (lf 9076734909961325903884) (lf 112710479093899)) (node (lf 6936768500368374268044) (lf 1144021519950659638) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 9371756731943835041836) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 1130537656955863062) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136283283) (lf 3490145) (lf 8707800032884510294036) (lf 117110136283283)) (node (lf 64324987297813) (lf 139654084452478) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966907023) (lf 1080976072835170356) (lf 14966907023) (lf 14966907023)) (node (lf 132507057627309) (lf 1153059505128341552) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1286299) (lf 918841536568459288) (lf 7305793448880598712356) (lf 1286299)) (node (lf 499739) (lf 7822338305145354944536) (lf 499739) (lf 499739)) (node (lf 14967038151) (lf 9371954913417183887446) (lf 14967038151) (lf 14967038151)) (node (lf 7852679221) (lf 1130534363923857512) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13221666949) (lf 1157564758318907584) (lf 8560181037701221892104) (lf 13221666949)) (node (lf 15637815463) (lf 918841537910636588) (lf 8707800060372300988486) (lf 15637815463)) (node (lf 1614019) (lf 1080958479172468766) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 1130512367651176462) (lf 1826975) (lf 1826975))) (node (node (lf 10671480971) (lf 3211577) (lf 8560027918612425900046) (lf 10671480971)) (node (lf 131403519221927) (lf 131954483134528) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 8265060173910305767468) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 1130531060825522212) (lf 7449927751) (lf 7449927751))) (node (node (lf 30238650343447) (lf 3244399) (lf 8560036930209727168534) (lf 30238650343447)) (node (lf 31339772698647) (lf 7084261376612771282968) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948557) (lf 1080973873946099766) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090799) (lf 891820483057057819) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 105014031999119) (lf 774704902311346204) (lf 9076843009546522525732) (lf 105014031999119)) (node (lf 1466523) (lf 6715326497336932417564) (lf 1466523) (lf 1466523)) (node (lf 1761481) (lf 828747552714588168) (lf 1761481) (lf 1761481)) (node (lf 13798732086115580952630) (lf 1153055655428358260) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 11208302727) (lf 3195157) (lf 9076861008551869251592) (lf 11208302727)) (node (lf 1044931881714614408) (lf 1008913530592428078) (lf 9445840965605423759440) (lf 1044931881714614408)) (node (lf 8412670172896167502018) (lf 7379562407478526738462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876647) (lf 1130494775867523092) (lf 876647) (lf 876647))) (node (node (lf 5436219407) (lf 3162439) (lf 7305586274501646270484) (lf 5436219407)) (node (lf 4362477613) (lf 954875284275494988) (lf 4362477613) (lf 4362477613)) (node (lf 100344827885064449117683724) (lf 7379562416274619760686) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 936839992360697894) (lf 1908841) (lf 1908841))) (node (node (lf 100615985488007) (lf 3187075) (lf 7674737329858134196246) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 9371720692151699734552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 9371846814931498893376) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 1107993270875504708) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 237593) (lf 963856087936163868) (lf 9445561724836340236336) (lf 237593)) (node (lf 12953559213) (lf 7084333436405832597532) (lf 12953559213) (lf 12953559213)) (node (lf 679963) (lf 1098953083653939208) (lf 679963) (lf 679963)) (node (lf 17249001705) (lf 7231790284410349322248) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1138823) (lf 1711438234393477180) (lf 8707601867903835865096) (lf 1138823)) (node (lf 11611185285) (lf 864777994370547742) (lf 9002902921859335503928) (lf 11611185285)) (node (lf 17114341567) (lf 8265006121918684200988) (lf 17114341567) (lf 17114341567)) (node (lf 794717) (lf 891797947766325260) (lf 794717) (lf 794717))) (node (node (lf 9597722763) (lf 3227941) (lf 7674674273965792755724) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 878307492667850806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874311) (lf 1144046257351671838) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 1130494776001740822) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004497941) (lf 3408215) (lf 9445561709443177447444) (lf 29139004497941)) (node (lf 16308920467) (lf 131955757334595) (lf 16308920467) (lf 16308920467)) (node (lf 14027415751) (lf 7896026217641687826484) (lf 14027415751) (lf 14027415751)) (node (lf 16040943819) (lf 1044931880975925296) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330428896601853558792) (lf 734173610880778264) (lf 7305658340891777351716) (lf 10330428896601853558792)) (node (lf 12416639129) (lf 9371765728147973521432) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 9371954905720602493000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464106941382832) (lf 1130531063778312272) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 4630618117) (lf 70927023611969) (lf 9002839845076273135624) (lf 4630618117)) (node (lf 12282290311) (lf 1144001175226966046) (lf 9076689904751377694788) (lf 12282290311)) (node (lf 141300197695665) (lf 1080980469271134236) (lf 141300197695665) (lf 141300197695665)) (node (lf 8523620447) (lf 1153059502712422412) (lf 8523620447) (lf 8523620447))) (node (node (lf 112711552835717) (lf 3457327) (lf 9445795892225754628108) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 918841539252813888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012103) (lf 7896026213243641315372) (lf 15638012103) (lf 15638012103)) (node (lf 15906676933) (lf 1130494776941264932) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516071190661) (lf 3228003) (lf 9076843000750429503508) (lf 99516071190661)) (node (lf 103916265447573) (lf 6641530511643681980440) (lf 103916265447573) (lf 103916265447573)) (node (lf 999913480043151502) (lf 1080987067951611956) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1080994218401956012) (lf 891813891691561016) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1286173) (lf 1008895936929988632) (lf 7674737337554715590692) (lf 1286173)) (node (lf 417819) (lf 7896161310237346398232) (lf 417819) (lf 417819)) (node (lf 16577650839) (lf 698136016694919176) (lf 16577650839) (lf 16577650839)) (node (lf 16443662517) (lf 1071986464089030764) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 9445624753240890982408) (lf 1006706695)) (node (lf 12416589989) (lf 1008913530458210348) (lf 8707908146763358076998) (lf 12416589989)) (node (lf 1613893) (lf 7527055295275178770462) (lf 1613893) (lf 1613893)) (node (lf 8657838161) (lf 1130531059349127182) (lf 8657838161) (lf 8657838161))) (node (node (lf 11745222791) (lf 3473723) (lf 9076590795872761413646) (lf 11745222791)) (node (lf 105015105872015) (lf 918844280247222339) (lf 105015105872015) (lf 105015105872015)) (node (lf 1925323) (lf 8265105209906579554348) (lf 1925323) (lf 1925323)) (node (lf 6912794663) (lf 1130537657895387172) (lf 6912794663) (lf 6912794663))) (node (node (lf 47832447049751) (lf 3482023) (lf 7231952421693516349462) (lf 47832447049751)) (node (lf 65424633159703) (lf 7895918115857467949080) (lf 65424633159703) (lf 65424633159703)) (node (lf 132505178579145) (lf 9371864823832450269238) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114734831) (lf 936856485035114564) (lf 17114734831) (lf 17114734831))) (node (node (lf 999903581552459918) (lf 819740898585133084) (lf 9445525690541763067942) (lf 999903581552459918)) (node (lf 2056347) (lf 7822131141761518780444) (lf 2056347) (lf 2056347)) (node (lf 15101239449) (lf 1130511267736879112) (lf 15101239449) (lf 15101239449)) (node (lf 17114783975) (lf 5460866824533992112136) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355835527) (lf 3277079) (lf 5534689831825006821388) (lf 13355835527)) (node (lf 1400875) (lf 819754099167117364) (lf 9076897090125446414440) (lf 1400875)) (node (lf 8412670172895966150788) (lf 8265006123018195828766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942115) (lf 882790749048438804) (lf 942115) (lf 942115))) (node (node (lf 401421) (lf 3342663) (lf 8781325800401094754324) (lf 401421)) (node (lf 132503030849709) (lf 1008918479804039244) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724082829) (lf 8265006131814288850990) (lf 114912724082829) (lf 114912724082829)) (node (lf 197919140266056) (lf 1062940781927301158) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 9445624760937472376854) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 7822203197156533583896) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544308438262509879316) (lf 1080976073640476736) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363537) (lf 936857584546742342) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 794653) (lf 1008913529384468508) (lf 8707800048277673082928) (lf 794653)) (node (lf 12684992669) (lf 7084360458003596869660) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 1130538755527983112) (lf 1810635) (lf 1810635)) (node (lf 2023609) (lf 8707529810309797806088) (lf 2023609) (lf 2023609)))))) (node (node (node (node (node (lf 155653) (lf 16443580601) (lf 6124994647185017716744) (lf 155653)) (node (lf 794689) (lf 1144021518205829148) (lf 9445840948013237714992) (lf 794689)) (node (lf 4362592287) (lf 1080962877084827676) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 1130484879725854732) (lf 2056415) (lf 2056415))) (node (node (lf 4899151881) (lf 3440925) (lf 6125057699778824273932) (lf 4899151881)) (node (lf 11745452171) (lf 918833285130903604) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504384708614) (lf 7896125284738862252062) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876163) (lf 1044920335634071572) (lf 1876163) (lf 1876163))) (node (node (lf 5436219401) (lf 3440973) (lf 7231916391796985692180) (lf 5436219401)) (node (lf 16174686381) (lf 1144026468625399884) (lf 16174686381) (lf 16174686381)) (node (lf 130306155323533) (lf 1080976072432517166) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145189) (lf 1130538757541249062) (lf 16175145189) (lf 16175145189))) (node (node (lf 1253401) (lf 3359103) (lf 9076734915458884042774) (lf 1253401)) (node (lf 1405158271937331224) (lf 7379508360984463310872) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16443416787) (lf 9371900858127027437632) (lf 16443416787) (lf 16443416787)) (node (lf 141303419347153) (lf 1130533262130511942) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1335435) (lf 14093889002893308837950) (lf 7231916385199915925512) (lf 1335435)) (node (lf 99517413499013) (lf 954849988058832926) (lf 9002947957855609290808) (lf 99517413499013)) (node (lf 17114325167) (lf 7896107269240841109532) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 1130531059214909452) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3211559) (lf 9445615748240659480588) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 963877534855512118) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 1080959579623637036) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 1130512368188047382) (lf 7047258149) (lf 7047258149))) (node (node (lf 83418980840614172431630340) (lf 3359067) (lf 9076680871163843870740) (lf 83418980840614172431630340)) (node (lf 64325255864371) (lf 131956428505155) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027382927) (lf 7896071253637961613364) (lf 14027382927) (lf 14027382927)) (node (lf 7315742765) (lf 1130534360165761072) (lf 7315742765) (lf 7315742765))) (node (node (lf 12416393367) (lf 819738699561877528) (lf 7674638258362913259556) (lf 12416393367)) (node (lf 1515701) (lf 8265006119719660945432) (lf 1515701) (lf 1515701)) (node (lf 12617996332616565440534) (lf 1080987069562224716) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662547) (lf 1098992666072973339) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10000343173) (lf 141304358904033) (lf 8560172030501967134728) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 864785697394393132) (lf 9076734940747651481668) (lf 8486322024707295297670)) (node (lf 1153027620231119024) (lf 9371954881531346681884) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843423) (lf 747682759824424974) (lf 1843423) (lf 1843423))) (node (node (lf 918828892453707914) (lf 3522869) (lf 7674521152677973508110) (lf 918828892453707914)) (node (lf 61026184060943) (lf 963875879145463872) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455598217) (lf 7896071249239915102252) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 882795697320525860) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6641530511650192507012) (lf 3260777) (lf 7305649325995941199894) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 7895909108658213191704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 7822284278442500816950) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 1062950677531951160) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 990878240020267148) (lf 131954482806808) (lf 8707800041680603316260) (lf 990878240020267148)) (node (lf 1548443) (lf 1080981568514342936) (lf 1548443) (lf 1548443)) (node (lf 15101255893) (lf 1130485978969063432) (lf 15101255893) (lf 15101255893)) (node (lf 69826975260759) (lf 1130538762238869612) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 9445669789237164769288) (lf 2617368583)) (node (lf 15637717129) (lf 819750794189783086) (lf 9003056057440805912656) (lf 15637717129)) (node (lf 97926681115943859833552900) (lf 7084360459103108497438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821469) (lf 1130537656418992142) (lf 17248821469) (lf 17248821469))) (node (node (lf 3288457229) (lf 3522881) (lf 9445669792535699652622) (lf 3288457229)) (node (lf 8781505959783715651726) (lf 1008916274136809539) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710733) (lf 7822230230848925761582) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 1130500274633703462) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615582834835) (lf 3211639) (lf 7305793441184017317910) (lf 100615582834835)) (node (lf 135802102669463) (lf 7084324427007554584600) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 1080981570527608886) (lf 14430150867) (lf 14430150867)) (node (lf 17114718439) (lf 1062957274601717828) (lf 17114718439) (lf 17114718439))) (node (node (lf 6509813789) (lf 878307490923020316) (lf 8707908129171172032550) (lf 6509813789)) (node (lf 4094074925) (lf 6641602571436743295004) (lf 4094074925) (lf 4094074925)) (node (lf 15101141145) (lf 1130517864806744072) (lf 15101141145) (lf 15101141145)) (node (lf 16577650871) (lf 7674476113383164837896) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 548883) (lf 1908921) (lf 7674521149379438624776) (lf 548883)) (node (lf 1368227) (lf 878297595452440606) (lf 8707746009480191049784) (lf 1368227)) (node (lf 8523341879) (lf 7896026204447548293148) (lf 8523341879) (lf 8523341879)) (node (lf 1728667) (lf 747682759690207244) (lf 1728667) (lf 1728667))) (node (node (lf 13490004103) (lf 3359007) (lf 8560027917512914272268) (lf 13490004103)) (node (lf 26941055082509) (lf 1008905283517022260) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909063) (lf 8265096195010743402526) (lf 15503909063) (lf 15503909063)) (node (lf 1892547) (lf 1071941933398343700) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3375445) (lf 7231952420594004721684) (lf 1543675923)) (node (lf 1466419) (lf 1008922877850550356) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 8265105211006091182126) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974505) (lf 1130504673351368752) (lf 1974505) (lf 1974505))) (node (node (lf 1677910025) (lf 3473791) (lf 9076843001849941131286) (lf 1677910025)) (node (lf 101717107974297) (lf 8264952076524132401176) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832803989) (lf 1080987068756918336) (lf 14832803989) (lf 14832803989)) (node (lf 141303419314353) (lf 1107994367903711259) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099734106302) (lf 9076590792574226530312) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 1008895937332641822) (lf 9003074058645175894072) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 7822338307344378200092) (lf 4362543153) (lf 4362543153)) (node (lf 15101304989) (lf 1130534357749841932) (lf 15101304989) (lf 15101304989))) (node (node (lf 5167751181) (lf 3375405) (lf 8707800028486463782924) (lf 5167751181)) (node (lf 103915728511117) (lf 131953610481718) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101532530700077006856) (lf 7822230229749414133804) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7852564517) (lf 1062934734277804054) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235091) (lf 3318163) (lf 9076689878363098628116) (lf 117108257235091)) (node (lf 31339638464533) (lf 1144037463741677664) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681671) (lf 7896107282434980642868) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873069) (lf 1130538758212337712) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 828746454143238280) (lf 878307490654584856) (lf 7305739405685070168100) (lf 828746454143238280)) (node (lf 12953526425) (lf 7822320290746845429784) (lf 12953526425) (lf 12953526425)) (node (lf 14430134471) (lf 1080987070099095636) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056519836713138) (lf 1153059507275825232) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11074117765) (lf 17248952513) (lf 9076680864566774104072) (lf 11074117765)) (node (lf 15637733541) (lf 900814488306475052) (lf 9445777908613570691140) (lf 15637733541)) (node (lf 581699) (lf 7527046288075924013086) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 1130504671069667342) (lf 17114587351) (lf 17114587351))) (node (node (lf 2080497675) (lf 3506487) (lf 7231862345302922264590) (lf 2080497675)) (node (lf 91277957943850287122169894) (lf 1008913531800387648) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638077641) (lf 7527172396562072010796) (lf 15638077641) (lf 15638077641)) (node (lf 7047274567) (lf 936838892849070116) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957683957892) (lf 3244397) (lf 7231871356900223533078) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 6420178589958019465240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 7822320307239519846454) (lf 6510223433) (lf 6510223433)) (node (lf 1648386740300070958) (lf 1130538758749208632) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1302559) (lf 711654507528044572) (lf 9445669804630327558180) (lf 1302559)) (node (lf 1564827) (lf 6346391615862070296604) (lf 1564827) (lf 1564827)) (node (lf 15101255881) (lf 1130494775062216712) (lf 15101255881) (lf 15101255881)) (node (lf 13798732086116386390070) (lf 1153059509289091182) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4765048839) (lf 3293449) (lf 9445777875628221857800) (lf 4765048839)) (node (lf 15637880969) (lf 900827139535339566) (lf 9003074071839315427408) (lf 15637880969)) (node (lf 125908377247941) (lf 7527091324072197799966) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 1130485979774369812) (lf 876645) (lf 876645))) (node (node (lf 5435940873) (lf 3227973) (lf 6493929535256949604372) (lf 5435940873)) (node (lf 35737416622125) (lf 1144024264971190339) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 7379517380278345973806) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1130511269750145062) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615582834823) (lf 3309943) (lf 8781532967083465801750) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 7895981166252251250712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 7896107289032050409536) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 1098986069003108379) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 532511) (lf 918841536836894748) (lf 8707691961886615994416) (lf 532511)) (node (lf 499757) (lf 8264916049926136627228) (lf 499757) (lf 499757)) (node (lf 761939) (lf 1130533257969762312) (lf 761939) (lf 761939)) (node (lf 16577896681) (lf 5534689829625983565832) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1204357) (lf 2056427) (lf 9076473698983914684424) (lf 1204357)) (node (lf 10773348923200854310916) (lf 819744752982736926) (lf 7674737348549831868472) (lf 10773348923200854310916)) (node (lf 12953575607) (lf 7527136358968959959068) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 828747552983023628) (lf 1810525) (lf 1810525))) (node (node (lf 900803497552822404) (lf 3490079) (lf 8707655913298387664908) (lf 900803497552822404)) (node (lf 90671650296583557193433100) (lf 1144013269854871604) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453701) (lf 9371909846634584522782) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 1153006726691160084) (lf 1925283) (lf 1925283))) (node (node (lf 14161207443) (lf 3490133) (lf 8707691946493453205524) (lf 14161207443)) (node (lf 16308936883) (lf 1008923970718318659) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 7084369478396991160372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 1130512369932877872) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825410069) (lf 734172511369134104) (lf 9445840933719586553878) (lf 3825410069)) (node (lf 12953526455) (lf 7379517368183718068248) (lf 12953526455) (lf 12953526455)) (node (lf 134705007206597) (lf 1080980472223924296) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445818464107210014896) (lf 1153030366660919366) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2483101701) (lf 2105473) (lf 8560117987306438590472) (lf 2483101701)) (node (lf 12282355879) (lf 131951999082526) (lf 8560181070686570725444) (lf 12282355879)) (node (lf 96718788228421268288241712) (lf 9371864809538799108124) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1008927826794610844) (lf 1107970729880502284) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112711552835723) (lf 3522861) (lf 9445669791436188024844) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 900827140743299136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 7084369473998944649260) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 1130538756467507222) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321931657349) (lf 3514795) (lf 9002947938064399990804) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 5829873772398985314328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040648847) (lf 8265096207105371308084) (lf 16040648847) (lf 16040648847)) (node (lf 1080994218402152652) (lf 882806686598234139) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1302683) (lf 954846689523949592) (lf 7674728330355460833316) (lf 1302683)) (node (lf 516147) (lf 7896125281440327368728) (lf 516147) (lf 516147)) (node (lf 14967038103) (lf 1144046261780856928) (lf 14967038103) (lf 14967038103)) (node (lf 7852564533) (lf 1130537662458789992) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 8707754990291166740488) (lf 13221798021)) (node (lf 12416508041) (lf 963864884029186092) (lf 9002947965552190685254) (lf 12416508041)) (node (lf 1630403) (lf 6641611579735509680158) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 936833944174329870) (lf 17114587295) (lf 17114587295))) (node (node (lf 11745222795) (lf 3277113) (lf 9002749776382260445198) (lf 11745222795)) (node (lf 131403519221903) (lf 1144019869408149568) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 9371864818334892130348) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1062939682415673380) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830836387863) (lf 3285391) (lf 6789194535126662774806) (lf 47830836387863)) (node (lf 65424767508519) (lf 7379409281792660979736) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206729) (lf 7896125297933001785398) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735783) (lf 891820488761327684) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 855771350710796430) (lf 878296495806578716) (lf 9076861023945032040484) (lf 855771350710796430)) (node (lf 2056371) (lf 7084261378811794538524) (lf 2056371) (lf 2056371)) (node (lf 14430052505) (lf 1130504670667014152) (lf 14430052505) (lf 14430052505)) (node (lf 17114783987) (lf 1153059509691744372) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 9445795890026731372552) (lf 13355786375)) (node (lf 1044936279761125512) (lf 131953073610798) (lf 8781713156148537688168) (lf 1044936279761125512)) (node (lf 7822338331541218279556) (lf 7527136360068471586846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 792718756500865044) (lf 942183) (lf 942183))) (node (node (lf 106505) (lf 3211591) (lf 7674521155976508391444) (lf 106505)) (node (lf 1369129474381430828) (lf 963882476215304259) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100344827939107644646129676) (lf 7527136368864564609070) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 197919140266084) (lf 1130517866820010022) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 118208171532423) (lf 3219847) (lf 8560181045397803286550) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 6641611576436974796824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 7822338327135587500096) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 1130538759554515012) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 4362313753) (lf 963877533110681628) (lf 9076680886557006659632) (lf 4362313753)) (node (lf 12953559197) (lf 7895990175650529263644) (lf 12953559197) (lf 12953559197)) (node (lf 12765570287955020955674) (lf 1098963530357309448) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2105591) (lf 7305577260705321746440) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1204359) (lf 1711431637323710524) (lf 9076536749378697986056) (lf 1204359)) (node (lf 15369347237) (lf 878307491057238046) (lf 9076689898154307928120) (lf 15369347237)) (node (lf 12819292335) (lf 1080969474154692636) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 1130512367516958732) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476770955) (lf 3260709) (lf 8560117989505461846028) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 900819991971561526) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453641) (lf 6641611587432091074604) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 792718756635082774) (lf 1876069) (lf 1876069))) (node (node (lf 46731190542357) (lf 3424599) (lf 7305793440084505690132) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 131955758227542) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730827) (lf 8264961099116549947444) (lf 16040730827) (lf 16040730827)) (node (lf 16040943787) (lf 1130531061630828592) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122774184073) (lf 711652308504789016) (lf 7674593222366639472676) (lf 84122774184073)) (node (lf 12953526453) (lf 7379562404179991855128) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 1144046260170244168) (lf 1761367) (lf 1761367)) (node (lf 9445818463007429755056) (lf 1062963871671484496) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 2483200005) (lf 8657838145) (lf 9076626821371245559816) (lf 2483200005)) (node (lf 15503646887) (lf 1144021518340046878) (lf 9445624786226239815748) (lf 15503646887)) (node (lf 869299194305118384) (lf 9371900838335818137628) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338079) (lf 698139315632504846) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552966797) (lf 3244337) (lf 6051198666989325418510) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 954868685058244672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512009) (lf 8264961094718503436332) (lf 13490512009) (lf 13490512009)) (node (lf 15906676901) (lf 792723704772952100) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136316053) (lf 3342691) (lf 9076861015148939018260) (lf 117110136316053)) (node (lf 101716973625493) (lf 7084252369413516525592) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071971074081079438) (lf 9371954894725486215220) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1067481769849749676) (lf 1130512370469748792) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1946329101) (lf 1008889885857701912) (lf 8560181053094384680996) (lf 1946329101)) (node (lf 11584834534455200006170) (lf 8265096191712208519192) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 118211661586583) (lf 1130481580922486792) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 1130534364192292972) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1543577607) (lf 3293443) (lf 8560226073697495678984) (lf 1543577607)) (node (lf 11879620745) (lf 131952939393068) (lf 9076843028238220197958) (lf 11879620745)) (node (lf 46734412161093) (lf 8264925058224903012382) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450695248) (lf 1062934733740933134) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 11745353871) (lf 3522875) (lf 8707745986390446866446) (lf 11745353871)) (node (lf 131403384938639) (lf 918844288233209928) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 1080981569856520236) (lf 1663115) (lf 1663115)) (node (lf 16040927463) (lf 1130538757407031332) (lf 16040927463) (lf 16040927463))) (node (node (lf 84022336846697872777953286) (lf 3277173) (lf 7305739397988488773654) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 8264852997332330070040) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353741) (lf 8265096208204882935862) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735727) (lf 1130517868833275972) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8191210140077751713934) (lf 878301993364799516) (lf 7674737338654227218470) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 7895918118056491204636) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1745097) (lf 891787497707888648) (lf 1745097) (lf 1745097)) (node (lf 17114783959) (lf 5534653800828964536328) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11208417415) (lf 3326231) (lf 7231790286609372577804) (lf 11208417415)) (node (lf 3154485291) (lf 864790095440904244) (lf 9445840978799563292776) (lf 3154485291)) (node (lf 1630279) (lf 1080969474288910366) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1130511268542185492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 663565) (lf 3375433) (lf 9076473705580984451092) (lf 663565)) (node (lf 12953460911) (lf 131955086876748) (lf 12953460911) (lf 12953460911)) (node (lf 112713566560397) (lf 1080969475362652206) (lf 112713566560397) (lf 112713566560397)) (node (lf 197919140249672) (lf 1130533259983028262) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 7896026205551489900690) (lf 3441021) (lf 8560226081394077073430) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 8264925054926368129048) (lf 35737953558553) (lf 35737953558553)) (node (lf 12544308434414017740820) (lf 9371864829330008408128) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419363505) (lf 1130517868967493702) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6510092317) (lf 131952335355932) (lf 9445669811227397324848) (lf 6510092317)) (node (lf 864795044384964764) (lf 7379508363183486566428) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2056413) (lf 1153006725885853704) (lf 2056413) (lf 2056413)) (node (lf 17248985321) (lf 8781316786604770230280) (lf 17248985321) (lf 17248985321)))))) (node (node (node (node (node (lf 286725) (lf 2007225) (lf 6789077433839769534472) (lf 286725)) (node (lf 303139) (lf 774708756708950046) (lf 7305793459875714990136) (lf 303139)) (node (lf 8523358271) (lf 7084369465202851627036) (lf 8523358271) (lf 8523358271)) (node (lf 1826971) (lf 698140415009931276) (lf 1826971) (lf 1826971))) (node (node (lf 9740205143286557491204) (lf 3473693) (lf 7231862344203410636812) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 954862082686738484) (lf 15772016811) (lf 15772016811)) (node (lf 14430052551) (lf 8265060166213724373022) (lf 14430052551) (lf 14430052551)) (node (lf 1876131) (lf 1130531059751780372) (lf 1876131) (lf 1876131))) (node (node (lf 663601) (lf 3457357) (lf 9002803822876323872788) (lf 663601)) (node (lf 132504104607917) (lf 963886874261880899) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306960629957) (lf 8265096203806836424750) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145189) (lf 1153012772662198299) (lf 16175145189) (lf 16175145189))) (node (node (lf 1677910037) (lf 3383707) (lf 9445669796933746163734) (lf 1677910037)) (node (lf 1405158271937314840) (lf 7527082313574408159256) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14295916693) (lf 8265105220901695832128) (lf 14295916693) (lf 14295916693)) (node (lf 141303419347121) (lf 1130534361642156102) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1597579) (lf 14093889002892771967038) (lf 7674638242969750470664) (lf 1597579)) (node (lf 125906229502117) (lf 954870333990141982) (lf 8707908139066776682552) (lf 125906229502117)) (node (lf 17114325151) (lf 8265042150715703230492) (lf 17114325151) (lf 17114325151)) (node (lf 761885) (lf 1062934733606715404) (lf 761885) (lf 761885))) (node (node (lf 1155085) (lf 3260711) (lf 7674737324360576057356) (lf 1155085)) (node (lf 103915728511141) (lf 1008906383028650038) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874249) (lf 7084360466799689891884) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 936833944711200790) (lf 7315693637) (lf 7315693637))) (node (node (lf 83418980840616371656237060) (lf 3391835) (lf 7674737328758622568468) (lf 83418980840616371656237060)) (node (lf 29140480991253) (lf 131956429316192) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845521) (lf 8265006135112823734324) (lf 16040845521) (lf 16040845521)) (node (lf 7315497005) (lf 1098975076504469552) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268876937) (lf 878301993096364056) (lf 8560081973902582349860) (lf 10268876937)) (node (lf 12416622745) (lf 1080969473886257176) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856248672278) (lf 9371954907919625748556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880275) (lf 1098992668690514000) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074084997) (lf 141304358904001) (lf 8707745983091911983112) (lf 11074084997)) (node (lf 11879637157) (lf 864785690951942188) (lf 9445669822222513602628) (lf 11879637157)) (node (lf 1153027620096901296) (lf 1144046257217454108) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17114603743) (lf 1130494775464869902) (lf 17114603743) (lf 17114603743))) (node (node (lf 7527046286980775231620) (lf 3359031) (lf 6125057700878335901710) (lf 7527046286980775231620)) (node (lf 61026049810471) (lf 963877535526600768) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638012101) (lf 8265006130714777223212) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 1130511269615927332) (lf 1892455) (lf 1892455))) (node (node (lf 7822122132367603810436) (lf 3309929) (lf 7674584207470803320854) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 8264843990133075312664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 8265006136212335362102) (lf 53331750395977) (lf 53331750395977)) (node (lf 1648386740300103782) (lf 1130533261190987832) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 990895282651873428) (lf 1143997876691820568) (lf 8781587017975575740452) (lf 990895282651873428)) (node (lf 2056381) (lf 1080987066072563736) (lf 2056381) (lf 2056381)) (node (lf 14430150857) (lf 738675560167014408) (lf 14430150857) (lf 14430150857)) (node (lf 69826975162455) (lf 1153059509154873452) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 8707908112678497615880) (lf 4764852231)) (node (lf 12416589961) (lf 878301994572759086) (lf 9076843033735778336848) (lf 12416589961)) (node (lf 117111747322053) (lf 8264952079822667284510) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248821457) (lf 1130538755930636302) (lf 17248821457) (lf 17248821457))) (node (node (lf 5435940877) (lf 3547567) (lf 8707908115977032499214) (lf 5435940877)) (node (lf 8781505959783715618958) (lf 1008916280780783688) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 8264952088618760306734) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 1130504672680280102) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301511) (lf 3228023) (lf 7674728322658879438870) (lf 87421443301511)) (node (lf 135801968418967) (lf 7379472332187444281368) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309199059) (lf 1080987068085829686) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 1130533261996294212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253977) (lf 900805692213452828) (lf 9076843010646034153510) (lf 253977)) (node (lf 4094074909) (lf 7084324429206577840156) (lf 4094074909) (lf 4094074909)) (node (lf 1843353) (lf 1044920334828765192) (lf 1843353) (lf 1843353)) (node (lf 140204310421687) (lf 8707493781512778776584) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153056760913526968) (lf 8559964864919107715080) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 810737553727979550) (lf 9002893914660080746552) (lf 1400995)) (node (lf 4228243487) (lf 8264961085922410414108) (lf 4228243487) (lf 4228243487)) (node (lf 2056395) (lf 1130494775330652172) (lf 2056395) (lf 2056395))) (node (node (lf 10268778629) (lf 3408159) (lf 6789194529629104635916) (lf 10268778629)) (node (lf 59926672416805) (lf 1008905279020490804) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430036103) (lf 1080980469405351966) (lf 14430036103) (lf 14430036103)) (node (lf 1892515) (lf 1130534358286712852) (lf 1892515) (lf 1892515))) (node (node (lf 10134659219) (lf 3391829) (lf 7305739396888977145876) (lf 10134659219)) (node (lf 3691421747) (lf 131955623747668) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1080981569990737966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145161) (lf 882802294390292528) (lf 16175145161) (lf 16175145161))) (node (node (lf 3825410071) (lf 3506559) (lf 9445777883324803252246) (lf 3825410071)) (node (lf 12416639157) (lf 1080962876816392216) (lf 12416639157) (lf 12416639157)) (node (lf 16443416773) (lf 9371954901322555981888) (lf 16443416773) (lf 16443416773)) (node (lf 132506789224625) (lf 1107994370387132486) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1089541) (lf 9445881521099733975230) (lf 7231952413996934955016) (lf 1089541)) (node (lf 10847144912193109418018) (lf 1008893184392585246) (lf 9076861034940148318264) (lf 10847144912193109418018)) (node (lf 70922862534705) (lf 7896125283639350624284) (lf 70922862534705) (lf 70922862534705)) (node (lf 14832804045) (lf 1098955282677194764) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217805837) (lf 3391789) (lf 8781587004781436207116) (lf 42334217805837)) (node (lf 130304007577741) (lf 131954483052598) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614661) (lf 8264952087519248678956) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 1130533258909286422) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339626131) (lf 3375457) (lf 9445624759837960749076) (lf 99516339626131)) (node (lf 64325255864357) (lf 139654084190334) (lf 64325255864357) (lf 64325255864357)) (node (lf 13624729743) (lf 7822338320538517733428) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823949) (lf 1153018270220419099) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 237595) (lf 900827138058944536) (lf 7674674287159932289060) (lf 237595)) (node (lf 1515673) (lf 8265042148516679974936) (lf 1515673) (lf 1515673)) (node (lf 16577650899) (lf 9371954912317672259668) (lf 16577650899) (lf 16577650899)) (node (lf 2007157) (lf 1062977065811017832) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221601413) (lf 17248821441) (lf 9445615746041636225032) (lf 13221601413)) (node (lf 12416589991) (lf 900827139401121836) (lf 9076861041537218084932) (lf 12416589991)) (node (lf 614467) (lf 7822194193255813709854) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 882790748645785614) (lf 14967038111) (lf 14967038111))) (node (node (lf 3154370575) (lf 3522871) (lf 7305649321597894688782) (lf 3154370575)) (node (lf 91277957943850287122169870) (lf 131954281570368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399305) (lf 9371846803936382615596) (lf 14027399305) (lf 14027399305)) (node (lf 7047274535) (lf 1130517866685792292) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230220957885309060) (lf 3309933) (lf 7305658333195195957270) (lf 7822230220957885309060)) (node (lf 9002857885867424645268) (lf 6641539518842936737816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 7896107283534492270646) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735787) (lf 1153022670079524920) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080563215) (lf 878288799225069596) (lf 8707908128071660404772) (lf 2080563215)) (node (lf 2056383) (lf 6420178592157042720796) (lf 2056383) (lf 2056383)) (node (lf 1843415) (lf 792718755695558664) (lf 1843415) (lf 1843415)) (node (lf 13798732086116386258998) (lf 1130538762775740532) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 8781713103371979554824) (lf 9597689991)) (node (lf 828759099600830600) (lf 918841538044854318) (lf 9076861048134287851600) (lf 828759099600830600)) (node (lf 117111747289221) (lf 8264961087021922041886) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 1130493676355878932) (lf 942181) (lf 942181))) (node (node (lf 401423) (lf 3293509) (lf 6789077440436839301140) (lf 401423)) (node (lf 3288719405) (lf 1144024269602144328) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947140) (lf 7896026214343152943150) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 891803996086911014) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985488019) (lf 3342711) (lf 9076680872263355498518) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 8264916047727113371672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309182611) (lf 8265042170506912530496) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 1130537660042870852) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 794655) (lf 954848888547205148) (lf 9002839867066505691184) (lf 794655)) (node (lf 499741) (lf 1080958479038251036) (lf 499741) (lf 499741)) (node (lf 761931) (lf 1071941932593037320) (lf 761931) (lf 761931)) (node (lf 2023669) (lf 6493920521460625080328) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 1335429) (lf 8658002029) (lf 9445408580458776805384) (lf 1335429)) (node (lf 10773348927598900822020) (lf 819741998096760862) (lf 8560181064089500958776) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 7822284264148849655836) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 1130504670935449612) (lf 6510321749) (lf 6510321749))) (node (node (lf 1138699) (lf 3178789) (lf 7231952416195958210572) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 864791194952532022) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 1080987066475216926) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 1153059503249293332) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 9002839851673342902292) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 1008923977362178134) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 7379517383576880857140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 936845489918836784) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759285257) (lf 702645109250031640) (lf 6789149506826970382372) (lf 31337759285257)) (node (lf 12416639129) (lf 8264961083723387158552) (lf 12416639129) (lf 12416639129)) (node (lf 121510330671253) (lf 1080981571735568456) (lf 121510330671253) (lf 121510330671253)) (node (lf 8892402629997261095088) (lf 1153059506604736582) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4630585349) (lf 8658083937) (lf 8707691939896383438856) (lf 4630585349)) (node (lf 11745419399) (lf 131954482855966) (lf 8707755023276515573828) (lf 11745419399)) (node (lf 141300197744817) (lf 7896161312436369653788) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826911) (lf 1130538755796418572) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049477) (lf 3359023) (lf 9076842996352382992396) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 918839888039215168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 7379517379178834346028) (lf 14027399367) (lf 14027399367)) (node (lf 15638241445) (lf 1153059503383511062) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339658901) (lf 3162467) (lf 9076734914359372414996) (lf 99516339658901)) (node (lf 101716973740181) (lf 6346382606463792283672) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040845455) (lf 9371900851529957670964) (lf 16040845455) (lf 16040845455)) (node (lf 1080994218402152620) (lf 882806692436803640) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1269907) (lf 954870333587488792) (lf 9002893903664964468772) (lf 1269907)) (node (lf 516123) (lf 8265060162915189489688) (lf 516123) (lf 516123)) (node (lf 16577650887) (lf 698134917183275016) (lf 16577650887) (lf 16577650887)) (node (lf 7852433461) (lf 1130538761970434152) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 9002902895471056437256) (lf 7231862348606289805445)) (node (lf 15637880999) (lf 1008900885470511148) (lf 9076734941847163109446) (lf 15637880999)) (node (lf 1663171) (lf 6715398556030482104350) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 1130517865209397262) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911367) (lf 3359035) (lf 9076536752677232869390) (lf 96217938911367)) (node (lf 96218744414351) (lf 1144019866924638272) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679563) (lf 8265096202707324796972) (lf 1679563) (lf 1679563)) (node (lf 7986798663) (lf 1130533259848810532) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832447000599) (lf 3309935) (lf 9076590800270807924758) (lf 47832447000599)) (node (lf 65424767508503) (lf 7526983234382605828120) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948553) (lf 8265060179407863906358) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 1130512371275055172) (lf 16175194343) (lf 16175194343))) (node (node (lf 999886538786652302) (lf 878297595318222876) (lf 6789194543922755797030) (lf 999886538786652302)) (node (lf 1400987) (lf 7379409283991684235292) (lf 1400987) (lf 1400987)) (node (lf 1761433) (lf 882780298318929928) (lf 1761433) (lf 1761433)) (node (lf 16577880279) (lf 1153056753127964699) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10134610055) (lf 3162391) (lf 6051171644292049518604) (lf 10134610055)) (node (lf 1044936280432230536) (lf 131954482987054) (lf 9003074085033454960744) (lf 1044936280432230536)) (node (lf 8412634141899923931268) (lf 7822284265248361283614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 1130500273425743892) (lf 843843) (lf 843843))) (node (node (lf 3288440841) (lf 3260743) (lf 8559964871516177481748) (lf 3288440841)) (node (lf 11879702701) (lf 1008918477656555596) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114897932) (lf 7822284274044454305838) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621353597059760200) (lf 1044926383417786406) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118209782210711) (lf 3375485) (lf 8707754997987748134934) (lf 118209782210711)) (node (lf 1515577) (lf 7084333434206809341976) (lf 1515577) (lf 1515577)) (node (lf 12544308438262509879364) (lf 7896125303430559924288) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192074449) (lf 1153029267149291588) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6509797401) (lf 1008895937198424092) (lf 9445615768031868780592) (lf 6509797401)) (node (lf 12685058221) (lf 8264925057125391384604) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 1130537656016338952) (lf 1827037) (lf 1827037)) (node (lf 17249001657) (lf 7674512142180183867400) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 7305658325498614562824) (lf 1335431)) (node (lf 12148056197) (lf 918823944785068062) (lf 9445624779629170049080) (lf 12148056197)) (node (lf 12819292319) (lf 9371810766343270563868) (lf 12819292319) (lf 12819292319)) (node (lf 761941) (lf 936833944040112140) (lf 761941) (lf 761941))) (node (node (lf 13624254603) (lf 3309861) (lf 7674728317161321299980) (lf 13624254603)) (node (lf 97318390292645) (lf 900827140072210486) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 7084333445201925619756) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 1130500273559961622) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801155093) (lf 3473751) (lf 7674728321559367811092) (lf 46732801155093)) (node (lf 1482805) (lf 1144031961552699459) (lf 1482805) (lf 1482805)) (node (lf 14027415695) (lf 1080963978207084596) (lf 14027415695) (lf 14027415695)) (node (lf 9224444023324234301610) (lf 1062946279485440048) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715094462613) (lf 878288798956634136) (lf 8560036937906308562980) (lf 101715094462613)) (node (lf 106115288703129) (lf 7527136356769936703512) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426781003847) (lf 1080980472492359756) (lf 65426781003847) (lf 65426781003847)) (node (lf 1990771) (lf 1130533262801600592) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630683653) (lf 17249067249) (lf 9445561702846107680776) (lf 4630683653)) (node (lf 15503515783) (lf 783720904101576748) (lf 8560226106682844512324) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 8265105201110486532124) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523604055) (lf 698140415144149006) (lf 8523604055) (lf 8523604055))) (node (node (lf 774704907278172292) (lf 3375413) (lf 6789068429939049660430) (lf 774704907278172292)) (node (lf 1433647) (lf 954868679756505152) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 1080963977670213676) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 1130500274499485732) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339626117) (lf 3178857) (lf 9445831925420820168724) (lf 99516339626117)) (node (lf 134702591025317) (lf 7379400274593406222360) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978771065159822) (lf 1144046258828066868) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1080994217999302828) (lf 936849887965347896) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 85837127663780156267462668) (lf 1008913529116033048) (lf 8781541981979301953572) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 1080980469002698776) (lf 1564861) (lf 1564861)) (node (lf 135804116164759) (lf 698139315229851656) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443416757) (lf 1099008061853302892) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 8707800026287440527368) (lf 2617319431)) (node (lf 15637815461) (lf 131954482970668) (lf 9445777909713082318918) (lf 15637815461)) (node (lf 97926681115943860034904130) (lf 1080959578684112926) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321425) (lf 1130533258372415502) (lf 15101321425) (lf 15101321425))) (node (node (lf 783713206178758790) (lf 3350935) (lf 9076680867865308987406) (lf 783713206178758790)) (node (lf 7010555477762724118670) (lf 954873077803057219) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 1080987067414741036) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 1153011673150554139) (lf 16577798375) (lf 16577798375))) (node (node (lf 84023517438318590189256710) (lf 3309941) (lf 7674674279463350894614) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 1080950782188306456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898653896) (lf 1080980471015964726) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194287) (lf 1044942872669356059) (lf 16175194287) (lf 16175194287))) (node (node (lf 2080612377) (lf 864776894657355804) (lf 8560226090190170095654) (lf 2080612377)) (node (lf 4362575925) (lf 8264852999531353325596) (lf 4362575925) (lf 4362575925)) (node (lf 14295834777) (lf 891797947497889800) (lf 14295834777) (lf 14295834777)) (node (lf 17114783927) (lf 6493884492663606050824) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355901063) (lf 3490073) (lf 7674512144379207122956) (lf 13355901063)) (node (lf 11745468587) (lf 864790088998453300) (lf 9076870070726705397868) (lf 11745468587)) (node (lf 12027736550504451858498) (lf 9371810767442782191646) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892581) (lf 1130512368053829652) (lf 1892581) (lf 1892581))) (node (node (lf 5436219405) (lf 3457353) (lf 9445408587055846572052) (lf 5436219405)) (node (lf 16174686383) (lf 131955086164035) (lf 16174686383) (lf 16174686383)) (node (lf 121510062301381) (lf 9371810776238875213870) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145191) (lf 1071947981182058534) (lf 16175145191) (lf 16175145191))) (node (node (lf 7896026202252887867526) (lf 3473789) (lf 8707800033984021921814) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 1080959578281459736) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726246480931749908) (lf 7896161332227578953792) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507191877809) (lf 1044943975603830854) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 532505) (lf 131951864864796) (lf 9076843016143592292400) (lf 532505)) (node (lf 1564735) (lf 7527082315773431414812) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 1153059502443986952) (lf 1810587) (lf 1810587)) (node (lf 2105589) (lf 9002677715489687502856) (lf 2105589) (lf 2105589)))))) (node (node (node (node (node (lf 548871) (lf 2105577) (lf 7231799291609604079624) (lf 548871)) (node (lf 319523) (lf 878296495940796446) (lf 7674728341350577111096) (lf 319523)) (node (lf 4228309039) (lf 7379517370382741323804) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 738675560435449868) (lf 1728715) (lf 1728715))) (node (node (lf 10268778631) (lf 3490077) (lf 7305649320498383061004) (lf 10268778631)) (node (lf 8633859947400709554314) (lf 954870335466537012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503794375) (lf 1080976071358775326) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 1062934734143586324) (lf 1925351) (lf 1925351))) (node (node (lf 10035389090457404407816) (lf 3490125) (lf 9076590799171296296980) (lf 10035389090457404407816)) (node (lf 16174817457) (lf 1008922875703066708) (lf 16174817457) (lf 16174817457)) (node (lf 121509793800333) (lf 1080980470479093806) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908965) (lf 1153059504457252902) (lf 1908965) (lf 1908965))) (node (node (lf 13745439023113) (lf 3408255) (lf 8707908120375079010326) (lf 13745439023113)) (node (lf 106115288719541) (lf 7822230218754297856024) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704470319301) (lf 1080981571198697536) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057660081) (lf 1098987168514752539) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1335443) (lf 14093884494345342271550) (lf 8707655911099364409352) (lf 1335443)) (node (lf 8412526040113556504708) (lf 963857187447791646) (lf 9076843020541638803512) (lf 8412526040113556504708)) (node (lf 9371810785588483047582) (lf 1080973872201269276) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305045) (lf 1130533258238197772) (lf 15101305045) (lf 15101305045))) (node (node (lf 3020136461) (lf 3309863) (lf 9076689873965052117004) (lf 3020136461)) (node (lf 97318390243469) (lf 1008906378532118582) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101424440460528091144) (lf 7379508371979579588652) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315693605) (lf 1130517865746268182) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321931657363) (lf 3440987) (lf 8560181044298291658772) (lf 86321931657363)) (node (lf 64324987412517) (lf 1144037461594194016) (lf 64324987412517) (lf 64324987412517)) (node (lf 14966988943) (lf 1080969475765305396) (lf 14966988943) (lf 14966988943)) (node (lf 13429720636300764741676) (lf 1130537658700693552) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12416393365) (lf 864780748853870616) (lf 9445525689442251440164) (lf 12416393365)) (node (lf 12953526425) (lf 9371810764144247308312) (lf 12953526425) (lf 12953526425)) (node (lf 12618104419007622332438) (lf 1144046260438679628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577880243) (lf 1130537660848177232) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221568645) (lf 141304358772929) (lf 8781532959386884407304) (lf 13221568645)) (node (lf 12416508069) (lf 878307491996762156) (lf 8707908145663846449220) (lf 12416508069)) (node (lf 1597507) (lf 6420241643651337650206) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 792718756098211854) (lf 15101321375) (lf 15101321375))) (node (node (lf 918828892453707908) (lf 3408183) (lf 6493992582353198022670) (lf 918828892453707908)) (node (lf 61026049777679) (lf 1008911880586788928) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490495625) (lf 1080969475228434476) (lf 13490495625) (lf 13490495625)) (node (lf 7449944167) (lf 891802896575283236) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230220957885309074) (lf 3342697) (lf 8560027923010472411158) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 1080949682676662296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 1080969475899523126) (lf 5436448841) (lf 5436448841)) (node (lf 1648378493627318318) (lf 1130534360702631992) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 990895282651873420) (lf 1143997876692082712) (lf 9002947946860493013028) (lf 990895282651873420)) (node (lf 1564851) (lf 9371954879332323426328) (lf 1564851) (lf 1564851)) (node (lf 1761493) (lf 1130493675550572552) (lf 1761493) (lf 1761493)) (node (lf 69826975031351) (lf 1130537662861443182) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2617434119) (lf 3178761) (lf 9003056017858387312648) (lf 2617434119)) (node (lf 15637881009) (lf 864786796906020910) (lf 9445777915210640457808) (lf 15637881009)) (node (lf 125907840344261) (lf 1080962877219045406) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942032) (lf 1153059502846640142) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 122889) (lf 3178821) (lf 9076842997451894620174) (lf 122889)) (node (lf 8781505959233624260750) (lf 131954817695811) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 1080962878292787246) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 882796790993436699) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985504407) (lf 3252619) (lf 8560172038198548529174) (lf 100615985504407)) (node (lf 135801968320663) (lf 7527046284777389129752) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 9371954895824997842998) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 1071964473856475204) (lf 17114718383) (lf 17114718383))) (node (node (lf 4362330137) (lf 900827138327379996) (lf 9076861025044543668262) (lf 4362330137)) (node (lf 499765) (lf 7527046286976412385308) (lf 499765) (lf 499765)) (node (lf 1646745) (lf 1130531058946473992) (lf 1646745) (lf 1646745)) (node (lf 9372058511608756486326) (lf 9076428662987640897544) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1106053) (lf 2089211) (lf 8707538817509052563464) (lf 1106053)) (node (lf 1466531) (lf 810734798842003486) (lf 9076680890955053170744) (lf 1466531)) (node (lf 8523341871) (lf 1080963976596471836) (lf 8523341871) (lf 8523341871)) (node (lf 1663131) (lf 792718755963994124) (lf 1663131) (lf 1663131))) (node (node (lf 13490004101) (lf 3440927) (lf 7231916387398939181068) (lf 13490004101)) (node (lf 59926672416781) (lf 1008913530995081268) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 8265105202209998159902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 1130537656821645332) (lf 1990891) (lf 1990891))) (node (node (lf 14161191059) (lf 3424597) (lf 7674674278363839266836) (lf 14161191059)) (node (lf 12282405043) (lf 1144030862041055299) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 1080987067548958766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908937) (lf 1130511270421233712) (lf 1908937) (lf 1908937))) (node (node (lf 31337759301641) (lf 3539327) (lf 9076861016248450646038) (lf 31337759301641)) (node (lf 12953526455) (lf 9371756720948718764056) (lf 12953526455) (lf 12953526455)) (node (lf 14295802005) (lf 1144046259633373248) (lf 14295802005) (lf 14295802005)) (node (lf 141303419117745) (lf 1130538759688732742) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 872488965) (lf 9445881521099197104318) (lf 7305739390291907379208) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1008913529518686238) (lf 9445840952411284226104) (lf 10847144907794593103878)) (node (lf 8657575993) (lf 8265060165114212745244) (lf 8657575993) (lf 8657575993)) (node (lf 14832803997) (lf 1098963530625744908) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049483) (lf 3457325) (lf 9002947933666353479692) (lf 95118293049483)) (node (lf 130303739076749) (lf 1144014369366499382) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512069) (lf 1080962878158569516) (lf 13490512069) (lf 13490512069)) (node (lf 15906709733) (lf 1130534358420930582) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108525670547) (lf 3408225) (lf 8560226080294565445652) (lf 117108525670547)) (node (lf 64325255864341) (lf 139654083887171) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681615) (lf 8265060178308352278580) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823917) (lf 1153018272033013808) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 253979) (lf 918817891968114712) (lf 8560118002699601379364) (lf 253979)) (node (lf 499755) (lf 1080973871932833816) (lf 499755) (lf 499755)) (node (lf 14430134423) (lf 1080987070233313366) (lf 14430134423) (lf 14430134423)) (node (lf 7852679253) (lf 1130533264412213352) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 11074183301) (lf 141303419248833) (lf 7674737322161552801800) (lf 11074183301)) (node (lf 11879637129) (lf 918828892922937388) (lf 8560226107782356140102) (lf 11879637129)) (node (lf 680003) (lf 8264916051025648255006) (lf 680003) (lf 680003)) (node (lf 2089183) (lf 1130511268139532302) (lf 2089183) (lf 2089183))) (node (node (lf 96217938911371) (lf 3178809) (lf 7674584203072756809742) (lf 96217938911371)) (node (lf 97318524477583) (lf 131954280783936) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012041) (lf 7822338316140471222316) (lf 15638012041) (lf 15638012041)) (node (lf 7986864231) (lf 1044925283906158628) (lf 7986864231) (lf 7986864231))) (node (node (lf 1237015) (lf 3162479) (lf 7674593214670058078230) (lf 1237015)) (node (lf 1499191) (lf 6715326495137909162008) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 8265042165009354391606) (lf 15101206733) (lf 15101206733)) (node (lf 16175194347) (lf 1153059505665212472) (lf 16175194347) (lf 16175194347))) (node (node (lf 86441664369572064459407374) (lf 774708756574732316) (lf 8781695104366632828964) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 6641539521041959993372) (lf 1466539) (lf 1466539)) (node (lf 15101255833) (lf 1130500272620437512) (lf 15101255833) (lf 15101255833)) (node (lf 13798700558169410289718) (lf 1153055653616320539) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 9003074032256896827400) (lf 10134560903)) (node (lf 1044936280432230564) (lf 1008901984982138926) (lf 9445795929609149972560) (lf 1044936280432230564)) (node (lf 125907840311429) (lf 1080963976730689566) (lf 125907840311429) (lf 125907840311429)) (node (lf 827459) (lf 747682760227078164) (lf 827459) (lf 827459))) (node (node (lf 663567) (lf 3342661) (lf 7231799298206673846292) (lf 663567)) (node (lf 4362477615) (lf 954875276826345539) (lf 4362477615) (lf 4362477615)) (node (lf 100344237589254090412032012) (lf 8264961095818015064110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 1130512369261789222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171532435) (lf 3449251) (lf 9445615753738217619478) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 1080958478769815576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8929188018558074372242) (lf 1080973874617188416) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 1107993268392067099) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6510092319) (lf 954870333855924252) (lf 9076626843361478115376) (lf 6510092319)) (node (lf 12953559221) (lf 9371720694350722990108) (lf 12953559221) (lf 12953559221)) (node (lf 680011) (lf 1130534357481406472) (lf 680011) (lf 680011)) (node (lf 16577896633) (lf 6789068426640514777096) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1597573) (lf 1711438234930348092) (lf 7674584199774221926408) (lf 1597573)) (node (lf 12148121765) (lf 864780749256523806) (lf 8707755016679445807160) (lf 12148121765)) (node (lf 12953575583) (lf 7896071240443822080028) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 882790748511567884) (lf 6510321741) (lf 6510321741))) (node (node (lf 1006739467) (lf 3195173) (lf 7305739392490930634764) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 864791188510081078) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 9371954882630858309662) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 738675561106538518) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3359063) (lf 9076626827968315326484) (lf 1220629)) (node (lf 16308953267) (lf 131955757965398) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 7822239241346715402292) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 1130517867491098672) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825410057) (lf 878287699444989976) (lf 7231871364596804927524) (lf 3825410057)) (node (lf 1515703) (lf 1080963976328036376) (lf 1515703) (lf 1515703)) (node (lf 134704470204565) (lf 1080987069293789256) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107209818288) (lf 1044949473161969744) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 2483134469) (lf 8658083905) (lf 8781478916191355863048) (lf 2483134469)) (node (lf 15503581351) (lf 1144003926154002462) (lf 9002902928456405270596) (lf 15503581351)) (node (lf 141300197728433) (lf 8265096193911231774748) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510338135) (lf 1153006726154289164) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093893) (lf 3408175) (lf 9076861010750892507148) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 918839882200670272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614601) (lf 7822239236948668891180) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 747687708499165220) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525703317) (lf 3195235) (lf 8707908119275567382548) (lf 117108525703317)) (node (lf 99517816152213) (lf 6420169582758764707864) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065159878) (lf 8265105214304626065460) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8855504637150434525356) (lf 1130511270958104632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269899) (lf 963853888912908312) (lf 9076680879959936892964) (lf 1269899)) (node (lf 417835) (lf 1080976070956122136) (lf 417835) (lf 417835)) (node (lf 14430036119) (lf 1130480481410842632) (lf 14430036119) (lf 14430036119)) (node (lf 13724904574675183108148) (lf 1153059508886437992) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1105927) (lf 3195139) (lf 9076689871766028861448) (lf 1105927)) (node (lf 15637733513) (lf 1008900880973979692) (lf 9445669823322025230406) (lf 15637733513)) (node (lf 1728707) (lf 7084333437505344225310) (lf 1728707) (lf 1728707)) (node (lf 8657838173) (lf 1044920335231418382) (lf 8657838173) (lf 8657838173))) (node (node (lf 10671480967) (lf 3391803) (lf 9002803819577788989454) (lf 10671480967)) (node (lf 131403384971407) (lf 1144021520621748288) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 9371900847131911159852) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 1071946881670430756) (lf 7986798631) (lf 7986798631))) (node (node (lf 47830836371475) (lf 3342703) (lf 9445525681745670045718) (lf 47830836371475)) (node (lf 30239992635415) (lf 7822131139562495524888) (lf 30239992635415) (lf 30239992635415)) (node (lf 16175079633) (lf 1080976072969388086) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 936856480001851419) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 999903581552459926) (lf 878300893853155356) (lf 9076590809066900946982) (lf 999903581552459926)) (node (lf 2056363) (lf 7526983236581629083676) (lf 2056363) (lf 2056363)) (node (lf 1843413) (lf 882790748243132424) (lf 1843413) (lf 1843413)) (node (lf 16577880247) (lf 1153059509825962102) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208351879) (lf 3211543) (lf 8707502790911056789516) (lf 11208351879)) (node (lf 1044936280432214152) (lf 1144021519413788718) (lf 9076861061328427384936) (lf 1044936280432214152)) (node (lf 8412670170696942895236) (lf 7896071241543333707806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942187) (lf 1130504671472320532) (lf 942187) (lf 942187))) (node (node (lf 5435924489) (lf 3293511) (lf 8707538824106122330132) (lf 5435924489)) (node (lf 106114751783085) (lf 1008918473160097859) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082885) (lf 7896071250339426730030) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621353597059760200) (lf 1130531060959739942) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6715326495144419672198) (lf 3391869) (lf 9076689879462610255894) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 7379481339386699038744) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544200348022960848916) (lf 8265060184905422045248) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192074417) (lf 1153059506470518852) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 532509) (lf 1008892084880957468) (lf 9076689893756261417008) (lf 532509)) (node (lf 12685058205) (lf 6715425576528734748700) (lf 12685058205) (lf 12685058205)) (node (lf 1810643) (lf 1107970729612066824) (lf 1810643) (lf 1810643)) (node (lf 2023657) (lf 8559955857719852957704) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1597575) (lf 70927023792239) (lf 8707610875103090622472) (lf 1597575)) (node (lf 15369412773) (lf 918821190502998046) (lf 8560226100085774745656) (lf 15369412773)) (node (lf 17114325175) (lf 7527172387765978988572) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 1130517865075179532) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3326245) (lf 8707745985290935238668) (lf 11476787339)) (node (lf 97318390292621) (lf 918834384642531382) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 7527055302971760164908) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 1130504671606538262) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801187861) (lf 3490135) (lf 8560172037099036901396) (lf 46732801187861)) (node (lf 31339638579237) (lf 1144031966183538774) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966988999) (lf 7527136372163099492404) (lf 14966988999) (lf 14966988999)) (node (lf 1941613) (lf 1130533260654116912) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 774702703288090648) (lf 6789194542823244169252) (lf 10268893333)) (node (lf 12953526453) (lf 7822284261949826400280) (lf 12953526453) (lf 12953526453)) (node (lf 65426780905495) (lf 9371900864724097204300) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 1071971070926241872) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630814725) (lf 17249067233) (lf 7305793433487435923464) (lf 4630814725)) (node (lf 100617059360903) (lf 878297596391964716) (lf 8707800059272789360708) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 1080981568782778396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6376054815) (lf 1130485979371716622) (lf 6376054815) (lf 6376054815))) (node (node (lf 918820095354028164) (lf 3424565) (lf 6051207674188580175886) (lf 918820095354028164)) (node (lf 26941189316623) (lf 954870336271843392) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 7527136367765052981292) (lf 14027399365) (lf 14027399365)) (node (lf 16443547813) (lf 828752501791981604) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670533) (lf 3211625) (lf 6125057705276382412822) (lf 117108525670533)) (node (lf 134702591025301) (lf 7526974227183351070744) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978771065127054) (lf 7379562420672666271798) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1957999) (lf 1130517868027969592) (lf 1957999) (lf 1957999))) (node (node (lf 121506572181645) (lf 131952335323160) (lf 9076689887159191650340) (lf 121506572181645)) (node (lf 1548467) (lf 9371900836136794882072) (lf 1548467) (lf 1548467)) (node (lf 135804116066455) (lf 1130484879457419272) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 1130537662727225452) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 9002947931467330224136) (lf 4764803079)) (node (lf 12416491657) (lf 1144008871808360492) (lf 9076861042636729712710) (lf 12416491657)) (node (lf 97926681079912863791333380) (lf 9371729702649489375262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821471) (lf 1071941932995690510) (lf 17248821471) (lf 17248821471))) (node (node (lf 1006739465) (lf 3375425) (lf 9076689875064563744782) (lf 1006739465)) (node (lf 8781505959783715651750) (lf 963880277192015939) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710789) (lf 9371954890327439704108) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 1153059504323035172) (lf 15638257863) (lf 15638257863))) (node (node (lf 84023517546404981246148614) (lf 3342709) (lf 8560117995003019984918) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 9371657641756916432920) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728595) (lf 9371900852629469298742) (lf 1728595) (lf 1728595)) (node (lf 17114718443) (lf 1044942876092203076) (lf 17114718443) (lf 17114718443))) (node (node (lf 253981) (lf 864780749122306076) (lf 8707800042780114944038) (lf 253981)) (node (lf 4362575917) (lf 1080950782456741916) (lf 4362575917) (lf 4362575917)) (node (lf 1745049) (lf 1130512367248523272) (lf 1745049) (lf 1745049)) (node (lf 16577781975) (lf 6789032397843495747592) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13356032135) (lf 3375389) (lf 9002677717688710758412) (lf 13356032135)) (node (lf 11611234443) (lf 878307492533633076) (lf 9076897092324469669996) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 8265042151815214858270) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925349) (lf 936833944576983060) (lf 1925349) (lf 1925349))) (node (node (lf 401417) (lf 3375437) (lf 7674584206371291693076) (lf 401417)) (node (lf 132504104607919) (lf 131955087138892) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306155323589) (lf 1080973873409228846) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 1130534359494672422) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7896026205551489900678) (lf 3506557) (lf 8781587010278994346006) (lf 7896026205551489900678)) (node (lf 1405158271937331252) (lf 6715425574329711493144) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12544308438262509764628) (lf 8265096213702441074752) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303419347177) (lf 1130531063107223622) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 794649) (lf 131954482839580) (lf 9076861030542101807152) (lf 794649)) (node (lf 4362592311) (lf 7896017197248293535772) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 698136016963354636) (lf 1827027) (lf 1827027)) (node (lf 17248985273) (lf 9076464691784659927048) (lf 17248985273) (lf 17248985273)))))))
set_option maxRecDepth 524288 in
private def p40025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ca63ee93288e7b135429c4739804202c4955467f8e7a19fc39c53ef8c4202ac99f872505324fb64be88af92b222ba9f5c1c3021a4aaa9f4c53f0a6e028406e48b391ca22ca9f3c6cb0ded4f9649e897111e24e1a9f1c27b05994f863608226a7bf162430853dd8dce1c543b453db813202f20ecc3c3077a191c0ec53d981a200aa9ebc0ab2155090e20e842104854f569ea8ba503d62d724ccd3d7134e07ac4cc53d783ca07f450b53d583ca07f463d5345865a4d129e9c41b06d14f4633e867f0ed14a7694e82cca6274c4c1c253cf91ba251a9e6d3750df54f2e03593c98dee4f1e42a893ca3b71b2c36691da8427081401b82910425075e0d98417251e075c9e2c10d02914f0e1d18344a783026406e53bf8c9218429d0c09901814aee0d992bb0c2104be09793a0a77b212c3cc53bba7762f140f68b5ca77707940ff8c94a773082c9dbc6eb04854cf699e81f1168e077c5ae53b58bea17e429b53b38752110a9d8cd8b03fa2f129d7c20303fe2e929d6c1ff134d4eae32881d6a74b4cdc9d253a98602110246dc3bb11ca236a9d3c35d12df2624464c96f11914e969d18b4503be2d6a9d1c1e503e22f729d0c62f25092d469cf93a1040607b45a853a1a73e2d6c0f58ba2a73f07940ff81fd18f14ba621092e8a6eb4dd449e539d83e207f460d41c78362071a9cdc3a9087505360a69399840607fc0fc8b3aa72f4e5c0fe81eb03ee2cca9cbd3971676077c5a8539783ca07c45e95395813202fa9c9c1b7036202fa9c8c20d04fe00aa9c7c207271b0d4c118538b882a10ea42ac85511e24e129c4c01d0d314e1e36c9385889611fa9c1c44b00d612029c0c89b12b7254c4ad537f861e0f6a9bec05102894dee10586e70d314de608985af0add4dde3218538a6eb2154478847e9177259c45d53738dea08bc9b8d2a112794dbe25284991bbd4db67a4832b1d1d4dae0368538a6d315d49b3c97b121f25bc48753658ece037429c536388a2131c9b0c04708ed4d7e34c88110f4a18429aecc4103be32529adc4010865117e224845ea0f700dc01f907aa6b3112c23e5357912a4d564b888f0a6a70814109535183ee07c45d2534f80de024a848c0f3020203fc84850ed8322062c0cb90eca69b01b403985389cd339a46e081851b7939a60c8818b1cd11e8e40887a2a6971124350849f08bd4d2626a850e8f471e8c308534786561a8c01d8214a68b081c0338351045e4d0e1c088a112e2233a9a0c10d0289031e3298425105d030e0618011018d4a9e20e92a6a67f0fac39288188bdb06cc0eb44f58c8a4cfa278c4f10bda13d299fc80f108e1064417533d968e07945ef533b83fe4ce60fc8b46a66f07fc0fc81ed166511166c588371b6505360a68b4503ee2e8a0a6c1f103fa30620a3c14700260532221c445077a110a99ac05108e54cce04e84f901814cc64c1892ca5970bdc965532f88464c52996c6b308e14cae3518212913f114c44f5329883e20aa2c9c5b5091d161e2c385930c214c9e36386f885ab027c16a80dc90b3233c469885510b225844a193018f9e19b437b4007800e00049805325862e0f6a991c30f06d54c6e98d80dca64301440a4531f912e234298ec32f238d4c6e0108178a63325c449e52ff83624bfa98bc10d02f94c564078830a627250c988c95311a54c3e228820900a600aa986c68b0cfa11e42a684768a0b1ae42828470a61718b43085309a60e1bda4aec97310e1253e49e885d92e2253a2ddc85d12b9147e28c851f0b76184272fce611cbe1842983c897127d4c16360805308e94c0e49588ec912f25cc44b489f8b6e12d4247485f90be227a051c1b701454c0635086f725ae118297fc611078a072297ec62909aa153c28752fb843200aa97cc5230a420b8a97bc80f04861b9c3758830a5eb082c12148878c56221a979c0db05c54bc61fc81c4a5df04fc097802aa5db3c542918f10838b18bc0e252eb874e0fc4180843aa5d319440d980db03b14b860d892e0a5cf203c3278767105d4b9610586ed04854b7e1f8843e929706c496f487392a621ca461c9671295219643288c2923f25cc47448eb9296259c4754917930a245a456c9791159246e499891e90c3218448d52e3923e24cc46552e18c624b7e1f981c6a5bb23b4495889ca50f18c4943482b901e20aa96dc00700021a8422f92d98dee4b5e4748973127d4b5638a8734a5a70bec96448bf917e25bc4bd52d184fa0b7a967c86312fd4b364c18974a5970fc421d52c9874e10ea946c39d25194b1e05b81c6a58b083410783daa58709f415b52a987fe4aa2440c97911014b064708432a57f085c1fa82b0a57b03540ec52bb8226075a95cc45508ae184295bc5610b494ad605c822305714ace13e83f507b523864bb88e0a56315bc30852af87ee04d494252ad83fa07dc59e52ab838e070c1fb8148a5530c341ae52a78366059c0eb52a58d7a11da951c895254325c4450529f931e10cc471c86511c524d642a89350cf54a76412929b931622e64ac88b8916b261445a5299821a00aa94bc1b303b14a5610e827292ef25e44bb488b930a222a949c98d112724cc4494983930a260a948c3bf06d54a3e1cd928d87de10ea945c3f505654a2633d893d12e224d2943c1b10176221e1fc81c690c7218c44341c5836204dc0e2528583620712941c71d07aa1842940c4d90a6d) (ReplayFast.packedGroup 6 0x4704a2a853f2686405c038919b00de45141a891b90db2015c22591c10fee20048e491c70b3e1e7c3e788f512d14d0e29f8057001e007c8dc80890922470424b91b310161fdc40086b311aa11dc8d691c9238e43fc1a485df0b8e0654197931d1712466c2cf807b22894c760ca832f12cd14fe8e0880b0a7d21c626a86108a7f46b48dc91c10fee201c4008871202e4c7413491a28a7714ec300853ea63b470440091c7100e472c3fb91c9011212449a1931d23354d0e216806b06a64e344508971119e0dfc19794a121fd4c7612b91c091a31aa42b987b690e3471c8e591c9235a022424891c100be125ca2891b30d66235487f8195065e21c48d1896711a2466a4b3c35326864e32468c251238121c60ca842d070a2344469897312a621c4452938d233603a407a820b219e4c7484448f592a623d4241495192ce2542a53c28f0d4a13aca4054a580be061c08593f786b2167c9fb9452a8b322844b888cf28b152663a388a911ba255a46ac6b311a94c76228804d013211dc01585710b1a042498e812292bf22a43db88dd12bd51c60359470a89f191433348d58b1e513a2c4c98511aa0eea044c589011201cc80b807901ce433a5bbc419108a1102476cb5311da2dda19cc33926c646ca044d1c10b12202c044544d840e5132476c42103a502268dc88ed00de01c4044919b235a45141a884cf1a571fdca4c408980de45140448d2a91db46e480b91ad00ae23b403d919b28a2065ca2448eda35a112c02b91450fee20048e491c70daa167c1aa94170f3e23b2a51c35128a552860d2949f8086024aa4ac70f01254f9603593e528a516262c490172382525413591ad0dbe114c25e848f04ae466ca2b947b04ae466c8d6859b228a019c3fb88012392471ca4ec6d729374e343cf87cf28c622a2a4cc36f292f06345c954958b12405c8e0826b237246b43fb91c904ae466ca49c06b271a4f969f288a8a92343fc8d691c706920cbc5c14d2ba35a1fdc40085d5034a47248e3834921fe167c1978d2aa91f114423b548d8086522e0c990fea8e3514c9c6834f28e24722a44c62f038523ce474897300d623ca43ac97110e916262c491c0a90f0d4411854758a1211e2a34c451009a51d2476c8f711da1f3a19cc58f0b2251a48d9433586720cd41ed548580be5126a248084a8d7135429e45898b1251529c6c20727191626a35870f0e0209448cd820700ba521c8dc84532906123ca2b8589010a21ac49588a704621b5ca4245898b125062a2bc35306a2515c8e45487a8d609448cd805d270e23dc49588a728a60d4ca42c7f72391520e0c7947b2289520638987268e8b207c3a253aba7564f02a3fd0ff28fb042c0af547b8dbe114ca3d45898dbe114c7668ecb005a00d401891b321fe1acc258847508ee141c27d848f0b124efaa3dc4b9280151e6345868d005550e62258359282e514ca1c88f6a8ef114c357804d096251d62848474a8e7141c27d8610a8e316e40be459388a61b7425c8592a8df1b443a3546d8da24e12a35c0ff234551a635491c6a8cf017c9c254658fa61a62a31c8dd12d925ae4b989370cf523b6495896a8b7716ec4765461832243fa479c8f3270d517e21791caa8bb081c02e938d8dae4e32a2dc7150e6d4c5e224803508c106760ce9316a8b310ac1c1544f88a2513aa2bc5bf22891f4614283da8f9b1f4433987cca8ab202c8d6544f80a2513aa29c2070db208c2a28c02d006a00c487f91b30b1e1144359944f898a11daa26c2bf045d512e47b9439045d512643693e591ba23e49c351dba7ca476ca24901700da433c07691a304ca46b4a1291c700e2466c0379145001e006c1a8818d288a4fec87f88a1034a163c4b88149119e0c741c0544981ce127486780792371476e02b9449202e01cc03891daa893015c07390cf00ee01e48edd1db279246e2a23c4250ca617b2a0ed41d115151161a8832f26864feaa21c00f003e1af4a20c58d08ed50de2c78144a7cb015c8d993e5202e00d425180e7219e01dc03c807523b646e48a294370316504aa1fc2ab053e0f6aa1ec91f11e550aea1588a8a877164419f8148a7eb081c0c6835102b64fd411853e5a36601cc8dc80712336476c02b93e4a87324ac45353e5892a4f94a1bc4950ded50d600780190d3a470c35082ad2366142406054338d3a1bda2d9c5b30b5e1842a18c6f7285f4d5449e542d858208baa15c8dd11f24e129b0c45309664d82a14c071021643fc0d28092a84f094c0c691aca84b1af42c69362a54b1144952542380b6057c0018084a8431b243cf87cf0b36167c8dc845300fe1bb42478491095e506c25d91b3128a405c495805b006a21ac0c58084a83f0d649fd541d91ba251c379541b892212bc37b86a123655066019802f21110576225848102ba0d3447a54178daa167c2405415a7ce017ca09c94528230214a07c92b10d50dc63748073091d0dbe1b783c706e1503602093a0a817018404b800ca68f08149a3540980e61b942d8848ea7f7081c9fd540782fa004c0495405840e0d4c11893710df1500e34a8689280316dc24753ff8026003c0bb53fd801e05e29fdc6cd00ce08c29fcc207021606241a8823127ef057c9fac8a5069b254c43c4349869a0efc1a453f38aae4fc632186668f9319ec3e4893712e6258a973c64f0eb220a20bfc42325cd05ee0bf801b02f5)) (q (ReplayFast.packedGroup 6 0x405c004886b094646cc228849d23721244a2b91a302b6068c2db807d049a123c8cd86c510f222a446e8947100a471c34f86f290f3114403e848f0dca4714103867d0d8a3b34118822f069e0b1c0be817b219e004c32881d10a5a11d423b862d2575056e80b90ff00620424004886b093a46e4a2b91a3228a042c0c3815b0b3616d48e4944102be21e4337c953114a4feca0c415b8012405c43584a3236612440ad9443238e1a7c8ed415ba8ae468c004901710d612748dc81090922128c8d987f9239251043648451091e1bb4372919b238a081ca0f88a3115222944b988dd12a6215c4a3895710f2056c0e586f30cd619bc3a3800d057a0b1c04a80dd219d042680b800910d6128c8d98451093a46e424894550b1e014423b867d021245142db94a88213405c004886b094646cc22894550b1e124402884770d7a471c99a849d237246b47668ecb031e51d42cd85b10b6a16ac8e486c906aa1e7c3e7896112da25c446e88cf10f613541c0815f0c220c740848631029551d680b800910d6128c8d9845128aa163c248805108ee19f434d849d2372476c247545590d6124480b8009094646cc24e91b9235a114487f819528aa16dc03e848f280619f437486ed2392466c4b3931d063a471ca30c58d0f7d51568d6901721fe06544358009093a46e48a2810b28aa166c2da91c90d920d540af887910f6254c46e894312da1f3c33686f2a8ab21ac2488009202e12748dc91ad21fe065425191b3228a527422886f1091e1bb4139541b925e24364bc890ca7f3082c13953df8f461844089856ea6034f0412193aa8b2b16549ef486ba8ae468c80b800928ea21ac2cd85b50b6e47248a293f9235a510498088dd10da21eca0d544186b25062a0dc18b28454fe61aa818f26022374a5753018d924c02435d4572346405c9fc886b00ba5066126919a90d74fe4a3a9017001252e48a2886b28324724364941b28a950d610382c7045d506e03e8009033a0d3c1b0919b040e52ec118541990d651d4a5c914500fa4fe480b86e906c65184a0c486ba8ea52e48a2807d27f2068c229800910da21aca1a88dd1256466c4a388a7040e1b34118834f02fa004c37b941b0d361a7c35091c7288246caa5ec44908c152e69fc8009297a466c36694b92392507ca5dc8a911ba251c37b869f100a471aa5cd017297251d437494baa97b405ca5c94750dda52ee0c59418a9734fe4004886b1256229ca1a919b283e52b63fc91c8a86b4fe4a2b824d23454fe6a3a8453202e00248d6943523921b249fc805700ba466c376848f095e506c8d98943000e254c4698197202e01748cd805b228a015ca3a94572346016486782cf25ca0d3c1058453070603cc84493c1013205b40158049085e43fc8e5857329594fe600491ad286a4724364947527f21bb4a02919aa95b1ff48e35435a8ae468c80b943500ba016c02c919b228a433c16794b4a86b51d437493f9a7f2405c0cb9419a8ea114ca2b91a3202e00240428035283246cc2579435091d4fe6a3a845328ae468c80b800910da52b446e805700ba016c02c89472336451486786ed059e123ca5a93f8a95b51d4229945723460024436886b11ba24ac4a388a7295a01f4a5c91c90d924e34a0d919b0dda123aa5cc0090dd223d4a0d86c70d9a4714a36919aa967081c11854ad90d624ac453886d11ba251ca3a845300124514a43919b00fe1bb4a56848f27f34fe48e45487840e1b34a4354ada8ea1ba443688dd128e114c004807f091e52b4a0d5475a372405ca5988f712562514a3a80f3211152ce80b805f296551d6004945f27ce471c35091b30b1a0134a3a54b7a38e1a7c9e6546d85a252d2a30c19d28c1512e103946d058e512a23fc8a911ba23e423f54b580f6082c1b393b6a86b50d48ed547588a2002436593e728661a6ca3a91c2a9670024a58c6cb27094c064a3896d260152be436887b284552b633486faa957034c015542d840e50b2a54c07d091d4ac6314848f0036135432192b0a93b002403f9443233651148e3549b8d9a513204ec09d0c21520e35086c70de951fe8e3947b8ffa472aa2fc69f27cd515e07f9016a8ab43fc01881910109514696b93e6a7f31b24a0d53cf8e2a1cca9a1d3cf10d947063b3932e801347044058008938b22a433d88dd1275258e03e947a8b0b161430849378a62184247ac45300fa16fc247453f902a472a044c06727f100268d68009233614fc8e086df0112124422988f500e6123ca2b859b0b2651ec8e491450dae019c400949b238d23d6004919b235a14fc8e0901711ea01f48a28351031e24dc8e4805d271a22844b888cf0706201ca2f49378fee470247ad0170012466c8d691c10a7e1b7c22980890922123c2cd945711ea471c3e48593239123d640091c08f930174a4e40098a7e470436f80890922114c03f848f235a201c40085d50012095c80b4009a38214fc03f8593239251ec8a28355238e1e7c36f80890922114c24785ab0c92166c105948300b623d48e286cf0f9e00244b691b311ba235443d947e801347148e391c90f3e470422486a90f92002435791c291eb470429f82510a66468c07490ce8f93471c354844923921e7c8e591c10a7e1b7c2298ecd238a20a4367881f173227143e487110d320c5c3d540098d9e1c4c3e7896312da25cc46e893710f619ec004815e8a7f) (q (ReplayFast.packedGroup 6 0x94c8d6842b00121b2ca2a86790922025437b894312a6234c26391b3000e1f340af820b00ca433c037857308c2064c8e391c907061f1c1a7817b0ca2036c0e892f7202e2e9a3e6c6cb089650c423e4679821202540ad91b902ba01ac8cd815f049e468c0378093008221e223fc1610055057e08481a10129056e084815b0976042404a86ed08a601bca00415b821212ec8cd815f235a0024366820702b6060c2298109012a01bca2a85b7091e501c3728265069e471433c91a282bf056c0c18109012a01bca46809282b7057c2298109012a01bc0ad80950b6e00248cd86cd040e057c2298109012a01bc24786e5238a51540d0847f235a0994a0391a3069e19e6160941d045911fe0848095034251540af806f08a6123c37291c506e24724004919b0d9a081c7658ecd06ea0d4c23f90cf0a62501c454822d057a528404990ff0022010406e9089083a06ec1b58831077e0c3c0e08b3916920cbc40f947e88ff00243668063283a4e3215dc39702f508c6366820711d208c204ad145279a46b40c693cd235a04244a391450012025403480612372433c12791a30a66471436382bb28aa23c48e486f3127a250c4b8895312c2234c8e542bba28a025403491b9128e1bb408480710576114c24793cd235a0d542da91c88577451404a80692372057e25d8108812b4f348d68109128e01c48a2800902ba216422986ed0922123c2cd945511e247243648355012a46cca1291c70f3e1f3ca0c8968812b02544a38109279a21642488071008600248d6815d11e247248a283550d921bb4229848f28aa166ca14847e812b112400493cd235a04240ae88f1239245141aa86c9128e1bb4038845310b2124424785ab284e166c1058ecb21fe042c01e815f10ee21ec4b988dd10ae25b43e787cd0cf21e7c00691c7012a0aec867940b2112010401591db022a073418a8b4e8577042447891c90a66471440f947a856b0ad41e082baa8af17e429e447f88fe1bcaa13c15d128e1bb4084807108a6216424885d5091d50863ae8794a79b0424129894688ff11fc0af4947a28a251c8cd466b8cd61bca4a3c10900ce057400486cd11e247241ac93fb115322a446e894728aa1bcc0045375804202f242cd14510b204240ae88f12392515400494ad26331b24474941e90b30024084815d11e247243649455228a46b44ab919b28c6042425d807308a61bb4247859b11e247241aa80090d92515437b8859127a25c44b091cba842471c08488f123920d543fe91cb085a509c1c148f18976114c2da8370914317d42fc853886731b2c478931927cd05769e687f92392042400491b928ae12548d980470922515419c815d03061b2c379893d12e22284a0f9374a8d31ae4a3453cd82ba46b49e68491291604248d68183295252729e6c339235a05748dc947129150ce60ae8009237204248cd80710672124424a91b30212060c989c04701250ce698990ff001246e4365844b06724f32a4ec18d22894c4e8cd9313293952b6989919aa93b05740c991aca8ab0424004869f0d42471ca1291b2a387237445448f1840e112c45088f1046212041a7853f8b3605f20aec15d23720424a2a8009092a46cc2c793630d72470ca1291c7293a46b4404853ea93b0024365945509220424a4e919b034a52a48a28339283a521aa54c043269d52760849491834a010c0388092a8eb135c2895471867204240d280090d961bdc49e89711142521c8a2806f021a51c2a31c24f23450ce608480090d361a8419c544189aa144a9dbc79f0b3e0d649db415d801246e4a2b8495236612440ae9441233643fca31914502164fdca5654638212011c0d4934ea6e7081c1609372a8af51548dc542b8d9650aaa2ac0090d96112ca5b810900121b2c225942523661a849e6544182ba4c4e1298108a6031b2c9e3415da35a43fc00491b90212057424a91b3284a471c197930103424514989944523354c4e00491ad23721b2c0848009284a471c34f824f234610ac989541992a6250c37953b782be1f3ca31887aa60343fc8d68109001246e424a91b3284a471c1978349008e1244980919b288a4dd69a79144a60300248d68109237212548d99425238e1a7c365824f23464c048e487f3239610b4989d3130de54c060848009237212548d9824f234646b4a1286f10f8220342158b8110962e32958c6a12791255e9c688e9a6e21bda0aec10902ba45140d088e92366255c8dc48e982125094263949082bb46b487f91b9021223a48cd807102b9476e105824303a5405e3fe844291d30024a1c9445202e4722230c03d00121a84365844b0dea24fc4b988e908c215cc80bc7ed238d255e00488cf8d421b2c9e4447f90ea24f20aed1ad001246e4365844b02120574127919b08fe521a0aed0ff001246e437891a304de21e40ae80ed219d0576085814f1d96233c0ae82db238a0024365844b26ea4c9a0aec20b00121b2c9db93c12392072c2cf815c919f082c11d8233260121e607c90888e731944337c4d50a6d11de31887388213405c004886b0922128c24e91b323721144084805700ba016c8cd914502b71bb4a004109a02e002443584a32366114424e91b90922515c8d18ecd1d9604240ad81a70b1e014499a84770d0219f435e91c710f2166c2da85b72392451436494410f3e1f3c337896890f34ac42f4415b8212) (ReplayFast.packedGroup 6 0x5ec8e8822f0042044408986e321751c6638c9199232e01944674719a8e21c648d591a910f24d5449e93ea8e33018c38c817d069e431ca59471980c600840da81110226431ca59822f271a0d3c38c817aa347194c94b4719858e1c6443c9355127a1bdc34f86a1236a1fb48db4719857a3b248df91bd0dc61c62863c8a7254223dc49e887927d646c285fc4c706e142ee15e87199142194439e861101821c64181943f084a1da2843d32d23311bee43c93550df5421648f893f0df1420e95086fa9a570dc4248800912f234ac26380e5210e420c842908b90f21a849aa9075927a4f9a695c0e5211525e625d837091db1a84118437191da41d44bc8371280642fc129824f218e43240c6842b250523b61b88257280641d44bc837111da01c48d68253049e42ec69551958d3e1bda85dc0612176063408491aea177073485d4d2ba34234ac8d5514180724e1a695c1cd031a10ac5a9948b173523b603891ad22860194a444371a80623b41b8897920ea202c86290bf21920d446954ec78d5252f2476c3712346500c83a897904d623b48a08ec704d64654a05818d21753b1e03292c728f6467a476c26b287246648d091ab057e3b1c8a181cd031a23b28d1c26906e30dc48d1800886e3518c868940312f242fc8628371219a0994a4e50d58b1e523a1b8c06706e243548448265219142eea0c8b5292f30024a318979218a01c48d6825727bd25e6a019463217e00249d19439280a235485d810b219a09ac864818912f2526a9d1d3df21a24e8c1b886cd284a435486983590d3e50749fd54af808e52b63598474a947180433354718d9a1b648dd5075a8c651c4a0190750012528ca54c24f2345528e85f90c5219a06a4a4ed47b2191526e3fb90d4a91b0fcc942548b882e074a8a0c065228244faa44c109228d45069639140a8ff10740e9547b86a24f92a38d075280600240398371233646b40d480ef217e432486a90d1218a019c84454158622045283ac00920ea505400480ef28095056039919b01de4e8a83ad0750082500c0049463217e51c4a0a93dea8e3060c039919b235a434486281a50352509485d90c9288a434aa31c0ef0011515618a8114a8a718c40e146fb927a1be637d86690df1512e32381d4a8771ae4a2045978b2e4a92a1cc073233550563599414a853194c0ed44d789ae028aa13cec71d921842a0cc65103a941d683a8008a82f06a413754158bbe523aa05c1cd227d5026009940780de4702a02d0cd0926432aa01c06f2556004c04691c0a8034b5c9f55371a6e24faa9fbd3eb0d4200f449f891f29794fd6031949aa7df1b3411753eb8d421bd29f0c6e5091d4f7e868849921994f3649e86f2a747434424f90caa70f139c9a5537980ca4b1a9b9d2bd10f14cd635c8474a65b0194084c6cb02114cae08691c0a63b1c1c3fb88010f561a62982c5ff0c0e14e2941d283175d4bde4268442a5cf213c22152e58c8e4a5a965c62b038541d607780fb20e94b1e43c86d9057e4af647c91c3045d4aae03792a98342024a084c10927094a0e5cd91db9096110a8e5c69d0de5472632c8444a38f190c39e51c58ca2109494b51c182f205f420e91b98ca24a5a8d9c7fb088546b6376848ea34703bc08290c6a3371b7c2475145a5724f7a87fc6cd27e9433e03a9406a1131b34a02507b893a505280bc1b127d53b360d892aa9d971b349b949578d9a255a59cc6d12895261602e896692f301ac9fb497387d64fba4b8c20b25ed25b64099282812b114404a4969834e50ea3e4c3530f91258602e931c92b3114ca04495380d650e249dc44b282d24e603594a292670814995493183fe4e8a495c631258d08561028214837b06b40de445d88921172231c44908c524a61bb92a8839f06bc0e7422b840e08aa240c44b090108be103822e845b081c11648e588424af2241c44b0905233647288cc911323944444913926624c2483c93312252376499890690fb24cc43e486d91ba21b242dc92b10b523de49588f6920b256448248fd92b223f246bc97911ad214e4bc8852920325e448048d9930a2362462c9851189249e4a98968801b25c4006467b927619ea492c9390cf517ce49385f2924724a42f948d9924617ca46bc9250be50eee46c83ba90a7235c1dd400d90a6003242dc85b0019251e347873491eb06c4a4448d380fa500a454c06b28a50dc622983708487082c121489f84124f82109c6a70425221e22b937890f7203c973487980d64e1a43bc03b20f52166228933490af1054965450588a21412418c451265920be03e889e85ab01dc16a482d8362221a08ac1b502291eae40887aa850f08341434829901e20a238ec80f105919e6407882e838306c40e041c38362070a0e4c1b10391089e104822688e71144239447988a211e22b7c8130e39123e229848e8637083c18d447d88ae15ba0eac1b303a9076e0d981da83a706cc0e9447588a211d2238c45108e1118632791c082bf1ba447a40c7901e031a0aec07f25c9056e2289304812b140423a40098cf212440ad91b90896002436580950b3611f4084c8f71256251437c40958012056c8dc86cb28aa19e4248815d00d6466c04a810904a646b437b894312a6234c26391b3000e15c412791a3011e057c037842b08c243fc086814902fa0c741a7837e88c3056c8dc815d00d6466c084824f2346)))) (q (q (ReplayFast.packedGroup 6 0x42dc006922d055647fc12f826b04a6474c93b91e70d461b344ad889525424fd4874908b01fa49b2845c4cd211646fa96cc4dd270a50f422f51afa5b2117a8d2c71923cd141e24f8506913701b4954400d855647fc00691e711361b64369925f24fa14cc29090e901e249b244dc89b2349256e01b828b26a5226e44d91d30d561ab44ad489b9136098c93b51a5913649dc00691e7234a463c4ac88a3112e51c444d927726324934a1288d524fe44ec19791aea633226c93b803f042a0cb4400927ea34b226c93b82ab23fe00348f381a112c6497c03591a521d2513445188972632493413191d326e200fc89d82150086043418e832d0292164493f5371807a0cac10a5319913649dca1288d524fe44ec131832f23a646be01d8214a34b226c93b896324be133c00691e7211701ac03781a1055647fc049802d008a01048e990b705164d4c44a92a126aa22a41a790cf0b36120a4acc06706a252ca44dc2ab23fe00348f386cd1136497c25d8fc30de624f495093f512b243a40338533231e49f40d085b7058208b41a790ce9f871a8434f895ba49a509493f49598d9a4fd411790e9058246ba44dc00d23ce1b34035889b249a5094263927f0d3e507498c489b801a479c33ac06b0d9a1a8424a93c8801b095c93b800d092212ec26684c724be49b492686cb0a0f469485b88cf00ca43a48de9488812f15e4030c90f0be5003612491d3001a0caca48913a801b095c93b824923a61a8c006908b2275003612491d304ae49dc9b8924d284a49fca4b86a3040a01c47e18fc100764d1c44a889b112e256c49f86f30ce619d436386cb0f6e49f492f857112b24f8429984730b5616dc874852b231e0184308810b001a141c04b5497808e0114926937123a5522612491d2a6e31a8401f9463042a497c44b893f0df21bcc24f86c726e1521e98386f8a11701c48e9825724ee422ca505463807e1254a318214a117124425d84c724be49349f3803f211624faa38c26323a5518e44b893f27cd51462b193bea81723bc42f8214a80b09ac93b54038e322252a00c32b268e0e1698f8384a6e34dc49364097812e42da9fdd26d249a1acc04a53df8a5249b29e7c52324d94e8e02282b4a70f4c2449951bb87920ada155c2ab23754c6698c948700de463a9b8c52124f90aae155913b04d2099412d9277245a474c366932d8d464d1c8dac897127e1bca155c2ab24be01cc25d94a085570694021824f23ce0aaca50826500de09a412d922d06de463c93b91d312721a8c4518897236a126424a926d249a165c2c7927f08e60cb42808215006e42da8dac351292d0aae263924d099e49dc15590e900ca1244467508b912e0852695c6510bd90aae1349277236a4934155849f092a4cb2155d1b5249a096c8e9826924ee422c132922d049e479c1558d2b008649b489d9347112a1c648df51b584d249dc845824f23ce4dc424884b324be25e48da537184ca48b4134927700da093c98c91e6a65b46fc9365319808e4c62941c87311350aae155826924ed422e36691ba85570aac85b824f23ce1b34845926d2282247c49f91b4a117093c132825b23a6479c916806d250612dc845925ea5071a8c3668093250644ec9849346a507066c8c7806711db0d4447642ab80820aac936824f04ca096c8f391d30d9a4a0c926849f23794a0e916806d2506124498cc093030606840d29425231e44eca22927ea5071a8c366922d00da1bd449f893d1286225c38c9311268e497c89d84b30b2e024c93f818303360cb41c08351231d473e09a83f720eb18c494242ab813201b4294927d0d8e010483a825b23a6473c9268451012a1404342940d272a11cc01582ab025d473e8de8495237f148c92f51bd807e1a8c37a893f123e225c22f935309ba0a24a065075892212dc261925f249a41d438c91bb849e479a83ac6a120e946de280855ca36b096c8e991b18d461bda8d7c53324f934ae0209147216d145e3668d2a8a2314442fc8516a3571b6403582c126e546a63988794a34b1a84a289140a3434d2426a919d8bea14da8ccc2db232f1b9c97a5147a80245022c5c41d06d916162c585848117022ca548008a2870e4421d513f915e0eea869c30f06850a161428698a1a318143078538a19b0b0c3a350cb8d5e4f3a864c76d0a75431e3438732a18b105c22050bfa5d22dea85dc4172371421e272934aa107107c1ed46fb80ce521a1b8c6a12631022e1b8870f06e2022c37d849121a246748d2937921751bee04586fb06e134ae9b893f48df7124425d8d2b218a1bec8664d2ba10e34ac37d91a09a57420c9fa408b86e21244132808b1a5646748d7947b217712ec8dd4ecf8e2a1dc43b44d2b811609941b884911a564314864806706a208c434f86a121a650948654d2b81160dc46958ecf0d9612ec8cc4ecf9d9e465c350806109221bdc49e935509764e148cc4ecf80c212442598109233134ae7678d2b04ca46a435086cd09221bdc49e935510f212ec8d54d2b80c212446954ecf84ca12442598ecf0df646aa767c0611a57420ca43408b86e2022c86290d10976433424886fa92f324f438cd35510f1022e1b884910116451c89f84bb228621e49aa893d09221be2045c26506e2022c048808f092234ac4bc90bf0e323b4476791bb233a46bc0328879167251c49f288f9239e0d3c1a991c302fa) (q (ReplayFast.packedGroup 6 0x124c250902e96a72d4ca7c94cc98ff18743da881b26ce55725a9cc7f16a653e40f28b9aaabf16c429c45ad8b5a1842aaec5610af153e663f8b530bca07aca7c555b8c9e1c72aacc135069155361ef82eb2a99555e35f822685cb1f6c325871c85c30b941e482e0aaab04dc47a54b787ee52daaa9c83d0fb621eaaa8c7db08c1553e03c848ea67f185c4bf933eaa9b09ec14c554b8eb655262118678aa8f18ac95755459312208aa9fc83729f531fe5a9953f18fd550e05281c0aa7f0e9ca9c953eaa8309ec1768972aa7f17940f68d96aa7b1ed4199553b874e54e618391daa5a7105496955378756548aa9ac3f3106653b2a87c64108221f1ca87553387de0e7421f553182be46b41b55511aa2225eaa97c4110c822092a96c4db014552de09a81c087d30fa4a5b87b511122604a8d552b821e54863d2847caa1f05644139293039d513e423944e98ff2d4c0f28c7e99030e7c21f4c7f975e2d4c0f6884b16a607940ef8bad2a522cf25a9cc812a1e31c4425950f18e231fc5a98c810756548263fcc812a1e31c40ff8c7f109e07c45ea95298c564fcaa93c62727e554961f981170381548e1f9843eaa430c1c221551f85f61102a8ec41505fe1102a87c1f70406543aa8dc7250c42206aa8cc621267d5436315950caa2f135428655158e1609daa89c1170aed544648785788e571cbc3958698aa1f31fc5ea862b1902543642493f2a287104c8a154d39096534aa85c3e70f6a205aa84d4970b49541e10b831106852dde1828b76aa0b085c1a15503861e0d1aa80c6010a2553fe35c948ea9fb08e41b454fb8866238440c496f92de208aa7cc1ed1ad953de1f388bf102d53d63159284a9e7260c41254f18ace0452a77c889122953b61d5843ea9d704d41a354e9842e0d12a60c3f105ee5302a73c48b0d31539618294e3909653861d58442a9bf0c0422154dd822e0d22a6dc13b068d536603b802aa9af021c13b54398d0250e2a67c62b299d5356425844092ff25fc489865aa5cf0ea497354d3873e110aa68c41910821102a67c84f27e553360f581fd16a5532e32392a6a993104c1c9843e917f22fc19954c7879e0acaa62c1412509530e4878574a983105422054bf8c565232a5dc7c7104552e61868588a96f0f8c30d80ad2953047c0de549d837a526e4828884a92f246c4c654398d1e1cca94cc23305b94a0e315894aa29b18ac0e3501d88260e4421f5003a29a40740358069200540768a6901d00ce40228a6c05b00ba017c8a651998d5a256a25ec4bd287123a63a4832d11d143a603a9298a0e31b6411742ab80ee4662006c00d20e243a4155852925050eee1868407059a22e41dd51b18d9a46c2a44c6450e3951c60ca94489d8f15cc763543d806a41eaa16c6cd0ded50162c488ab05314fee2908512a7df128c9f551b7897e46da283c6c10a0d4f7e3269296a79f24642d0527f809a11ca86ac4af21a949de351895aa4db1b0402984788e371c6c14350e9a7be43a292fc0350109493630891d3821e11f28c7c6a30d8e4c244ad513b821a0cec0a4486d8b6e12bc8d6450780a6523a155c2ab0a0d16c62d885ab0c210aae1559277001a41c44368491094a1274251926d24be4934026850124fa056c239869b0cfa1af48e985710b1e20bc93f80332276463c19881870216048e0918214a5070404936486d90da497c9ef90e925064f3a9efc00d01ce41c2958c2c727dd49f6256809490db0034838805f24fa0aac93b86c710da0134958924ca45b061c042486da4fa0034838805f055649dc363886d270925a62c7885890db4a0c936800d20e2017c93e82ab24ee1b1c47c88f710da25149ef8085032e062c0c8922d231e44ec0868969232a49fa9efc00d20e200cc01a91d3249a4c6636084bf01294a0e006810120e147fe36393c88557003483882ab01fe47fa8d2c6b3098202522cbc0510b2d02560268094a16f241449149378a5a24da3a5c6d328591d2619691a48ce31d24338874a85570aac283c507216d479e356845ea34b1aac10a508b861e0db27e1c21511d34c7c1c04123a506048a439c10d0bd90aae133922d11d249f412891e70da60034838805d04ba474c01988731f8608bc16390e90a46497c15594489f8700348388033114e503c04282ab1f86497a155c00d20e20aac24b804d24993f0e00690710a46039c8744873a4fa0034838926d04ba099c12891d3245a479c01986d31f861244250849b249a497c02686b311aa523c4b1913b0ae2463c0ca810b06562564091887311493f0e93e825123ce1b4c006907100ba09748e9803304ce48b4474808510ce4a844ac918f0e32258c92f48e9801a065c8384507801a03cc83842ab801a41c4248849b092e4fea006d08b0556497c0398041001a48b40d484bb01250aae006922d05561b2ca0242ab801a48b4a02908b0082003491682ab23fe3f0c283801900e201b48f390e927ea228c9508897127a46fc93684cd04be474c4748495249a140423980c10b1e0a2489d803b126523a615591ff1f86141c03891e700da43a447493f48a0f422c020800d245a06a40498fc309221334263926d249a46fc28391a51279422e006922d04a6479c15591ff2116463c033826b24ee1b3412f91d3216e00dc1458933112a4a84a2690e9045e0b0493e8897127e3f0c299925f27be46fe24c86f4a117) (ReplayFast.packedGroup 6 0xadc05689cf258e06dc0d98a3d0426226446194a701c603747264a3d808e06dc0d98ec309d6327c16180dd1c81273e9638ed70d4e38a4109889d2606273c02380f51bd913060d884c0939f38a4016860f036217f428a8f6709d62f9c23180f51bda010c4a6c08d1d16046c5b340ad806e0f0c1ea82b70c1e06d40d885fd036e4c3c0278515015a3d9c7148e8b09d60a3c260c1bb17cd02b62fe860f036e06d49878515006e0f0c1ea82b7009e01140db81b5261e00b410e80ad098203d46eb44c1851e06c427586a5294e327c5f38ca9129a0b04981845f08c6047c7378dbd0496128c74140ad8e2601140db81b5261e00b470b8db50d4a02b4705824b1c42128c36395812866387449f891f210d02b616086d300ba5264117403787860f5415b860f036a0f2c2fe81b7006e13041048211261e273c015851508a628f4056828f2afa38a470b8e191c1628fc16f82c11c4229d4131870d1b6a125c53540ad8bfa183c28a83d503620f2c7128fb92b120b7c77c82c114da02b44ea4a3d87860f5415b84c1036e06d4104802b0d06089c0d883cb0366281c4e9928f03c2291a260c03707860f5415b81b50c0a0f2c0db84c1270e4b1c5278a3d05be082c01584512b1a4fecac28e2914ba519c71087891c6e19e4530881f102a38cc3f58e2eab0b06c4ac2558da58e06c44e980a91c4928f69638a3d14a2183c0da8605036e3bf4105802b2b07114c2a052c7a58e560c7125387898200dc1e183d5056e183c0da83cb0bfa06dc28a84510056082c16f8a511dfa28f4963958d1c494b1e145828f1da53bf696382c3057e3bf2963c60f0c0a17f43058e430582397a528c1b703660372260c03707860f5415b860f036a0f2c2fe81b703663c747078f211d761304148851508a200ac10582df1dc228f416384b181ba391a01bc3c307aa0adc30781b50bfa06dc01b8f1d1c1e273c75d82910982144c28a84510056082c3428ee10962084c78888950db201ac950822f0366281429480cd1c8d130675d8291036a06dc52784e909d63c5478684510056082c34284750986130413849cf9c1e3c741e183d5056e183c0da81b10bfa06dc104930f0056145478684eb14a2029c4f54855892a125c78c82631b9900de1e183d5056e183c0da83cb0bfa06dc01b938710aa0b744e78209261e00ac28a84532b1e382c6ff8e171c32018c9638495092e38841318db4ab1f0a3cac78a3c939f0f2c1e183d5056e00dc42a82dd270e183c0da85fd036e563414789cf147a00ac22885152b1f293c2758ee9057e3932ac6ce0b1bfe381c15f828d1479273e1e183d5056e4e1c147958d139e154452d49cf83620a3c4e780a9149d56361e183d5056e4e1c42a80370d0a183c30285fd0a2614e452784b127f521569c383c307aa0adc01b860f0bfa14a428985330a5206d40db958d051e293c9fd84e908a24c3c7788f790056002436c806b0d0a084c23a889509222152ac6c529036a06dc0d9958d1c0e0a3452793fb08a200acac58a5aab1b14a40da81b703660824987802b27f62bfcac5c75d01b9293e0da81b7149e294401553fba7f613a42728e16a7f738742758f58a70f0f0c1ea82b7036a06dc9c3802b1c4a0824769828b0362273c9fd80a9149d4fee712860f0bfa144c29480e31cb512c630785fd09624fec23a44b1896612c41385587ab0e14847c055878db201acac3538787860f5415b80371df2389430785fd08a2114c28a8f631f0200e436c806b270e3b4c14586ad14a24d4c27388951f364a84ac3d44d0a52396a9c3d3871f5a098cac353879df2114c7c0806b0db211447b18495270e23dc9c2538780d61b640db81b3114e4fd41178e5b057a037201bc60f036a17f40db820b0056114428a80371c4a4e1c76995898492561e07a8de8a70f06c41459586806f17f430784510a2a114cabe828d0d4e294401b8e171c3200fcac48e210d9612549c355898bfa183c2288515051a294401b8e1709ca562c70e4037851a114401b84eb09d23d64ac48f5f2b171dd452e5589851a114c2288f530d4e1b2c8da8932aafb114c22881b12afa0a3cac3ca512b0b02a44e9557d836a06c470b8e191c0e1a9412382490496384c6da8e21006a128c02f86cb0dea24fc4a2891f281e52f40428571030606540a28e00a8cf0f0c1ea82b71c4a1bc47078e290f2a519c51fce291c4a1a741e183d5056e383c0da83cb036e382c16f82c1147a0a347038209261e00ac70b84531c3201ac24a8eca947b06d40db8a3f147a00aaa33c6c70d3a06d40db820b005611442298e171c32125437a893d26aa519cabe9583851a381aa33c1b7036a4c3c70b86c70416560401584531c32125412494671b6956060db81b5261e385c0168045009e36d470084a30dea2514a079581032a091c7095581810a03a402f8dff2aff148c70c557d88a6386424a855514992f4e1018bd2aaf708cc1ca8274aaf31ca43968698814318bc05080990c220f140e3557782de05cc01555758682555aab9c28305c555c622884550a1955be20e864d02ea17b2ab6c6370c723622ab5c41d02ce074aab4c64d02d20752ab3c64d02d217b21d7c4d50a1a1af42cb948f053702dc0e4429785360ebc14b55658aa251aaab1c6390c7631f25e9c1f903da2f4aab0c1f913bd53e626a8514a0b748f482d8497249d516e3b7945aa99b))) (q (ReplayFast.packedGroup 6 0x290635c8a40975316342384b338d96017c9e44a7985b63ada53ac10301ea387251fca3f01fe068a536c0e901ea37fa382c7051b6928fe51f81a31b6a1c140d984b516a529ae30786050a6d28fe0d18db514d637740718db9147e375c6f686c70de206d40db81b3290624f49aa938526b201a42cd8dc102f20604abd80dc94d736d451f8dd7034603f46f085211bba14a446780651b7128fe6da81a3036a06dc9878a3f1b89293e2908f52948313fca2d4a3fa90e49da3a1c05f0901133e104820b04dd0cfe7868f150d7225320d1c1a31e32133c707833f147e3734252849d1e2a1d0c7884a3f808e010c7868e73092a127c78881bb25da391c04681b1036625b474d8185039a2cca4b6c1b5036616dc0bc433f83463c642678a3d005a383c30781b10bfa0cfc0238045008625b47868ebb1ce63c54287914109ce23bc42f8215268e3c240d48a3f0232023c60f4a3f811e2ea219fc33f1c1d28f635086a31e1a014c75d49cf8d921bda267c4cf03463c6401b89551e1a06dc0da89cf0056383c2298f11092a25b419f49cf806e133c4aa8f0d03463c6470789cf092a3c4429180e11c8d273e104820b04e225b60d984cd16a5255635c84bf129b13fc23a4855893e451a267cf1501f6383a0d1ce0f0c1e06d42fe81b703462534015845108a63c3478888551e2a143c273849315b6133c07b8dcc90ab06dc0da81a3129a00ac01b878108a63c442288f0d0d221abc1ea83c307960f4426587f710163ca478487350562092c42a8ee106d60d4c54e494d806e08241e183d505621a4c357870b0e6925261a98a788cf706d40db947889631a1c39d41a38346383c1ea83cb0cf61b6c37082df0962373402187468cf7068c7868449005a005400b803707a2182c4a4804f1d76081435686dd1e4220043fb880b263a3c947948f090e221e7c367874910be19ea4a4c0370dba068c3a3cf211ce63c341e18605079617f41e8860b1002201c3fb880b1e4a166479786791e523c241a38573103e0cbc69a41a3806e014c023805103461b743858f211ce63aec1e1860507960f444008f250696201c3fb83311e5e19e4794881f1a791b7600a801707a2182c38a931c834739cc6e681b30d8a1b8436f86dd1dc23c44794805d294a3a6c056859b04da068c9ff834f1152229c47b8482896306dc0d980df096102b60da83cb07a206cc0bc818103460daa02ac78109fe19fa01bc037015a383c02a8f0d008e0cfa3a1c52301be391a02ac0ad1c1e3c7401b805505223aec022833f81e6373202ac5fd0c1e116428a80ad1c1e3c74275803707860f5415b8055008a013c6e68e73067e3c240ca8b670e86087465447439ce606c45f38747023e332c66784a3092e172478c919b1e210cfe19f8e73067a32a413087471e32128c665433f9ce611642fe860b1e4a16643a140558bfa183c22c8515015a383c78e84eb006e00b41e183d5056e3aec4a4805512aa253419f8f25102a202479749559b9a3aec27586a507aa0f2c1e88213113a09dc13693030dc2117c24b84a11e223c54417859325f20db497a494d834e13ac35281b1028e15c423188ef10be084a4a4c1b117ce010c0dd8e7290eb06cc5a940ad815a03e4712470581fa3782056c3c307aa0adc01b80ad10ea03e40168db5008e01140218e17258e381c4a48e21100238047038e17078617f41e8860b1c5e0d2c2cc870492931a94499889d112e4c0c49f90871c3a148470c849527cd21d607a80ad10ea03a46ff4875820614a470e486d89d6128c22f47e5885a331a3a3c1b117ce047c08c8ccf0bba2d9a3a1c573199d1c162b98331195502b60568037005a1c143f28743051a1a9c9a988951132217446187471bda011c7b347478e861a9c14682bd07aa0f2c38987470e4e1b44436804727f64be47a9486d87aa0f2c6da8ddd01fa4be46f047e587860f5415b82bd07960b8c30785fd08b214543f2886d0e2621d46da80fd294e37844a492f910ba51bc6ee4875808a03e4703486d9bda011476b47e58d4a00b40d8828d26a6225444c889d10ba230c98187e51c5237b4275804317ce253423147e58d4a11643898747294e1c9c368957f27f51d0e3a18053008e37123a1cdd7008a3b0a382c0ad006e00b43a192c70e0a1a9c9a9889510ba0f541e582bd020603d470e8e2925f21c4c3a386d11c311d0e1ea83cb015a0b8c15e81b5036e4c3c08180f51c3a38a43a192f90e263864368805f0e8e4e1447b89548e87385c24b87428f3b148c7cf47439c2e386425085231c391c1607a8e0686c306d40d98183032a061c75f8e9706c205da056c0ad147a06dc0d980e30e0a03746dc470581ea02b651e83c307aa0adc01b80ad139e4b1c2fe86050c1e182c4b6802d1c0e36d43539353112a4a843828e0b00ba1d2a382c7131c0e1a9c0169353112e24fc44a8875040a005400b83c307a221b471086e104aa4bd470987431c2e11243f289350f3a1a6435887051c5e0d141968cae8fcb1b3c3688e330b2638623a1ce131c0e081400a801707860f4402886b31c020d0c34c832b0f3a290464d89350d9e1d0c71987e5196121b636386f50922128c24e8e171c32014443691ad02ba3804702859b069e016c0c3947c947b0f0c1ea82b7006e02b44e792c7147a06c40d98a511bfe0b0c5f081df188d28f62fe860f006e011c28a83c307aa) (q (ReplayFast.packedGroup 6 0x388415982090496085c0158ef90286114c02e81831c5f3e0424b94489c4306c40db80bc9c3b03947cd91a51ec600d40d9825104ba099c77c8ed31e86017470e8895113a4a84981938d1f82388417a93c101ce396a710c0e51f3646947b180350362030c26e91e7092e164c7c04e1d8d5a06c40db935326e20a247438049017937fe7128dff01e637a270bcdff1bd123ce47991e69bff0f541e181b1036e098c13480390566010405e40e58c1e18142a18dff0a72385c0728e25009a388425981b7036a1144039802b0d0a523c33d848f0b92024a70cc1b5036e082c03f802a9c2f150c2fe860f0a1a37fc72d80e51c4a4e4c0208e169bff38646ff4cb199624d4a6ffc5431bfe3c7470e806d1c4304046f44e1d8c1e18140db81b301ba0b4c29b4e1981ca38942a18dff1e3a384c0db81b300f20bd406e4dff9bfe0394712854307aa0f0c17482b31c27183c0d885fd036e030c05e804d0a1937fe0728e250a86183c0da85fd036e012c7098dfe9c2f03ac6f44e139c26150c30786050a720394712804b036206dc70b8f1d054e02f270bc06d020637a2709c07300f237a40758e5a9bff4c3c286939281cb039407b8de881cb039472d85430c1e17f405285130c0a01b46ff803705a60b3c7dc8ef90a6e384c7b18e170da6215270bc2691f59384e03980471c5e12cc34284749bff06dc0d9806d01b936d631283ed103134d60da81b1286d29463c0853683471a7c9e5408f8072023c70780f301c237340368e46811f03fc07c80ed1b6a01b46ff40398072023c04883c303620f2c0d981a308764e5a0d1c039011e02440d881b307524e5a047c1a301f2023a4a6c03f0d5a384c8cc408f834606cc5a9808f14a234d2047c0370072023c07e83d50796385c17182df0a46253270bc0370072023c07e83d5079614a429082dd129b095c4a64d3581da37fa4bcc1b103664e5a4a6ce171c42125470c44c38d061a1401540fd8d72011c261894c811f00e44bc808f01fa095c7cb40fd807225e41058e2f011e3d643508e1d0c1e17f428781a307aa06d41e181b704a609241588d350012256c44b893f01fa00ac2298f790983125436593ea81fb002479e83c303620f440218e7f0686130419580a917c5023e0d180fd011d384e96e845e9c0f126424f8f52811f00e44bc820b1c5e385c0d9825704a609247108e131c0e127c71b808f16a538de01f86a1093e06d40d881b70056114c70c86cb237e24fc48f8897297a08549a38571063a052c7004e3388a614da69ace1d0516002264fc11d18fd25e669a8979193e068c67180fd1c3134d664f81a301fa34d2717c1b5036e1144023802a9a6b327c0d180f11bfd25e61e183d51a6a0ac464f81a3006e03f44bc4e0b89263d7a4bcc47b0c1e18147058e0712f2388453a853692f312644bc91b09c531a4c39d4d358072183c0da8605036e0824022802b08a614e40db81b5261e183c2fe850f007234d401b4e05937a27e40ee8a2e9a6b06dc0da8209008a00ac34884530d76183c30281b301ba14dc3ae873299c70f541e581b70366037429982de993f387407c81a2975311ec5354a758d5e1c543b587348fc71f8c1b64a4f832a0cac5c1470587960f442c9896306d900e601c8704947f148c72b4711897e2ea201cca3f14ea327c1ea8a4f078600e41588711041206d40db845325f5327e1e183d500720ac452783cb0496326e16f8a5080ab00bc01a8e16807300dc0d1805501fe00e23f2c42b08623d32388c60f0c0a150201cca4f1b6a068c1ea83cb00720b7c5288c9e8073068c52780370d5e1e046da867f0e6a1c440db81b50d261a44015803904aa36d40d1824b1b8a0a2c3fd87e48073375c6f683d50796338c01c8db905c60b0c64d403989ba148c6ee86d1049637cc354803908923714102895b112a227449a93030f5e118a64dcdf307860f4412582551b8a37441a2828b065a326a671cdd71be61aa46f683d507860f2c2fe83d10c16372416f82c114a236e40318d35009e09846de8599068e338c6e84d359b9237144ad92a30e95338e2b9832f19c5333e1c683468fcb37441e183cb1bf610f43f24cb1a54608ba527c0370e2a1dbc5278cb10d5e1cd2658ca3f14eb068c71080f51bc929b60279574949f28fc0d18a4f14da03d47104a6d87860f5415887f7006e1dbc38a8605079629b4403871c94db1b6c12583d507961da429482dc949f068c51f80370e2a0f0c1ea82b1149e37943878874949f06dc0da930f04120f0c1e583d10c1614845278de50db6092c13088070fee4c746e48dd106d610f46fd8a411bed293e10483c307960f443058a4f092e3df436d824b04c2201c3fb931d1dda3ce41b5843d1f2629047c64a4f84120f0c1e583d10c163d7c36d824b04c2201c3fb931d1dd23cd41b5843d1eea3dc4520c353085a2a6251fc03707aa06d41e181b7147e29b453a8a4f261e0ac45204a4f8a4232ac251849d149d32ae6ee84951bad29d65368a3f034629d46da8de1093237742998c9e94eb29d40d14c1f983e128c2528f58983f378424f8dd694db29b4382c1a314ea1c12536ca3f0346307c24e80f51c32148c5364c1f983e068c6da8ded1b8a1b1c35191b524ed307e51f81a3036a06dc9878c1f1b6a375c24a8ddd0a46327e0718db8983f06dc0da930f0346128c07a8e1697cf016402d882f1c79) (ReplayFast.packedGroup 6 0x125c2508f111c6e1d1a671c0ff19c628f47884ce3801e00e402480ff1ce6012c75d804d1e1a00b401b80e900be390c784825519c6394a72fc2bd1c75394e7708f2119362ce47234e43947e0654a08889c9c771b649b94d359a6a125c2508f789a6b3d4c24d8f5899370f541e58c9a99c71abc38a876b0e6602e439a4a3f8d5a4dc251ec0e9036612e45a948ef801e00e4025885f901609b21b0c7810a0617342ae40e9810200dc0478361092251a469a80e9093a128c60f8a3d1ea503a61b0808f006e1244a348d351ebe125c0748f7c8f3b0824025802a86c30d8407f8f1881d3040c0748a3f1f2d0d860478081006e06c40db885f08a623bc1b0802d006a00cc0188e191c7a39e40628e3b055e21aa1b0c8ef10be397c047885f11de0d84229879d1c3201347ac8f0d147b03a42918e4c8f3b023c42f88ef06c21e7401b81b5036e338c9878e3b00123e7c78a8ef10d4628f2671cce31e1a03a47264e3b8d7249f23cec0371c7a003c9c9436191de217c047803706c2003c03c8de91ca50d86477885f1cbe0d8435088ef10be023c040879d1e2a2f9c025827097cf37a401b479d99c603a4721879d147b0174765436191de217c229808f1c32012451e80e906c239fc2918e3a947b3c5429180e71c8d0d8672f84531c32012c376807f0d4200dc0d880e90f3a2f9c363893f128a4fdc48f8897281e0d847378085018628f414485231266002272fc5330a42394e78a80e91ca538de2908f1497cf520c3ce4a3d80b22f9c729479d8c1e18142fe860b0f3a397a477c85f011e23bc745804d14790d861b0811d042928f601b81b1020603ac7868e470a663c8436393eb127e247c44b8e37147a030a745c8ef011e3a2c01b81b1036e040c05e8a3d25ba38da745c85f08a638640478081006e06c40db8e87818a0abc13848ef811e00dc08188ee9cf33b0c73c86bb055e089c19d827490bf023c07f885e9cdf13747178e3c90bf217c7884e3789ba140c2848f1526963c3251ec03705120abc4998eba91df06c40db8e3690bf017c01b81b1036e38dc01b81b1036e28f405f8de9017a13742848f1505120abc786934b1d7623bc42f8932947b1b2c0d8804b1d7639bc0268f0d147a1b2c96c4e838c1e18146f485369cdf030c1448e5b92664d5c9c24e3d8a0614247ac4e37805a00d40198f0d1d76142415780c49c5f1a8422f4e25846a0b7269acf1909463c32256c4ad09fe056a468c0511a6916ee2dd88d0926324c47cb4e21859e150270ece1d03c207bc4fc4e1d93c6078c5654e0b836206cc7054e17943627340fd8a2e9c17382c50d81f71399382e0ef81eb13c537fe0d881b317a537a62819392996306c40d989f503be28aa498ce0b1ef9130e0da81b70985239e0da81b70d221a4c015486780da4342091c60f0c0a4d3401c40e58d0e1cd201bc12301ca3e6c70b8cb11f02017c4738f63006e3b4c01f8123092206c40d98867010a24c42f0812290cf048c0728f9b09963eb46588f810d96017c47388671ec532c609180e5096a3e6a433cdff10cd00de09180e51f36132c7d68cb1008a37a4007804b006e38944738f6301be387472d4cb1824603947cd8cb11c2f13346f44cb181e632c26ffd3551c6d32c609180e51f3606c40db8e250a9a02fa473c12301ca12fc7cd412381ca3e6c473800f19623d8c43a8dff1cb601e403680751f0237a4755849d1f5a469435988d528863894a478e871f7a385c01785710216061c76986ab0662048a70bc8d5234a0f541e183d104ba098415b8347113d37fe6588f6301ca3e6c6ff80e11c4932c60d98b5311ce003c00f8cb11bd2128c24b80351f5a3e0470c807d1df23aac70b8ed3101620047a18fbd031e0d444744e1791ce01e472d825d01d23c72658c8e7001e01b40398e5b1f0212547d6826307aa0f0c0d881b701c2389405e82690565239e4738fad1962389401b8e171ec638740708e5a9c3b03947cd81b70366148c06e8f81059e1b2c24a8ef900d6387270bce211bd232c401b8e1704ca3d0c0498183036e06d4228802b04163be44738fad284a52849558fbd1d0e51147554e2191ce3eb40db81b508a2385c015820b1df21b34658803701ca3e6c02e8e211cb6148c7c0849d1c39388665880df1c4938760db81b31c39385e0db88e71f5a011c6f48cb1006e38940d98e171f021b2c24e805f01be396c70ec0dd057a0b3c9c292bd1df1385e0238de9196238940728f9b0a46037c72d47118d7a1c42658c8e71f5a03947cd81b31bfe3d8c65880411bd2128c5a94cb191ce3eb40728f9b1c2e3e042908fb90d8e114c6ff8f630d4206d40d881b7017a3864015852305123be41048e5b1da6018c163803f1961385e4738fad0366385c5a94dff809a37fa70bc0e51f36127424a8de91ec601046ffc5012725239e70b80e51f3637fc8d28f631c3a3c747108e871c5e3b4c35688e71df209547a19371112a4d540748e5b0a4614a47c08fb900be1b4471b48e787aa37fc70e83c31c423a1c71782b31da63c740728f9b00ba38f447392a10e96561c7dc4e3d81ca3e6c8d28f63006a06c471e8f81092e479c26e80c29c7b03947cd852301d2396a71bc497270938be0728f9b234a3d8c01a81b5036e0824025824b04c200ac77c8f4308a601740ca8e2e9c4338740728f9b234a3d8c01a83d5036a0f0c0d881b70092))))) (q (q (q (ReplayFast.packedGroup 6 0x36c0ed4ce3a876143a658c41d061e059c1c587dd06d932ae0ba947e9937191c4278666983f106c94c4be78ca6109438e4b3982ce10741b44a9b8eb2031a53cd29716a529d61e783bf042e0aca535c2df05c60264a6c4a3d87ea28f2528c3f50746085c51ed4c729d11f663b187d9105123ce26a854f0a2523be03b93b890cf219c29e48e780a21654a7f48758ebe1a62435c5512881219e9e080790a6d217e3ec94648ea7109432980c70e3a1d4ca3247e5884a50a23d0c04b055e089a3cec07f095e16d48d64747848617b2382c0330d4641ea33dc62d09aa5142302c06f021a066c0be41b7836a06dc3ce45d3866208522c9c06b23fd145e35186f2897346d410a436184b20d1a12ac351046103a627f8732815b37fc6584055815a015419f8073097619ec24785d50125023ea0b809280ab02b42298055006e06c404780e9092212d425c84af1bc237946eb86a104aa38640168049009636f46e285d31be61adc1b0893f29061bd46f686c90e2a4dec3d08df686c3247c44b934b0f02137414480c284ab12bc6eb84b91bca1a846e684911b921b3428b93eb1b7224f4950853300f2372436684911b9a06d40d98ded1d960b04033822d090a37041a7818082470db40ae40e990ea0154047803728d2373405680e91bca307c29180ed1b7103a6047845301d238645d4885e81d3023c00780490096466c1b085931bee37146de89631b820f0c1e88de110163744382834303120d541958b7f0a96173c68d40ad80aa00dc0d9812301d202b4047946919562d4a056c0e9024600dc0d980ad04aa00e4a348b530997381c7bc84951eb1095643380ad867e02b2074c0e900aa00dc6f2833f10d603a402a8de5024600dc307860526d606cc01c946912622d4a091c0e90c1e18142488255098e133419f81231e323df42658ef50a72183c3028e0f0a6d132e26581b7036601ac9bc8e571cbe0372265c07100da3bd49bc8e56867f003c020803882470cfc01b81b1036e23cc091433f82461244307860509964dac0d881b7017e137405e82890c1e18142fe860b03661d1c350833f284e002436591bf127a1f949e0871914f214da3a3c60f0c0a06cc7a98ec30d961a8c37a893d11ce1c649e08ee905b614da36ec06b1c750cfe01f833e89973aec786803f0995140e0358b3884ab03a402a8037036206dc0478ddd1bca140c2688255009a142474345038d9601540478491097e140c6eb45d39d8e0cc4a0545038d4200dc28181b11bd2030c02582891b8a4c243c042559bca3774365820b092200dc0da81b1036e134422886b9009a14240158479018a015c2c78289055e36f46e2803b1cb503a6387805507860f2c1e8874701d2092c400825704aa201c1a28dcd1be637146fd8dd1087a0cb42168d2681d31d1c01b86af078618141e585fd01d21c5436d86dd0ba629d44008039055e1fdc403880b0e661c7421e826d0a061da404992ab057a199c0c188ef020a472479748ef9de200247d48f3d1d4a3de47d286d5268903a6047803701d2003c74148e79eb203c472647e5801203c47204781807e1ab49a940e9807203a402088ee81d300dc01c94690e8e1abc02a88e7100e1ccc2818c9b01d23c4478a8f211dc23c34723806b09262ce2074cc9b07aa0f2c16f8039036a0f0c0db80e91dfa0104220826b0fca299c534802a8e8f00dc3b5860f0c0a2942074cddd1bc237b46eb8dc9092646aa02ac0370c1e181407480550f022a6c52880370e8e01543c080e9147a2a6c357860f0c0a29ac03b854094d7124401c88e714d52a6e24886af0e2a1dac2e9803914d71ccca3485031a6928f601b80e90f02020451e85d314ea2a6c01c4a3d8f0229ac01b874710d737a40474781811e114c3a38e1901d202040da81b70f0201e4015820910bd1e0601b84530e8e386407486df07aa18141e582dd10d61c543b587810ed2201c2c9871c90d7183c302853d006e114c3a38e1901d202040d881b719c501563a38055015b2f9c0474055815a015451e81031ef11e0600e86df08a61abc38a876b0ed21e0434c405581d221ac01780311c4a015446a8e009c4b00dc074886b006600d47128ec3098a51a2712c0370e8e2ea60d881b711e70abc05e486b8e8e00dc0478de91752023c23d80ad006e03a435786050e2a1dac399873509ba140c157886b0e7a383c0818ef111e638f2707c1b703660b6c03b80dc90d70204081886a91f3007c9c445d3803a007c35783d507961c543b586db0d321e043b485d30a5238923c0c60507960f4430587d30e3a1fec3d545d38c1e181471b8768815b00dc0568e0e899700dc0d881b7017e02f426e8289055e3aec356833f88be4b749a940ad81d21fdc26587810c1e181429b87811e22017c01b8747067e132c78a8e53015a023c0d980eb1c8e0b6c9e040ad9e521b540da81b31dc2254c74d80ad0b36174c240817711f20d3c8e188a89ca73ca40758e4700ee01d477089531d3538de06c8538899703a426580371c1f1d1c3c08f1110ea0cfe248849709360cfa671c503018a2a6e40582af04d91e063c080791c8e1d1c01b80df1c1e03ac6f48f148f03114c3a38e1901d200dc0da81b7007200ac47394771e1a1e0477083cb07a2164c4b184b91e520dcc74d835915351e0635784a11e2a1e0428187328e8f03a40078039009a012407f8f0d19c6) (q (ReplayFast.packedGroup 6 0x39e2ad3c07d0e79539e29e853b09b2539aad2caf515f200aaa84c63d0f8e37042b081552a11568e2a8873cab4306c495c863115f1567e1a186bf068d567620e836aa6a719449a9559387ee04f41a4804b03814fb603e817c8bdf240448684ef0bde15d214cc3eb05324fb440d53d3883a4f4a75fc30f1d7d3c86790959319f10a5e0558725052d566e72083c72a655666137827700e24bd2acbc27b2af956560218144ab270bbc1768cc4ab2320cc54d558f84520daaac6c70704e54bee09c92fa82ef01d40bb435b880e260c462835b0b11211620c8844ab1309ec1495587809a4f6a7acc64f0cf21d7c3b18f58ab0b2104a9950d58e7e4352ac1c417252d5606316850caaff1eec3dc8e7eaafb0fac6f993ed1d0d55ee3289564aaeb101c2078d66aab71944953551b88323ee2a85c2ed19b95406385879aa51b105c9464845908a3ee2a7ec1ab0baa06027cbc0af055a3e5c0154ef19de217b217ac27d05ea0acaa78c6f104e505960b29418a9d715ac2e054d991f24bd2a63c417087d531637387688c031804a5dc0af014552be7e09418a957121c29d54a78e6252962a88796a93315a43ea87b91ebd521e3958f3d0d31520e3e38155202551fe24a904ea8fb0c3c1b454798ca251de2f68075252d51be1fa813d016a0702a33c97528cb260c6e053ab83664eac0e954639f82074aa2dc5f50bf21502a26c4850c9214daa24c3cf056151160208092a877004406e543788fa184243ac64f0fb221d433c5429866e0f6aa0bc5471ad94ca632885ed26524a5aa08c3f5044604f41a1540b80de05f29ffc419087d4fee009817ca7ef090416f53d98602105c94753b984ee09bc03893b8a32f01c48cb53d382e253f23b2c4230ec94f2e3ee8be6a5e70be413e842125e54f263ac90d4a7133c345e35387907a3ee29c0d37902f91ede9c087b692e3194c2128970a6f30c440868342a6e70c441a2537187c2205a9b5c75926294d5e064822905c14bce3ae92f291bb22c42a388dca6a70f1c18888219f824a5a1adc35b10414d360ae82ab0a6d4d16413873f0f213cd63de813b06911d963b287611e694ca60b08fc08ea71eec10f83488e9b031c3a68752a61308741a152fb843a0d22976c3c905713ee63ac8fb8a5b304e41a144f18c9e1d6443341258f723902090c54708b613c2001c12500060482963c75d0aa21e6295ec6510eba036cab252b3841e3ce2958c75b018d4a660b48d34a3ff17d4a8051eb878e0d0a8f3c7312729472609a9504a387204c14083daa37f0fd411287bb0689237622d88dd09e146c63249564a35b075423fc16508fd294638f8a50a34720cc3ee955aa28f32540668d0e9e5302ec79450ff844a1eec1a450d5907a4ca2868c70b0f2141c60b094f09f83035c9ec4fbd8e160c0c10b826e9f73193c33c435b876e0b141ad4fad81b252aa7d4c1b506224aca7d2c2c9076e0d7a7b8c0d51ee13e7e111813906913e6e10b8272853704f414d4f9784de01c413b4f8da782003c9d04f81a3d647c440a91ec91d7194c953472791d61c9a7bec12d027a00aa232c62d08c9100e200840318b53de6abb85ec92e325c403b91a287ab0bbc6874285879e0f041ea82849ee3033c0154f6788aa560a7b1c5ed257605f27afc3130f5516ee2dd8e009eb3295452c86989ea72c8459286989e9b145425f85129e8718843128c2e9e7b13642b74f39862200aa79ac3f525664b1418986989e5f37b46bf4f298c620722709c23501aa0b82307c12d005517f62fe860f1c26144a78cd2851e32071a142d2c5050a0f6a792c40307fe31b2790c2ef05e2328278ec04b27b53c262008f089e3301240604f1587ee3c460e3928500924e82786c83d15353c261ff8cee9dfb0c4c1ed4e8b9d160d2a719c4551c653be6010817c9deb193c4144ef1829e0d72232c4650a193bb604f82869dd30bc466e4ee18ca6109498a4ed78eca1a626e6c62f1b993a1e3928e869da720f40bf44618fba1182765c54d28813b1e1fc80bb056d3b0e3ad82f90f253afe20e83da9d7722bcaa64eb78606085c53a83429bdb0fdc6f64eab8c0e1432752c21f04ed29461818a509d371a643f0824106d53a5e10f86989d170f3c15c47af8f5e25aa3f0c7d70fc21a62743c0ab05313a0e08b830b068d39fe3a787550d3139be1d28709060639ba73cc3f7250939ce2aa87989cdf024472fc21704ed396e324853c8ea31d443ab86988b2712642c94e578d9a50ca050c1b10141394e24c91fe9c9b1ab4a314e478d9646fa467c495119d338e03390fe88ef004423b41418f7a05024e7c4d519c524c631b92b68d571a7c4e745d38d56174a265c4cb1261327e1f38c9e9c830fdca754e3d87ea53a271dc05d256138de031944c9c4b0624a224dd185ea37426e4c6411b9137062058dc09b73190c6dc47d98c9e1f62479c62911e5386601f91e69753012c5d44e0f80d641c24b6c07d12d9381e30e950a9c0300f47634df387d6546a6f6c62f298937a602890d4927701a449d4de5882e4b92495c1b1125523960d988e49bc30fcc0e24d358ca234d23d0c6bb0f41132626494ae9bbb01fc8d6489f80a6227a6ebc4172acd37462118765046e4b426e6d285038e02649774ccf827e07220a0c30f0282333a6e4c4111045371611993d29b8318f4a5d4dbd8c8a107c38e4db989aa153c29e4d358842) (ReplayFast.packedGroup 6 0x1f4c7ac90c5164a109456388749f033d647c04219a38a1094063880f258a0f6c10c871aa7630eec7ac90c5276140969e582929eb3409414984250ca60eec0d8880f1eb254148e285ed07f250fc9628b251f82587e05a813303813d6614984250ca60eec4078f5928ee17b4a1f958d884a4f2c172817ca87f0fe40d88111021a50fc0e04f59a04a5414149436586ca3d62812c29307760fcca63839f06c72f9c1f994c7084a194c2f6836328ee471406381b1101e3d641ed871b287e0704172819c8777587cb1b963317ba0534149821907753f8e8488fe301f2409210cc42526520864ac65653aca603ec0808fdea15f42bc079905eaca742640799030ab1b2f9c3e983ad0ca64a9c06391c505561094994958d10e958de4fa81f7158d5636046958cac6727e40fb8acaac3f0eecb0f8292abf7008400d80dcabcf23e401280dcab830eb413a85e7011a4aaaabacc0103ee3492a82d5fb06113d66088831a87770eec22247a787420874046826c888b362c0fb8c4086371e9c18d43bbaa0a0a4c20c95331a720a4c1dd844517ce54141d3844305f6194c95391c511de10645f387d314aa2964aba8f58ab1f1f74ac7836d029e073a1ddc3bb2a0955d6994950b8e0e0234110827287770e9c22182fb05d20f9c1498c4126ba343c0d680c70ca6471413d873f254e03241dd8d64aa0b31040f88bc485270a4c6d954a987ca187ca54444597d6077c6274293852611146c581fd075a2f12a6dc5e716a547ae10b91eaa6b718c40999652a53f058caf34bdda53e07dc0f58bdca53f30640ef8c78a28f4a7c6e044458526362c0fb81fd03d631045e28c95228e3594a6d92e925e236ac1fc8b251642362c22283d51a1e238469c813528de4d4ca8248e187c20ddc70388e126b5536e9748cdd1dd2362c22283091a1e570413d962d12e6473c6d151478526362c0f58c9503fa556c5e24f798f7a536a778cc5b03be2fd245ec1592bc10c7e3268f7885270a4c1f88301088611041d3841727750a4e66e829307e60c7c1d38de125a64074a638dab1a1e451ca858d652aea325430e827b0c8222f469c94b72b36473c05287ad2b8e0a6245ec1af04f60fac3da830d2afa1624b208da3117a223445b8631039e0b2494283512c6d0c7e14983f32c664eea149c3eb26ba310420b81ad03e2029c3128bc5074e375ca9984431b5e34e417482fb1a1e103c13d8ef1035a0c7c14981bc9de3103c20b955b1aca0c343e39641118e19447784f2987f23ca2667c62f07f202d466754ed882e53b2b2ac4171a55209e2058826ac170464b055653816e070a6e2c3151b89271610389c504595946672837719dd593e1f08818917f22fcb1c564d8c5e5142b25d5d1288959262dc87e682cb3f040b2802aac8f15ac08a83d30c214d7e374935eac8b158422d8574ac870474aae4d67881210446b3564184f60f8c42950c587e64312763c7311d8d58fe18393b2ac7b1ed4645563b899a5282b1cc3e7103537161cb8dc4ac6f045c1994327802200840a44295915a214c1938294abff4b5438a95feab1f2234448885311720c2cac782c8ac6b0fccb19c4172c630ea421f55c7ab8e3372b17c65103624b14318892b09aa4aec410562d9aca0ddc69c40b9843202e2b15c233072a2ce2b14c5292881589e1cb836aac4b06842f65623875a1c2c13a56218046007406e55a9876e0c2cad482c8a347107c8d1561f88320fc49d4561d86f20d72a68c3f106025342a5cc407297102e605c82b0ac371ea42b5831aac330c5c1b554578bea515ab0bc4b7012558562b687aaa74f102c41387c702aa4e9ab09c7f30ffa1eaaa4ad49504d9584601080beac1f1ed430e811d29ed209e31e8826ac1b1e6c2948792ac17047461b5609a59e381ab03c219011a09dab02c52903a5580e1ea8d8aa5bf105c96f5601843202e415a55ff8cfa1da2964c41725914e6e180841707e24e6aafec1552bc1578e13795e304e957ee06382d32389547e20a951eabf3104c1c7843caa17542c68755f78dbe1a6289fc3bf06d90c862b0857685270cac190913f05250c7e1f1831eaaeb55d4677840b1a210c961928292abeb0c1c41993b2abd757ac60f55f3883e1f74af8c8410e3957be18395ed90964ecaaf5c3cf1b8957a6183838f23b5579e18a8dc4abcb0b4c184471b85ae1c6a442c38f08850c7e43f88850b1222bc18f55e3808a555a18fc3b7063e0a4aaf0c40b0f8e4e9c6e055df8f5a2032aeec1712a61576e20a82f708795766025804906850d861b0834a9daf1d8476b53fbaba24fec06055d78d460852aeac00f0289574e1a3804f0689574600c800f0181573e012801701794b6610e92d88dff155437f848709a157369d087fd2b65572e17e8850ab9337d440a8deaab8f1c946d155c5850602c426b54dd8f5a5372774cee91b15570e41b8cdeab83111442891f096572b2c41b8b2aab6b083410582de9f5b3eb4ada55bf8c964c52adec6bb0e6956ee11b82e0904f1f1c4134e9b861e1eec3dc8e9a8fa3204c3e855b9ab664f6aadbc17102da00aaadac2e12ae608fc0154efd90223bf2ad9c04900960d22ad8c5f909b63c6238dc09f0e350a6e31883f7053539ce3868e72ab5f525c2d055ad8ad61842984c3f7027a4c22410c65125722082ad5c2c9029e56a611483688c1f37b41fb81b10c62473c49584770c1e))) (q (ReplayFast.packedGroup 6 0xe8c3858277043a3a9413a865100aa15543ca943f09aa1cf4257966aa87f1d542aa865100aa11e4268848904864a5a709ce13084255ccb3654299c820f1c94b538ba52e4c6e1e383bd06893c561898e7e8bfb05746558ddc8b17008400980c088cf043c0a2405580aa1dec23387730b1514d626887fd24da28f21d7c209075d14c6101943e88cf01543bd87790eda119c6f6931b01863f72233c3a300aa1dec3a787550a5e1d743bc87730eda212c298853508ce17f48e7847701ba01dc13a453597a63e341fb8f15038217dc13b8ea5066e584c7ac4531874601543bd852f0ef21dcc3b680d101ae14d49c5846788ce14c413b44678a661de43b9876d09a2119c3f987fd08a256e4a2085f71ebe4fe473f538b853659ac22887fd2cd914d642583a300aa14d43bd8773271609d415592a727314e2e1d180550e361dec3b983f71e2a17ec29382ab04e94c6e297862d2b0211b49ed96289e3b114c75fc6030c1a14da714c3ef2715015602a8ded1096177c9cc452783663afa02ac0550606149a394c507054e1442293c05507461c2c72f44879efa4a121d7c20d05650b6602680be85ab185c30a8d7280ab121c02a83a505aa1e143c782d909aa14c41d785d50ffa0d24adc81390a2221aca4793b50cfa553a1d7c3f70c620ebcaac42d99096015416a878b0f1e0b641d2865101a238cc9fc966f0ffa4bec23f81aa85ab015442582d50aa2149c3c4872905b30b645e94729874a036c06880d7254e598c13a8277043a4bd4394868b2ce11ca6b31827508fe1a2c97a42d9874a5734a5b42d580aa212c24382d509aa0b643bf87290ea7473c5e9472989aa0e9432880db0a6e4a9c0ae827485b30e943ca85310e061fecaac83492b7204e4b2c42d580aa0e94425848705aa0b643fe95b3296e2f4a16cce2909620e9432880d72cde17543fe848f06924a0435d873a85ab1c2c3ca4055890e53ac26a855100aa1e143c583a305b20bf416a45318a0e59ac78e851085ab17f4afd801105aa01dc9e080dd0a2211dca4781450ea50b56139931b05a90b6626a865101b6035c719853727f2183c16a815d2ade377216ad29504e64f6c283851080ab121ca75855109aa14c41d1870b0f2a1c7c396872900aa598c13a827700ee0b5410e85072cee4ed429b91a10c064f049ed82d907ee50a473c567788a61bb46ee94990d3114c6a75855109aa194429b83a30e16598c13a82770dda087429854eb9096121c38583a327f259dc3c7827504ee0874ae080770a46149c32a80db01a217a43f9956f25ea1a2c015957729d559de385884b2cee0bf4ae083a327f2194406880d71c6659e49cc83f71efa0702b3cc0c327420fdcad89309252a14dc187815cacef0e8c385884b2cc609d413b8795043a087c258873b2b8219442989280aceb017c46755b3ab664e82b39c4b125e959c6b2e81aa97c359c45f282ef17c159c617882ed17e159be3288e332cb94c6e283966a9fc7056c23888590d7a0d22765c6b10d6a0d123a3cfe308e51c36359948e890f1c3424383030b17085c1d18276890f1c342aa8747060e1e1417e8487276a134422883a30bce1fcc3fe931b0b160fdc0e395c10132035cb36458ba6364f6c765926d08f20d24139867d028a4d0403b92f50622162cafd531b843a01441a4496f881625bc1af5091983a02a46bd44878e8e0bf43c283070e1a20f42298079090e12141d185e70ffa4c6c0ae929504e6082410f93992cda027c0688f3d084e424298dc7fd0fe60e8c187931b048a0d141fb9398a6370dac1b7841d26351d1e38685550746212c13a827700ee0874b3784d108a21d1ab37c70d074609dc10e827500ee212c22987478bce1ff4b3793988a6314c4229807701b63f043a3816d02b959beb3680d12b813a2e0298e8a95e3185c30a8af0a1231a3c34c4fe387ee04f402681c09fbb3f8c84880fb020a3f72a1bc31107a60c4ca1b566d87ee4acc1a3834504123df2b35c6310a194fe610493f8acc70824b31566982b60d225e5c0a9179538a63428e28896319f425840118022003c06e5667840607e460856658c9e3b84212815f0bd9598e105826cacc31ae42384bd78156029c5eb5083901e0c3c841565f83f23012b2ec13902523f02745c3f5009a0144745565b879e0f041a55659a91e1442b2bc48f0d1211f2b16c31102520452b10c545267d580e1768cf6abcf0fdc0d88f39a58a3ce41ed4eed891e14da347c3f703621a3c7768efcab8319545a855058c6e168277cc0191df150fe0ff89aaa877006c007814aa7ff18fc0ac81ce86c70d8c86253b1a59a206296ac30d2c8131960f58c649c8700d472150258c5e071a7c0c3f327fd3d66b1095e70d313ba634c8017044d29d6036943b01251d8635d82268527227c11386bb0a19044614981111b160eee0f58c9486cb0d941ed4177abf605da16bca2f03d62b2a149c3bb05260fcc20c96308433200413941118526109432985ed238a0eec7ac90c5018e2f9c0d8880f0432580c774876105ae0fe494392c507b60d94088946f14ea3f043418732964b0e8c3a942198526203c1dd8653018e3d6459291c5204a0aac21285ed03624ec410c94b707ee1e9c04c92c508fd08669d883ad07763d6414990250ca6031c59291c5055610942f68be703620d9410c83f92b821c1c3f592d51f0258b414983bb17ce) (q (ReplayFast.packedGroup 6 0x2e9c3e385d1174135ae5a98d7117361f1c0b48d6aa707064c73886051cc3166c9ac4e4f9a7e0e0c0c98e4f1ce139760358f8f06a634fc1c181931cfa393e2e8860499d73cec0358ee4896f3bcc0358f7a85870f4c1e6824904be0dacb3f82c30492096c12f89c51c924a8425b93f51cca0d4c72544b78c060f3472280f11de612dc53c42c388a60f4c1e6824904be0dac12d89c51c924a8440983d7102208249c182dd19d60b0c9fa82c11cc21b94b3d86991c9e1aec29092db1cba139472a42c388a6204c40882091c8a0b0c77f86e52cf61a6477586bb0a424b6c77d84e51de533ae1168ceb1c8a12dc0788ef2a7070f4c1e6824904be0dacb3f4e49a5420f341e98ee31e161bec74e938306d63cac1a9938d1152018c7898e492cff12ec2db81a1219d4e0e9aa88f110f23c4a4e2c25b04c624f44e286f91e35271649e825f04b6092413183cd07a61be47a08ef7138a3dfc035967f0f82254c1a9938d06d63aa445381a111ee4e0c2cd86051d0a3d041e283cd087610ac0c98b90acff098c124893d0df227147bf967f0dba3bdab3fc2631f6a27147bf82491dee097c7a08811101e0b047d886e328f64f947549649869e5922b3dc8131022082422886c10d31271613189c511e23ed24e2c2630492096c12f967b1ec211242298ef71e82204c40883cd07a608243e086d706a60dacb3e86990d361aec35f8faf1f661e7c4e28fb12cfe5a0615f85331cb159fe77b83530dae01cc11688a5124e1f3c2cd84bb27c127161608713138959f677b835307ae0f3437282df1f620b0425d8ceaacf7114c77b8f4110260f5c306881107b2180c1e685fb07a6082436084b326be1a647da836b0dca0d4c16f8fb1058233aab3cd433232a3efab3bc6cb0d9a3bbab38cf7f1ec2125c6f3566f8d421a7c7b64e378db238dc3c0d2a30f0159a633085b0acb30fcc0e0448380d2167c24145bb865e16eab0ac3f1060a11023b2c80f0ec9584e2f68b52ab0b1094ac255f1883257c2afec647082e17b2985c4d52615577601a86a5297957561e883cb06d1345e2b98d16ab9b4a8c49c55b980da024a9c1c6d9270556c600492232b370cc4887557f83da07e45ef4d918a9615246c85573a8b653e2aafc01b2ba9553e1f7931b087d0c7e20b831eaa630c34afe54eb8842194c8e285ed02c23dc2a73d2e917a553661bb8432a957381c3da9510a90f10440e74223844614ea9ffc39d2b353ef61d18fbc88ef06c423b529f88124ffa1cac395253d4bee1d092faa0e30fcca63412b825641c27a1c6191e8505061fb81408ba700ec2e943198632585219cc06b067129aeada8a6aa87f1924aaf531d8e024c729dbc06b276d50a603e9530a8430fdc7be92b306954e2e9c589cd03ea26729c5c1e303d2265a9a0c40f14154c162db85fc9e6b1a0c348873a9d4b0fac40b4e5b877a0db2649cc691b8231f23dece3300551dce2f385d5091d0cde1d28f34826318e431d863719250156098884b2b820cdc3bd80550f1e212ca2b8131255e2f4a19bc3371cb61de43b9876d0f7a0fdc09a87fd10120d1c18783132c463a94a104f158b1a0d1a72dc131109657042ea88090ffa212c09880551cb60c3c7208bd29cb72f4c95781351c82516c0d5831100fa06023f8c6030c1a14f23dec13110962f4a2fec07d091d14d600c800f017912263768698866f04c442595c0844b141c13942239cb6123a098c0550ca204c41fa87f10eda1de43ae87550e9e1dec1d78223066e20243fe87f30bbe171c51e85fd044a4c1429c8f5f08aa1a6219bc2230fe21dec09883f50eda0ebc3bc87730ca2015432a8809066e1cf498285391fc611543fe87f319563d7c73f43378ef60fd43b683af08a655fc51e8f15044a1ef473f94990bd1088e2ed87f10ef61de43b9876d0262194402a88090ffa1fcc2f382230e7a14d2111ca3d044608941fa83af08a6122478a8e7f066e58540a2802b272202bc15b4f1587ea0ebc51e8347044a3c523dec19f283117f62fe938b0f7a0d1c1e38311287d253e4a786f29ecf40b424a902e9d2f482424b92148fe304c418183a30262015432887f11cbd32ae3dd8caa8fe33d9c1fa87890dfa1c0c3f887fb0efe14f41d786071ebe0a02745ce8b08e532ae11286c285031a6414094868f7b0c3c20e95dd28f904c6328805519563a5ca1487730ef21d543a7877b0f7a171c40487f329561cf445093051ebe4d040988ea511f152ae2e3865127c201f40ea54299d2e32ac32880552aca1ef42e38807101252ac2a0853b28521e3c098941900f609d2a55c809100e32ac2e387bd00aa1944ab28e971bba4e2ca14853d0f1e09d2a1fd3ed03a550a630385f926814e2e098807d28314d06b348598a35b19f42474e978bb632aa098c13b02624704a0c4cab8ca2015465587830eda14f4ab284d910121ff439d86bb271532ae32880550caa0e8c655877b0f161e3c29e86071d2e1fcc3fe8f5f25d2194429e84db0a763d9c2fe93f904e64a5410f94e7235a17a274bc6510a7a13643038f6729561fcc3fe8f5f2682082474b53418ca24e2a655c3a30ca201543858277043a32ac3fe929728320f1c1de8347033e4d02709c725215532ae1d1870b04ee087475282750ca2015432a83f70ffa50a4a1f85e9293232aca1087791ece384c2fe85410aa256c2a10c79528421d543a794d8a87f) (ReplayFast.packedGroup 6 0x400c115825d0d8a21e477b8dcb1d323bbc781849d0dc63bfc675940f128a46543f68f0099d7063c24e80f3010a383401a8031054e3bac7388a6d1e021a7c72993191de521e63628065200608ac12e88790dc63ed46fc8eb31f1e127437d818f114e4a84a07893d148303cc04291951c6a00c47e682a714da3a4243cc065200608ac12e83d3079a0da4377887906a2370c7548ea3093a4c045204ce9a6aa52c25eec1950b1e39aa044c49100ca379c6e18495011237646df858f0a0d21e636294b3254224f412e887900ca3dfc7c293271bbe4dbc2518f7b1eaa014c4aa87f30fda3e0c551cf95102a3e2243cc6c529664a8449e88a7281e2294988867d04ba0194520887906062a8c5ee8de7098212643798dd91bc61a7402989551bd52f76032818f093a0e04b38831d113d2a8e03286f91bce063c1c08085063a00b41134a419b863aa4757849d264d21e643c849128f521e64078d69078a0f346a887f310f220dc21f8d4690f33edc24e8dfc8457019413a870104551f267bb84971bf908ae10483d3079a0da403282750d6a1fdc4098811078a180c304967b0d32114c2e08801100e1c3c21e822b058610b43e48f3b1e2629047ca47c990f2125c7508f371eda167c3e448799ba6370c1a9859f154510b66fc8f8f092e3dca16fc35306b23a7a161cdcb1dde125c775422b8c06182422985c107a60f341b4880f153a2b8457687c71e963c0c085c3511d650196124825b04be019411582c30216124447888792cf6141ca12858f05be3cec7778ce91d450b7e47888790b1e509424c82df078a0f4c1a386e32cee0f343f985df087a1bcc49e92a1085a3c2c7728f4719d61d2a216cbdd1dc63a647388f011e0e0624197842d17012f7603589391d3a1d2c7574879acee21e424a8ea11dd63cdc37d92a1127a1fb44a0d66f0de521e6b3b894082170b0c11580650922097c12d824910f259dc0858bdd12833cec7778ea31eaa250437d4d6b8cca10ec4284bdd892a2f72678cf8f092a3dca085c6030c12170402283c507a61b042838475284a15c42c78347044e3ca40858c0b9e963c0c759895f9d2238947e6410b878a0f4c1a39677079a0da43d88ee51d3e3cec73b8f4906b2167c08593b71a32046460547b1acee1ec474c8eef1ce23c041aa859f065e34623d8c3530f623ac47358ea30d3e0cbc3cf895f11511ec637d88a5124e1ec42cf8ce99f12389473e47b186a6022468c87cf0f623a3a5eecea11dd63cdc78786fb06a20634a2c49c58d8237a243cc07305860194248825f04b6011430183cd012617b443c4941a5421a849e64879879a01cc1e2843b0bf61244a5092850bca18165e98bdc896f14847ad42c385860192179c2f30932127c7aa42f39ef612547ad42df8d3a1a7cb378fa701fa3efa115c06504560b0e2488045255508ae13182491dee08ac7bf825b04be3d04754893906a222949888f1b1e8210ac0c683828457096c1318f1b04923bdc12f82c304563bdc7a08ea906a20f4c1e6836907ae12dc29982df05e512de77b8f411d520d441e983cd06d20f5c30242c384c6092477b825f1e820194248825b07ae0f341e9815f1f6a0dac1a982c3096e181616e82f39e363d041e283cd05e512de161826304923bdc12f8f4100ca12440af8fb506a60f4c1e6836b04b63c6c1eb83c50a660b7c179c43b085633a2161c25b04c63c6c1248ef704570b04161406584be096c1248263079a0f4c4e292a100ca3d0477b8f1b04563aa41798f7f11e212ec7da836b2cfa4c12179c06504c6271412487191ded08ae033893906a21d2c7bf822b05875a047d84065938a4d54950825f04b60924724806505864fd436682f31d3e38fc25b8eb306a622a41168ea3058214cc75744b791e221e475142f38d9a2564a0f8f4b11e221e479d42c3849201944e293551d320b0cb3b8eef00d24e12161c0650c060f3425d961280cb092437c893f123e019436286cd058659da032c24904b6097c4e28e4925422044407806505e64fd4a59834f096e181445dc6e90b7e1f9a302d35525421d2ca59834f1022203c2dc87e70dc621e47c244b7938a4a843a5825f096e392c7a385330e323cea25bc9c525421d2c9aa938d1cca3f2429988791f1d0bce0328249138a4d5417993851ddd0bce022806f09764aa2161c3d3079a092412f88f106d6114c4098811041259ec34c8eeb0d7e3c047008e710b6e1812032c2c311e20b0c000824904b6097c4e28e490df224fc48f92a100ca01ac72782f311760b047c286e32cf63d542948e2f096e137484391411f06386c157940c917701ac67583c5079a08b41a7843b085633c40c98e7d0b721812179c3d710220f3440782bd05be08b4371964880cb092412f8ceb0586000412d89c51c921be44a088bb127e247c9aa804507ae0f341048eef00ca39146b582bd05be1b8cb3d8eeb1c5e137421582f301f20a24a068e0c9ad739747778ceb00de0f141e6843b085635ac049842b1ad60194722806f270657ec7308178a70710ac0328e4502da3f0429885e1159539767778ceb078a0f3421d842b270635ac5cd81051de615545d24d6b879a02445a98ab3265133c6678809116e90b0e124825b04be271472486f912864c449aa82c31ad5393e9fa806b1ca135ae67583d3079a0dac1e2880f087610ac72e8eef1e06393c9c18d6b0122)))) (q (q (ReplayFast.packedGroup 6 0x12042c981a31f99164e36088110b1a1efc1a08e91096f00c40ca94130df1120624e949284bb08ac03286f104ea04246e5806b04ba163428384910fda42246fc425dacf61b040298065078a0f4c6fa869f04ba141c23a858f1b7e0d84197889f06060a9c7948db70376300a12ec06b092212fc4ab8de31bf2164c3718dee84571b0422880650de209d408488130c1a0f6430183cd0bf60f4c104822b1b96377c9af836b1bf20d4c03283c507a627142578dbf0a0e16346fa8361065e227c1818d1c845759ec03286f104ea09741158f830552095425887870a123dec07b8e1a8457097408480650de209d430186c1041211442fd88130c1a0f649af83c507a6271425785070b1a0d8444f82a91df608ac006425d80ca1bc413a86c100a61144409860d07b20f1430185fb101e0f4c104871f04ba4d7c4e284af0a0e11d42c68361113e0c0c18082a711e610b6428880c84bb1a74084967b0d8a3bbc12e8f8f0fda1fcc551425da83a5172115ce8912c23efa084c0651ba63b941158f372cf6042479d86df04ea59ec3728f470dbe3d0412e893d254238ec72583c507a6271425785070a46163479f8347113e03dc1538e1484bb59ec36f8f410d8a1be42528f3f095a10b2084c22b1e6e59ec08487011e8104260328dd31dca017424e810884573b941158f3b04ba3d040328dd300ba233a12ec0651ba608ac79d84971dca097478584810db612da240cf0b1dca120425bd1ab1e8d12063858813101e1da415e86dc8457204c408820908a608ac7a086b52bed08ae7728209011201946e9805d04563d2c36b84530de2128c13a84810dca3d1c9f5893d254238ec72581010a463cfa240c6a10dae01946e980350892017410388131022203c10486990d761afc7a28f4927de1e7c49f893d12d6247c9508713210e08bc7a38f3f057a1df43b4422b88a6204c306881107b2180c2fd880f02be16fc374935f09221f9c34d8707069e08c47a0408980ca20441e6880f07a60da4115825d0112374c7728f411d3e1b3425b8f4b0f6221b479b93eb09020b0c79d44818d9a017449e894525424d54a0788a9090205541a6486d80ca374c12e8f410f620174409860d07b2180c2fd820908a21b049af8f3b260201946e9825d1e821ec443687ed1e9121b636691948f63128c24e8f371e761ba4b3d44b780ca02246e98ee500ba3a7c115825d1e820f141e9941f114e4a84a07893d096e1ec424884a3093a3cdc79d89c5113e3c5428347b18d563d245368e77006248b225bc22b04ba02247a08ee51d3e507c950893d0d9a0aa4216d1cb1e890e06017869d10d90226115825d00ca204c408820901121f0421683811dee3aa402e945d031e228c453940f0f623d842248035010a59c425084531f32261418e895f1482086c25b869894831b5c1039557044e3ecc34d86bb0f3e3ebc4b587130a423ec24afc04b1c46037c43cc5231cb11ec612e8ef7031e1f04b3d84b7113e0c744c244b784ba0a9c71180df01ee39647cc85230a521bba1c0c22b011210b41e983cd06d212dc1c082550f623a6477d8355031e1a744af8b970922128c77585df0a0d1ec61c082550d9210b402e945d114e4a84a07893d23963ab40c78985063a1ec41a68f648f63095444f82a701e6389a1c0c6c9085a0c0c1c086f90de6124425284a3093a19b434e87b106a6517445289270f96207c43c8f5b0f1e3dda43cc507113e0c744c2818f17b91ec67798eeb1dde12b477d4381927a250c4a292a12622503ca2e8e9900b60d540c78381069a0c7444f8eea896f0224364822b085a1f0412e83d3079a0da425b83030f623a6477f805b031e1df43bd87711de63bec252869d0dea20344a28a6d281e39c401880848f6312dc364805d28ba42249508491094a128c24e893d0de61a6c3d8831d130a063c757877d1d4d1ec6409881104121ec444f8ee90dca3da225bc255096e1a7475688791df512de36486f3127a4a844af84a528ba12dc77f495f92be01744ab495f9d320d540c78d510bce2e5a25bc4a3093a12dc77742559026095243cc05d271a4a8449e88a7281e1b240c78985063a21e44ab808501e650cc34d802d044e0aa41538e2690f3063c4c2831d00ba4e34453940f069a1244252849d0f6212dc7b48507138a16347468e251f8d12de372967b096d1ec63e086030c1217047aa85070ae2163c2c687b0885b09740328de71b96370ca0f92a1127a019c366806521121bcc24886a10d3e37646fa858d0a0d095615495bc811308ac12e83d3079a0da40328811101e022412a82c31bf10956408880f04aa3c0c161c6e90585095602e82550d8a1ba47da8eb30df6063c45392a1281e24f41a68f7314821244283858f0b1a257a1a6c4a324bd095602e84531026204440782092cf61a6434d834d085a0b0c12a8eb2885b2044407842c869b2044407834d085b0b0c7da434d9022203c2518f73058716d43f34089845609741e983cd06d20194408880f10f259ec1a6842d058659c43f396770b360224476c49d09463d52044c0650112377a1a6d0031ad20d346f38dcb11da37621a6cd69069a33aa6b4c811101e3aa47598ea31d4259dc3f3859b090250bc260434d86a2063c1a689390df63dfa1a6c811101e2294453834d281e508c042859b006a1f9c7b94ceb9dee3a647778eeb031e1a84a1e487980ca) (q (ReplayFast.packedGroup 6 0x3764218967b095e056c44f80531ade1b948d4422d80ba019401782591b9e022406f893d25424fd46dd885d092214cc6f782c10e96019c6e1815f1bf220246fe881f0ce108ae24a8e00820308b445482c106c2377a06fc05d00ca00bc04486cd0de61a7c4028df480bb022406f8101093a0174a15421d8d42128c98b410181be4a8449e80890d9a00bc12c880502021bcc34e869f1e4e3e247df80f5095e51a4718410989463d6a080c02f100a037c950893d01121b344a040e9855e1cea06fc05d011200bc12c80e9094a128c24e83a301be3c3c0298f1681bf4fd43a580df00a63d542908f6880a7014c44f40df9f423dec2998e5480a7014c1eb83c501bd03a60178259011203a407f86cd00ba3c3c01a86a102023c9c37b86a1127e251448f940f262e38041a685711cea060c027833b029204340c58e9c82031a84408833d0d7e1efc2b894bd25ae50b2074c089005e0964b3d80e90202042437293271e4504260808f1328be3c9c3608811067a5182080c10902023c5a084c93d021203cc70841098d8249f438c8f1281d301743a580e90212040c7d0410981121be4044805d01d24c04b3d86e502063dea074c05d0e9602249fa967b01d224f407a81090dca08742948e50843b022402e930101d104263608e2b24fa1c647c240e980ba1d2cb3d8053011200bc1308e5701d21b8c4aa8fba81d3395c02e874b27ea59ec3608813043a1b94084800d0ede03a210ed67b0dde12b47dd41098d5659ec02986ef261a14a42c68e6281bf4c644aa82b681130194017825904c2379c018c0ff1e3500be03283cd07a60224084802f070208ac13a8ef700620dac7da80df1efe0874029842d06820954742442d901e0c0c18084af0a0e16342eb842c843b00c47da83530c1a17ec7b0821d06060aa41538faf0a2a388c2758d56843b01f47da881106823a144b082551f66004c10e82210f7e177c2e3817c868304342db819f27d909560ca8961130a3ecc18e955681bf0424017822b1dee0e04044806504ea00c47da945d114e503c02e847b01be3d84b38803508f1037e115802f07020224084806504ea3bdc018847b2cf61bbc12a82a71c4603dc06f8f990a52396212acfb5113e0c740cb89848063204c1a084b71ec200c47d782a904aa1cec28487871c4603dc7cc4031896e3d8401884910a0e16342404031896e3d84b3d86e31f62180c1a082090bf6204c30683d908a24d7c7bf805d0a063a1401894708a07140c72c8075021a4c3c04c80f31c4512de3f684590682204c30683c50c0617ec1e9820909023ebc15482550ee21cec3c38f990a1e03ac02587a11cb20d1c03a8099021a1ef2240cfb30fe620547db4479832e02121a0c05d00ca2044407867d0d761afc11086c1043e3ebc7d98f6108f23dfcb3886d906825924a5944799ec23ecc02e8811101e057c2df84910fce0d3c1a094b30ce616ec742810d0bce176c0a44341806a228c453891f281e3804aee80851d0a15c40c193c484571c0410486b500b20e04084881310220f341e9967b0d320d0477787f706d63e3c1a9822a86830d0424b870b0e1e2ba21a0c3410fee3dca1a0c3411dd50e06017810900ca08246f386b50e02204c408869907021fdc6fc43819b960d061e683d30f820d4c1b5822b8e162ab202cc8131022114cafb402f8212022403286f104ea00bc02c8dcb1bb21b3435086751bbe08ac00080631b760d0437943618a6637ba1a0c6cd127e247c03283410a46378a1a0c06510aa4d2c6db84dd0463012c15393a08457019433a8ddf0d9a2044407822b127a4a849c694b31bf20d3c45d422b8d421b34379405980b2068e24e86f9093a017c9804059805e019437882750212022410480591dd6017436681a328ba4a8449e9089094a3d6c8e58f650f0e09520d1cf551022203c7b981a30b7e1ba40af869b0fce12441a7823080b3128c8428089021201641a084a30d424c5c2b8822b281e251437b942d0ce63c041b085bb1ce108ae044810900b20d042518381045611e47808e011ce111e625186a11022203c02e8231069a0d3c0ca88bb1cf90e0635084a3262e15c4044810900b20d041b0805d032e0d321b0c10d009e204c30683d90c0617ec1048eef1e06114c0af935f0bce087c0a4434189461a841e683d30f821b241b586f7127e24f448f92a128ba3bbc780807d1c0239c42db825d821a067c0be405989461a8401a881310221afc12e86c90dee24fc49e8945123e4a84a07931708be51742b884dd0f7e087410b83410e7639c477d81950702021470680592742391212ec6bf09461a84409860d10220f6430185fb04120974229869926be1b1437b893f128a247ca079317045615c41a087be84bb1fb47c7422b9e063a4402e81950699068e409860d07b2180c2fd8f731eaa114c9af402f8456097424e805f0d820424408802f03463c042c687bf068212dc73841a3acf61b149e39194805f0974115967b00ca1bc413a81090112120437187ed2cf61b141e283d308f20d8444f8303054e00bc2c98183032a068c07b8e028b271274a42402f805e00c470141a3893a068c7d38e8f097e06545d74479893a59ec36286c100a604340cf858f08f2141c25f85931f423e9c281869f1caa01d419c4593893a1c6449e919501ee395c71885091f7d1206115825d093a017cb3d86c50212) (ReplayFast.packedGroup 6 0x11447bb84571d2a166422f46ff8696069c1a246f988a23ddc00283c507a600a400b86f90ae215cc74a93c302911be60028edf101e1be42ed85c70dfe1c644d68aed15c22a041968f4f2a620e5c54e471988a63e54228801f002e024c3e446ff800a0f141e993c28df300141e283d30df24f0c54346f9800a3b7c0148017063a0cc40a48e948deb115422b8fd11fa61842373c9db140637044f946dd939a3e0451d46c190461afe998865a8d7707dc50146b58d6a26ac0ee89e28d6b079c0f089968d3b07940fe8a1a8d0f26740f589aa8ceb007c00b9393007119ce33980f301fe424a339d02701f23f92070c0e101ce3f92338cfe901e641da334c1b10c560cea2dfcad708aa115c70581eb0c22191c51d45bb946a077c4ff459d95fe1c9452e4593882e4f7a286c84b1ea514260fb81eb1399140e135844289d70a3471b44c18bea4a1225bd38b1c0912d636391ca895b0a343c0437f8e924c7c1bf448987e22dda240c64f2be111e6348868b0d061a547a98463906a2cc222fc57306622a1a22ec6292ae110b6389872687b3190c71943818c8618421b0c4a328fd0d36331865f25710d06348868b0d061a547a9433d8a92288219dc80f0c8a4ae2161c57308c5000e0dd81930005098633e86870e6d016e02d8033031e021212cc3f32a3909561f98dcc848f139c4a6422d807623a210ece1d1c2d086e3518e4683471c84944410180be52c2074c035032e41ea06fc0df0936125c7ad40df9bc6124c6ec408991da377c24a8dd880d31e0c2204065a6de378c24e8f7a80630bcc01840539efe00c67b084931f3100be2ea93ba800f204440782c2800b0f5c1e683d300ca00bc1258245048e001424880070dda3774b3d805300d2379c25080311f3101a62488ddd0dda0f5c1e683d30946127c0188de280a712446ee86ed07ae0f341e98dd91ec212947ad8031a5f24c142da8122800f0014003802f049601946ef8f7f094a128c7bd80531ea900160188007005e091478980ff000900c60448069000a00bc123824504961bb406f803101fe3c2c74e805b031e1be49a1834c81bf03fc4178f1681130224002802f048a03fc787408980d2001c01782090d82068c0298f7a80d30014003802f048a082403486bf043501a6002802f048a092c104808901d2040437681a32cf61a6c03486f5127e247c10e80de843f1e7c2dd4101800a001c01782450201087601a908681d30014003802f048a082407486c10437068c080c1031e2503a6002802f048a03a435d81031e3d03a60808089000a001c01788130412068c7c48f55232a00d442a893f1c36247c9a584dd01d23e0a0d1c8131022114c2444101800e00bc1258813102208247bf8faf08a61bb40d14089800a001c01782450496204c40882090d8a59ec04481011efe3ebc22981a38d761a62080c02f0496091400286c52cf602243648103000e00bc12288130c1a0f6430185fb04123c4c7958f1f08a61aec9af40898112037e0818f0e811319a401a84e508be247c49f86f900d3040c78d4005800e00bc122824b00ca204c30688110bf608246f38ddf08a61bb4b3d86991bb21a6c35d86bf0436087c2248deb1bea1be449f893d123e21740348def0a42378c286908709ca001422e80890f5e57243648dfd0fe637e2044c7b50e4632a2034cdcf1bce37ac6ec860d0bf61cfc363871300d2378c3ca850d09ca34c43da845c80d3148c8668dba800f037c017824b00ca02246f386cb020237643509431005e091c12283c5079a10ec10488111026068c032802f048a091c044824b1bce037c0808dd900d2370c02e8df90d42087400386990982250c9888dcf1ba6203c2158ac515662b5c2f085db0bce16743e38acb157e26ac1bf8619106a0952003cdd90982250c98886cb1b9e374c1e283cd101e1b9c6f7843b085652c49ac800725b6167430d822d103e1f1c1c1837f04ab064ca55422d9ae21bfc6c7421d8b361f3202ec5b900b901a606f802f049601940448de700d252c20d1c02f049601940448de70202376406f86cb0cfa1aec35f8221043e37d4b3c893f123e38046df822d0d9601a40038dc30ae2067c9e24101805e11ec409860d1022180c22886c126f614dc029c02f048e09141e283d3097e014a06fc02f049601940448de708f6091c12283c507a6124424a936f1bb2378c029c5070b1a163c1a380528113068c0178245049600c202ec811101e1bac1b387e6805f01940178259011201747718dcb01be3bac0808eef043a1fe4781421d900a3c0425186a1006a1aac83d893f127a060c48f9355043a380449d85711ce23a64027913a8203128c4028f010ff23c0c355893f123e08742b88101096a040c77941018c060f347008e71009e0cec0d38149021a584a06fc06500ba372c01782591dc61b040818ef3097e025407a8e0c80bb0224017825900ca01741d1810104aa376406f936f00a6378a06fc05d00ca022406f893d0202377c0358ce884ab0174032802f04b2373c04480df127a4a849fa8dbb0202377c035874b1bde08b43718df9283e370c03a83ad127e247c3508495067204344028dbf045637d2116c0652cf6233c6ec4101845a0174032802f04b2373c04480df127a4a849fa8dbb00f20e8c1d486cd02020d3c49f891f04c2201440487f91bea37f46fc941f1b8616dc0ce8dbf1c02))) (q (ReplayFast.packedGroup 6 0xc4321853905b60b4c136801f002e17942f0809315d21e042a38afe84db19d400f8017057a12442f2880b012609b400292b90c564e547ee42bd8bc22ba2117c005056500c617a868b0d221da4018813b129a536c43641a38bce4e2a018c47902761a44341873305ea1ad4256895510a20bd422887f30ffa20240189241247a490c3cf869f08a6114491886cb0d221a0c399923f088e068a018c42905ea1a44341873308a6111c0189255249e494492986a10d921e7c0d1c99115fe068c379403188a2114c17a84cb00621254932921f24c61e7c34882f50d161da44a682bd08a600a400f8455045e477416d8233114250fc58d81810b3e45ea117c6d50052007c035822f06a622944539311124e23dc1c187cf0906060c2cd817922f525562298451248a495c24a9266895b0bd434586910ed20af422984510fee201c922925724e249bc24b86d520c6095c134826323c247ec004806b095a08ba35ac54515fd0bd634586910ed214944aa85530a9e4ba433086650d221a0c2298451004a1ccc574895725720f341e2800512be022440585e5087e0bd478c85098a121ad44f1495f803e005c2f2809292af1a443418733006e382ca60859c92ab04ec34586910ed24ba44aa88ed128a21b2044c0892ce1255609d868b0d221da4974882e8177115422886310176143a4a6c45308aa194406d8538928b0fcc969482f840620ba4a0c7352cd524ee348868308a2573c39a8510923f4ba4476c1f903da2732467c3f308751cde09d821d8052007c10e88cf0ca6109447688410e6d23b610e83411386080456848cf843a21b245dc3a910823e02436c1ed03fe2672417c1ed14351ef65148a2514221584a5546dd88321ef210ec5e70682203c32a864f105e21b42ae82d7103a195410e8841075607b40fc86dc90db193c229801f08aa00949b28536905f179c8e2889f0a5220bc1a0886d0c9e1094b12878115d1227e06387f31dc121b62a58ae88f03114c228878120b6125442ec49d208120be40387f717cd1ef64209536868320f41a0478188a611449188361249d1dd622a84510eea1dacb3543418c9e0d0239bd58d0bd91c9e41d93708683552c229801f08aa00943ac854115360372190c42505c90b5e0d88631257104ee09d83411595086620e8167211504ee09d821907c20c844fc862503e626f42ea8b150bbe2c2c2b0872705ae544440b472787c20c844fc8625027610bc40b897b121e07cc4de85d5162a0864aae43218642227a16bc2d7105e2a3c21488330e4e2caa190c82f151e37b4585861d07c204ec2148029003e005c01291cf2b4a217440b897b121e0c843de42d788520b5a09dc42910ba04ea393c21908a600a400f84510ca610945f385ed2b1a179c1d28ae5033e1fdc0d087808277227c393842b105e2a3c014801f002e009439b886d2b4a179c10c8ae502760e9440391188277114409d81a71616116c40392108e6f10ac4178a8f0432114c22885e715ca22ec46781a70e6d233e10c88bb074a114c22887809177114c22881a9034a442c888849522191c9e44f85e70e4e21b457c47278f5a227c3938a5915ca1884a8c897b121e0c8610c85df0baa2c2c58a845b06411c9e4368ae5105e2a3c21482190052007c00b8451004a5694b198ded296e04d4585872708b655641539102913f07f44de486d905e2a3c214963303fa473c4de482f83fa26f42ef8429105e217616b88331656215654d8110905f2c2c0fe89bd0baa2c542b0861d043252aa3dec5e715c91cde39b8e9720651e0639b9110896f1c7c28a4341875212dc8ed8340896f1a4434586830d2a0c1c7a94219896e045c10c89bd0f022c2c08e8a8f1cf218c40fe81e515961ef451747818c5e1e023dec017004a0fcc0e093d9018112de25b89f88f63202c81a47af900220148194781843226f408b81fd250a0fcc56544b7843212da37cc3ef0df11dbe21295668e6f3d9c24e84a3240908661d682188e4f0e9454742198e4e2b2c08b86830d2a179c2ef8ae5161608640d0873715521e0418e811f06ee27e43df87b50ede3d2422d82d70ca256823c0c017004a2a3c16b963307ee39e48e794b70bea03048f585ec8e6f1c9caad82d684331c9c08b81ab0432059c16b4219843229c408b8029003e4ba4a7e4219822e06ac2ef8b0b0e4e2b2c345801f002e009415e82d702ce2aa497a96330e6e1dbc54791cf296e030410b821906911dbe341869508a20c741bb87b50f7e483239bc5df1616179c572872715961a0c229869508b615cc57c91cf151e1efc1bb9039092e4862393d53b06811c8e1f392c11c0d1be61878387068d178e187838708260da20f1c5e303c6265a35ac6b5143607cc4ce45e383f212de0f889bc88bf105c64041e383fe27e20a5c45f2572052c0d881b3096e175c2288f75036206cc0148017028a3a4c2b98a2513de07744da414b88a2117c95c8f7508a63e4c1e181b1079606cc0a581e3034a069c6fd843f092e08742f18b5283c711447ba83c303620f440d98457068e3a4c2cc839d0ae627bc55f81e11449052e22f92b908a23dd40d881b308ae052c74985990ae627bc51281e30bca2c2a0a5c4511eea114c7c981b1079600a400b81a5033e052c6fd85dd092e584a22fc45308a20f4c1e683c5000a3e5437c86ff08be06940cf87c90bce584a22fc0051dbe) (q (ReplayFast.packedGroup 6 0x145634886830f0e1cd2241c483067a0f64002880f00621a44341845308a21564266873508f237ac7c18ed51eca3ebc7e286ad101203a47a24483867a0f642a6845508a20f642fd871f08bb1454ae783c5003e1174a50928488bb11441ec833d08a602242a88ae887b300c41ec830700620cf41ec80010d221a0c39d845710961e4a22bc3c5079a1e243c6844087b31a44341873b000a203c229845108f216747c18ed51eca3f1440388090ffa3ebc7a28fbf065a3932047c089011e094c21d433d80023c72018c00108a61154018865f0cca14da117c3d7045d00c6000845308aa0cf4018438380021154229833d8cc24672071c499094a40fa018c0310aae038a06fc0df1ef6377c2508f54806300a400f85e50b9a038c32e8031036657f495c817d078a5322018c5e50062120a071c00107b100c61f9951f27e60fcc94281b10002114c00f845508a200941ec86430a82154c95c80dd15d25284838880b01110006000813b01c618ac0d8833d257200c49f980010276038c31583c5038e00141eb8031002e00943bc877b0eda0acc22e80c086832124333433d8002190c09d43358c3a158408e94aa85a710742f6414b82961bd2071c0010276038c31480310ab611743b693f281c7038c1698031000204ec42786610cba1df433a92b9079a0f1422042d38062000409d80e3109e007c01283352982585420b80dd05a50cd601880e30d221a0c39d83070062000409d884f0f361ddc40592f681c7000409d80e313c6179415e42d388a611549bb42878bca04ea0ebc5e10275038e000813b03fa07dc169400183ae14c40eb8031068212b42ef800115e2075c19e80e30c720e0a0ebc0310eba038c41a873f067a075c07186390c320cd4aad8286866b186422b41d7800200c400b802510da105c0eb834d01810a1e32d892d13062094207840b14c9075e35a86910062185c4368417036600a400b80252cb2252c2fd862f0292075cb0a9071050e0cd20ebc6510ef6075a35ac1ff03f2265a30bc75d00611496425825888af0cf407186390e7e1afca97934110490d364259614867b00042a4833d04062ae219ec001006207b419e834d07e6105ca6a830700610d362a4800103f227aa0fac5490a962b6a071c0e300620d040008b03002e00941a687710a4a115c0dc80a9017e07d222bc42910660d0422b41f5806200040fa80e3069a1dc4292876b06822c0c2a488330d221a0c2298029003e1144852909d21521254576873b07e257e42f385d1156227240be8b1f02aa4202292c34109590d36018834101c612b4018800101c607d41a08b030a92005c012834d060a298406080ab1c250d36419950081c700c41a0820315ae212c018834100022c0c2a4834d00620d04101800103ea005c01280e3216602fc0dc845783da115a071c031068207d41a691fb04062b5c0008b03003e009407180a921c6280c862958a869b00c41a0820315ae000458181f5002e00943bd830514c203042a480ab216507d6018834103ea0d341018ad6869b18e40fa8619069a150c1c1c65b00621cfc4968983070507d60fa83ef00621df43bc8525073a110a292c0310efa1de4220841710d907d61a680310efa1de40fa820329c20d0456b863914fe150c30c85df157e132e4bf8e0683eb0d34018854300020d0439f81f5040226c44e486170c72101435f882483eb0d34018877d0ef2150c1a0873f0c3207d44d589c90c721afc412840b110a269222bcad71406431451d41f583ea115c4eb86b514fd115e30c834d00621de42a183410052005c2658457028618bc35a8ad707ce18e432d892f12ee205c3d6852502951ad6018877d0ef2431443644578c3219540f1854308a2115c31785990b8e1eb4a46956d07ce25fc40b44cb869a00c43be87790d0600a400b86950f7e052426589ef157e43140f48a24899704743da913c869b00c41a084ad00621df43bc93b28177417440a905e800300c41a080012bea12b2000c0bb09ba00c4229845508a20d343ba84cb2cd61db4000434d83f20d32000d24524ae499c4aa86a10d964fac8d7893d000233a2288c6a1007e46ba1a6c61900620d0450186390176132c1a6871f0e62274c1f5897f1031132e2a88030869b00c422885112b9e23b40ff899704060d344f140bb88aa11442a180bb2cd6132a2ddd6092951132e2a581f913ce179c0ff8996869b0c141f892c88177196405d80310e621c7c1a0834d03da28ea1a6c34d130e25dc30c881907d607b4503434d8c7200c439f952f104a103c3ae8a0a817707e401887710eda1cc438f8341017643141a684ad906a20ec56b434d80621c7c39881f901761db43b890c5095a18641a68818895b150c228845500621c7c39881f9017618c428780a50eda1dc4862834112ea25f44c188af095a298456b954d257a29da256c0310e7e18e41c1c825080a103c3ae8a68869b0f841f58a46817700c41a0873f1406274c31c88350c320fac3ae881913aa25d420794f2806300c44078029003e02ec32284ad036610942f6834d070512b633485e5090727fc51a81dd1385111e41f866687071794ac642f58cd21cda16dc7f9087d0b4e2f28996857b07c44d540bb82760874018c0bb00620bd4136c6910d0611542288941127502ee34586910ed20bd44a68031017616ea018c68b0d221da417a845308aa) (ReplayFast.packedGroup 6 0xf063769304870f06840028edf063a0cac74a80430b224f121c1d4251eee1b240028edf1e620f5c40883c507063a5402181a50b220e1c18e87bf02921adc0868fc505663ad4146835519660df45b04387800a3b7c01f86a309710e0e002932d1dbd0cf6002821d04dd0cee0028edf0d4646d40028edf268e528474a42f58c060f34b0942d7800a1fdc9dc421d85ae09a47db824f1e0e08747a780051dbe0f341e994a11d2a4d1c44a92a10df63ad40d092ab0026011c7bb84951f2a23c42db836b02f90b5e1348fb7049e3c1c10e8f4f000a3b7c1e283d30036003c043807300de3e5475a849512723ddc4519443112e0d149a38e95057b163c0a4421d843a0af41348fb6857b3d3c0028edf0d461b3437b893f127a225c95093470df63a5475a8287808601bc0cd8092843b093c78341d78fee3f5a07ac0010c56190c06880f5079a0f142f6892b21d24a1207ac0010a9e135431581b10c86184407a80b71f8206de08792bb02770ef494240f58c5606c4289850f11ce4b2a06fc51311ce4d2201cc3cf07820d0a014d0ed1fde06148024025800206dc01c401f80264ff2000c00101be080c09d4017921e240a000c0250002037c07a400183ae009417a8ad7004a005c00f800101be04ecaad882e803f175400b4001804a2a6440e868b0052007c34a8ac50fce18f43e38dc1130e26344bb8893122600044178a1b030204ec94f815901de464c33291828003075c10e813b0002186432d4001804a000422985430a921ce455c421d802e0094aa385d914fe381c55f41d7804a005c4f181f9050d037e2f28017804a037c00b80f582760874256401781be20cc01284530052005c2288e0b0676198432e80f505ae4ae41e983c5000a17842eb81d701122004405834502924a1415e88370d750af60128e0b0676198432e92b9078a005c01480df10660b5c2eb845301ea11442f081d7011220041e9800510160d140a49285057a278a19dc02506760cf44d581e514350cf6012833b0a1218ac06f8833006219a441b85be8677037c4198031004a382c32383832571075e0128aed106e2aca06fc33b02760cf431581b1004a075c4d5869d0c8e4ae42f0833b0276009400f80170126037c55941d7867604ec19e862b0362009400f801703fa1a1c32392b903ae024c4d680df81be199438c41d78676075a19ec025067a278c0fe8996867b00940fb82bc8677009429842d780020cec1e5867883c7191441440df88a6114406f40318bf6180c3334025804a00c409d81ff03c6270a012c025006204ec0f181ed14690096012826d87e20c04964403d882600f2113c387264507d620b961483c70094062c3052bd9009601280c50062078a0a5c8352a3100f61c3908a806b0bec4674025806a089c42580310276052c0628017004a030443683f30052005c22f81492cb100d601e8031018a052c01a82d70a9a07d2113c0c5006204ec0ff89c283eb19242f441a3860e0ea4a8a414b818a18bc0d88035257200c409d865110d903d600f8017099a024a062c0f5018a00f4018868b0d06005c012814b018252dc11381a303d3179c2ae414b81ea052c6f083f3006a00c409d91cf0c620b5c94281170ca2192430c81ed0f79068e1d3830700d2110c3c49598829703d41d38031027620cc2218f81060e118a07ac0f5007a145418395cf018a150c018813b0002114c00f8451004a08742f384630aba53e42fa861328b6175406e92a70296196c496898303f21b9a0a5c6390c6e2c7a07ac031027603d420b88ec81eb573c07a85e7018a00f401880010d221a2c34184530d2a114496494d51eb21cd4ab9855c81eb03141d38683002e0efc1f7822708861a2c40387f304ee56640d0836c818b0e9c20a82fb119e00c448f813a807b03142f3803d006204ec00084530e7221b2062c0c504da00f2062c0c5007a0004229801708a2009405e91a0818b00f422a83f30c6200c409d80010d16114c00f8025250a1ce4111886d01ba069c047c41505fe10ea034c3f3228500f6018813b007a07d41d48451011e3cd491f845324a2068c01e8017004a01a412b825120ba47e424b80f5215603141f9843b082e2d4a034c08f1e6a114491f81e900121ab4000926908a649440d191df00d6052c13491f90e96228c44b895b00d242aa0a5c451011e3cd491f845324a200f40a541e9811e3cd4229925108a248fc0d1803d04c6052e82e84970295068e34886830e76023c01e845308a2494491f9261092a052e56d8a4d002e009406093d6811f1c7c000808f0b3a212c3cb408f860e1672034d40d0a7500f6000845308aa114429b93b50a76194401e894b281a13440348709146901a62298451000214ec9da803d129650342688709006204ec0f485e7138500f6229800108aa14dc3288031034604ea01ac6030bf6203c018833d006a201c22b84791002052a01ac33d078a0f34348868308ba00d40348734806b11741ec84dd067a00141e283cd08a6007c00b8451090600d4248808e806b13740028451006a3c3c762828d14ba15645264035800a0004229803d006a3e1476486c70a2100f635280051f623b4478d8e19051a10b201ac01f0d961a9428891af000a00d401e8dc72c7639b2241c0050002114c2288f831f763b547b28faf0da200fc3568495235d11761ec833d0bf61154228848308ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c12780051da23d0477b934f0026010c0238e851ec228fc44a92a104d6502c2dc8fb5271a01ac0318f7f2cfe3962135cef7079a0f4c1a7836b1152057c7bf4267800a3b4402d8f41005e0f141e98ea904ce0c741a283430b2e3d8412786ad007e3bdc0338215112a4a849c687e91f69099e12380051da2016c7a08267065a0cac7d98e850086024c021801b0b220522133c24700b6093c7548f41079a0f4c1b48ef7049b0d440c68b7e848f0684017805b048e180c1e685ed049a1dec3f88f9900da0bf49e080fb1c45093602d802f048e180c1e69613049a3d8475480051da23d041e283d3034a50941a18e851f6600ec19582671efe0014768824f1dee57343a442679d523d041e683d311e23ed41b683551a39093675480051da23d041e283cd07a6116402988f1034a3ed41b683431d0a0d541958d1c848f091c0028ed11e820f1430183cd07a61ff40d088f10dfe3ecc75485ed1f6a0db4291832d06aa39640e68c60848f00147688f41078a0f341e98f7f0ffa068437f8fb30fe61754754832d1f6a0db42cf83551a3108f607388788393024c02181c8843b180c1e68a7882130424252849f1bb104260848de284270014351869f1db1014e1798052840b01947cc8de709363dfa0edcf1b1e2e126478941d79c46387c24c8e1a8353395424c8e50834f3bdc77784991de5015e00281a700ae3b520d3c28d0516389a081c00507ae0f141589469045d032e3b695fe80b720240174057851e3822017c0cb005e1fe402b8f9500b637f424e80051dbe1a8c599405b9fae00bc02d81a704a6040a0d3c265005d040e02b8f951e0e01bc01781a9000a3b7c79881a702063ddca228e3928064662081c06f0352001476f86a3284a3f4c3558339127e043444b81031d29069e02b8f95092a3ddc07bc0472555016e7eb80571f2a00bc0028edf07ae0f1430183cd07a6182475a85c10b3e016c783837312a60d6424a84991eee3eac13280fd1e620acc7e2828d1971016e129802e80af00bc02b880b1f6d015e017805b1d2a040c44b893f00ae3f5c36480050a2e3b7a02dc0051dbe1a8c02d860d0bf637a42c786b910b23f1426e80f71c72144c14882131132230ca4085211f9503de02d858f10b200bc0d3805101ee14047d584a51bfa055e039809281ef180c1e680f72c25040e0028edf0ba620147e940f780b6015c7eb802f000a3b7c982867d100a37a47e98e950d564c1c2e9405b8c060f340ab805b0a4629e2065c0cb1f6d016e02d8dfd1f5603dc0818f3081ef3eac02d8dfd01ee38e40ab80051dbe3ddc356803f00ae3f5c017824d04ce3c1c7db86d703ae13748d741d780ae3f5c017824d1e0e1b5c1338fb702ae3ddc0eb84e51f8a0ab4258930506e23ad20ebc0050a223b7a07bc0f71f55016e0ab8f7700ae3f5c01781a900b63edc36481d71f56076c1328f3083b7001476f8603079a091c71c91bd14f1075e039802f000a3b7c290944504ca3f2c71c918f1e61055e7bb802f01963edc2518dfd00e606a4a228e3904ca03e479840cb901600ba02dc26b005d015e3fc802f9e9e08746fe805b02ae3edc01780cb000a3b7c3518033093a4f9c49f889703b500be0028edf02ae3edc351805b00ae3d3c10e8dfd1fae1b240eb802f1f2a127438293e70306063c0ca893d1d6a3a549aa810d0a7e1d0a0ebc157000a0874139402f82ae016c10e80050dda37740ae93050b9a09dc17e8d35005d055e0eb80011e9e001476f821d1bfa00cc40983d30c1220047e98749112a4a84a2e8f0704164c7202dc05b02ae3e546ee86ed079a0f4c98287e282af000402d820b043a3d3c0028edf10260f5c40883c507a6055c7db86e10d321ac435986af1d9609447e987c91f8a3cc4159832d051a329a0edc33d0429055e0028edf043a37f47a781970e09016e1a78f4f000a3b7c10e8dfd00660f341e98f0706d60da40af81da80af3d3c0028edf043a37f401983cd07a6015c1a7805b02ae3c1c1b4807d03b73e5445488a3112e1d247e987eb067a575c7db41578472015a02dc3cd07a60dac03d836c80af3d3c10e8dfd10262044301860900ae01fc03d8f951d6a063c02d8fd70b820d542cf8d4d047a1f2424e88f90d663eda02dc07f1f2a37f40028edf1026204437588f90e0e1c147db405780ae3f5c02d80cb800e3e5202dcf070db2015c7eb8f4f000a3b7c10e8dfd0066204440787ed1fa61d2444a92a11c1e256475a80750b72399c3f382c70dc63f2a02bcf0700ae3d3c0028edf043a37f40198353271a228c44b87491fa6016c03e8f9502ae4f9202dcf4f000a3b7c10e8dfd00663c1c02b938d1146225c3a48fd3114e503c1a98eb500b6055c7ca848d0195055ea2187c881973ad47838057000a3b7c019820507ae180c1e680791cce076c0758fab0a423f2c17382c714c6315467681570196216a10ecf4f07ae180c1e683d30c120874798833b00da01c4039806f1cce0b747838f951d6a0da415f835105ae3f5c2e0859f19d90cee7a783cd07a60cec1c383830fee095c1b54387800a3b7c19688011fa50e0e19d80051e9e0f141e98801068a00043fb8fd710260f4c3048257263a2524783433d800a3b7c19687ed1fa50cee7db833d11e23e54365833b1e9d0cf67db80051dbe3d3c10e83c5079a10f41e98fd7101a50947bb833d07060db41c38e4d1f2a) (ReplayFast.packedGroup 6 0xa1c0d294a10bda014c039807f00be081424a808480d700141e983c5068a17ec304859900d6032c7368e711d1e39ec01f835306fd032e002819328023ae47628ed906a6345a038c0051e963b6c67880732942040c7484065805e016c019800300ba001c33286f1000a0f1430183cd0bf60194023826f25561e3c3f985ed236e071c9d281a5010e01c40298c0a80cb001402d8033000653c2029c2df02463b92003c6f1000a183430183cd07a6014c003815f260a0dac372853d2cfe09ca003c7fd00a60f341e98369000e01947728f031de63a6425283551b9601cc038406580a60f341e98369000e1bc4032810900e601c416f810b1e9501c600283d3078a0d1430183cd0bda0da42fd8071034a4a140358bf703be3182038c00507a60f141a28603079a17b41b480cb00fd019600283d3078a0d141e68369000e180c2f6806500e20b7c03f806b00a2163c0a4801b294209ca03fcb7f03ca3182038c00507a60f141a28f4b1d6601c41264065800a01941394071800a3d2c76d832d1f99019603985df0ee619f49b040538de200140d3806500a6011ca1287f3255601c40c181a5047a126479d8f8f1cfa3e2476482df045901c603286f100a6011c049800507a60f1403286f100a650941a2801b00da06a414580ef0479017600180330de2016c00283c50c060f342fd8a792c2609cc13781010342071c02b8307175e07c46134057a55a2e6c0f88c10800700cc378805b000a03a413b80030c060f3402b81a12c25015e0748003046a00bc02d80330c060f34b09800100fe001440983d70c1a20441e286030bf6203c02e807126f6531434d876d0ef20acc29c81012c52015c6658a4b149233340eb81db1c12386c7138e1f1c6a086c3658721127e25ac3e187cc83b700140ed80091ef63e7493b86cb260e50ca0edc005078a0f4c27384e904ce3d1476a83451f7e0cb465341d79e3e3c5c2748e1080e301c403f821d020218341e28603079a17ec30494a125fe10ec29b866502990406020889a81d3093c02d80e9000600bc019807f0ffa0bd402e800502023cec7648f891f1e39f412386aa8203084c00293e7127e24f444b93550202371c6e993471b7d03a6017805b000a0f141e9824f01d21ff41a240e98006075c017805b006608d400181db0ffa01fc10980050c1a180c2fd860903f63b04762942701d2371a0fdc1fb040a021411b96751ba508de109832d01d237d20fdcb8303f63cec7268f3683f7065c6ef8e4d1bb1076e1e683d300a2163ca47867d03ae4c8400d810d25ea1fcc1b641d78c060f340cf9612800708d4017805b006601fc3788005078a180c1e685fb101e0f4c3048003049e019404487fd0cca1e3c1a288510fe610a40eb8051046e163c0cf948f08e60db433e850125ea071ca1d41d7800a075c24e8f3b1d9239f40cb940083af00146e38dd31b7e040e0c9940080bf001430686030bf618247628495284d000e02f8071005e016c019807f0de2000c33285e52626014a001c3c500b60f3421d805b005e1ff402f80710006032ea50806a8007017c11a802f00b600cc0fd86f100fe014c023810303b6203c42887f3079a0f4c0018795232e4aac1b640038de2014c3fe82130fe6001440780cb29fe51a413585710b1e075c379893f12ba225c93b8ec1000639b20fdc02f101e21443fe800507a60f1402d834500e21e0c00283d7078a0acc30183cd0bf60afc0e38057194a2f8c0fd8cac857f0104a5092ab250a0afa02fc05b00be00ca11ac02f00b600cc03f860d0c0608d41688e20858f158415ec61d295508de2c793210bd204342e04235800200bc02d8033046a2044409820b046e1a6415e82c7005e016c019807f1d7d0b1e378800504ee1ff41e28603079a17ec4078665294210ec94288510f061b0c02392ab057f17b430242bd8066016c119802f00fe0aac02d802f0c1a0f1430183cd101e1d746b58538851f011c239407f87a637742da83cd0dda4c141b6815d00fe4c1469a86f1000a183430185fb101e18243b985cd051e09dca50809300824bfc9d2428f85f6572a135c6c90d8e3f2202fc6f100bd099e35e86b71ec9091e9839346847b3e9c79f8ea71c4a3a02102cf89065a3cea091c3551d3103ae65787251a61021679b832d1ed900ce0198807005d01ae002806b1d823b641978e6c80d74db419683311ced015e00280571d7a38441488f1e8067016c019805f00d602140008e85000a0f4c1e28343099e3c6c7a08603079a17ec21d92850856064c5fc8b810376023471180ed03be3964631809908fe17b2042c05f000a5244137406b800a3b447a0805f04de01c41958e85034a0014768832b293e3a1202fc00504ed00ce002805b005e01ac1398603079a00ccb098f411bce00cc102805f1ec2128411e8f9880bf0f341e9823d1f3203ac72c879d059e048a019c3c100f6082c0028ed11bce00cc7a08f7f00be08141238183010a21a444b87490ffa3eca123cf41040a379c1338246840b00147688de70066203c102878f0cca1ff44288fb3032e10a419683850e91099e00283c507a609ac1338597068a0a2e02882bc84cf00147688f41078a0f4c1a1826684d700147688f41078a4de40868267949e3a12123c0011bce3dfc02f80051da2180c1e68f610112390c742810d01e6388c024802b013229e2035c05b048e)) (q (ReplayFast.packedGroup 6 0x2b1a288d547004d14261d6853e841b0834107880f08320f6a273cac70746009a26ed63704065582267c20f07fe1004552962b14dd0ce62a989be866f160444342c18582285c1018a2a858307b40f58ac6856320d46e04209841e08241fa834283370ae43c382b0807f1fe43f68348803b07dc00e403b90862a6a00ec01d03fa264a011c3ad095900762f2820313e900561468685002a0074104802303060eb426796630e161c3c19c803b063a0cdca47803f29420d2201fc20b04121fec3f591d9234e47c490191f506a61ab401f8fc280770a3401183ad099e1c2c28887f700761fec101811080770a342888023075a133c38583392cc6082c01d819b06de0b041018aa480770a342888023075a133c38583392cc600ec428850909ba139c1018a8a89bb08248f69101233e0cc4548403b851a0ce40c181a10075008e146802309ba0e8c288814c8047005400e80230b720e8c2678801057d16e614685110a7f07f429f4559861a583a29fc20313711426105820f083e589a1fec6190e4d0e6e0a785a2867718e441240678ff22f9a01dd1f1041608248ab91d9234e44240338351065600ec4b388e924061fac90043398a122b32146c20f041214fc1de828d073e0d148d9839a85830b0419d833922a50cee1ac833b23a90b068f7833b22a90a3629f8413051a1434555428d85820a3429f841508320ff42868b2d14e6009c0d78a5b15220c341f386930d1a1a1434b827b11b626042728f528a1b0ea425644e58c3220d475242c18a7e105c1d484cf0e1628c2146c28d03da1432146c4e50a1a186429f84150826106420b83fd041608245028a0d146e284c50483eb0c7220d4186827b14620b044ba814b1032287438f8559104a261cb208edd051a3cb22acc73f29490b064c18589104a3cb41608f0489cb14fc20b884b1462212c52d884b1522212c29f84190f6a2cb4586884b0a7e104c55581af0a7e212c419841514e60c341f583fd079a0f2c13d96410b12261c4ba8dc109ca19ec58b450d804e14fc20b86930d1a1a1434b8a2b15161ed4583850d0ab227d46f081e5137115660ee94e113710e6e1cd84ce8a7f0ea421d83f30347110c349868d0d0a1a5c256884d1ea607e44fd402784121794288853f0346009a215c6290855009e2f28027137d14fe00a801d0bc2024a013c0150bca00742f080930bca175c00a8027029217342ac880b0fee14fc2ced0ed005206342c8c1931fd5156628883a927f1154e0f28a308a7f082c00e8027041e05e4ace817c8a631c9464f4517878a4a12288c5e50a6221244cc86470a2e1442298c5e5137e07f456645178c5617340d885e5002a009c34b85d70cce0524766847d250a0f141fc93330c21144628a8511134d14560fe81f113bd14460fb8992875f1a4c342928707f21ccc1d7450985e2296a274ca3103be27ea070c0e10ce1139e1bb8aaa89cb296ca8c8afa89bb082c00a801d0412525426744cd907e0c8223fc7c708fd12e625c84cd224a128488d44cd892e126c88e44b99fe63fc42498ff4895b1c2c2674487802a008c05e90750181120e1de836888ff0c34b0e4479815602a45f7446980ea01f4450446388c6402c8ae819521e5118e2318ff5031e443a231c189030e40c222ec019001e02fa22bc30f07160d1a22ac61d11ad114621092e4878311446b283c10406351a229c42106e111461e08d470bca07f45cb44478c8a111a21ec41505f64a3a01ac41500690f061e08c6f03ca07b45cb85e51ac910b62a193f08857190c2a7866687832aac1c183c11ac90e0e1f9862b229a0e0c94243d98ca20f3e94b947701950f0620b83f3155607fc5cb81c51bae35746b186150c6e0f3c1e0892f0cb615246ab892b03510f3e20b9534878325dc1f981c51aba105c5558e071a3a4abc8e794b70bea355c94b85ed2a32026465e946f046d00d61d48034870f008400d82be870b502c00992aa870757f41978de4852b0a54b1c40d384fa02bc069952c86ff191442384190e390dc632392e5000217b219ec7630ebe00ba19dc35506a2475a19cd15506a64522197c0990092000218fd297077a071a17ac7dd1b790bce38a86e5005d0b9e23480b70a1d03d62a781b109aa190c31485e10b9a179400180f50c224b9439e9419022610749f642df8ac218dc2d14001800243a212ac00104a90b5e00094ea85a3000418f42c38002121a15fc0012cd90a2e000942085030004140428580024aca135c0012cb9099e0008f38849b0004af3424780023df211ec0012b6d05960008164846f000423f4235800252ba116c0011f5908760008e9a8437000476b42138002183a102c0011cfd07ee000887483b70004a3141d780023e5a0d4c0012651069e0009352824700047e0410b80023dc2081c0010ec90406000828481d300043a640cb80023732042c00114d501fe000885e80e30004395406b80021d42032c0010fc1017e000957680bb0004abc405b80024bba029c001263900ce0009390805f000434c402b800200aa003c04700e612cc24793610cf611d2001c02f00b600cc001805d0ffa019410980070cca1bc400283cd101e0f4c139826f0f1e1fcc2ae885106d61374214807100a601ac7608f491cee3cdc01d85d325ba0b0a029c6f1000a09cc003826f0cca1fcc407878f10a210a403883d3079a0dac1e283450c06) (q (ReplayFast.packedGroup 6 0x117c365842b219e14a434d8a85028e11cc08c84b885b71b841f985d7161e0dfc423841905b51b9e32e862b291a06c440784f50a361612370c6850db21b84373828b0de91b9e37386e10dc62134227844b0dda288c4e58ded07e6378450794c9133628540aa840b08fe4b8c2d146ed8bca1bb237ac5d713d91bce31593f08ddb07942eb89b28dd718842bf46e78b9a175c58246e38b9a18f432089f10516289a370c5e50dc206b42e685d7160a26cc31e81dd144657f40a786250afd1b8634286d98bae2af2169c2d3152d1b5e4198dc88dab18f42bf40178c3613bc00b85768c47112422680a90c4613ba368c54715f91436224844f089a06b4054850c8aff113c225857e8d9b595c30846cba38a14ccb3246c9906610aa363c42503451afe215883301e91a362a3868c85870fe441680af250a02d416146bb8892113c70387b526d11ad60fe89c68d2f04ec2f6469387b24f3a346c4490896020c25346858bca1a140fe950d13811a160fe81f7132919e62398471001e46b2030c0610aed19be1c6950282af011c0ab45eb824e05922bfc3d91232168a2bdc97d120a13ca29fc919121a15da28acdd713291446323862b0ccd143685b84ee89ff18fc0d7844f089a115427f4509889e112c3e385a889ff246427344e9a98617ca273c44f0896054c2d144dd8af617ac2bf44cf8c9e4daa265c30f071a567c032908a895b0a840604487861e0e2498493d30055114e13e83bf062a0acc34f804b00550f66226844f11ad0f3e2a791c6875f31a40f68d44870701e48cd4145809258440a243718c8e0d6e10d85ec86b313fcb3043518ca213543188123036e0f341e285ed00024a120dbc1b1036e18421a0cee1083e56fc00f41438056050c0a480af20490cf61fc81c683c720fc0f143398c86153c33740cf86621edc10a4007800e033a197c00707b10bce003832e85af001c17942d1800e0cf2161c00708a50b060038370851b001c1e740f5800e03d2145c00707050006003800084ab001c12a4281800e0b5a135c00705a101660038058848f001c161423d800e0a2a11bc007050108d6003826a843b001c123421b800e08f20b2c00702c9084e0038236841b001c11a420b800e0872104c00704350816003821283f7001c10241db800e07ea0ebc00703b506a600381d68347001c0d44169800e19e2091c0070245042e003810a81d3001c07440cb800e032a03fc00700fd01c6003807080d7001c0354065800e019202fc00700bd0176003805c80b7001c02d4053800e014a017c007005d00ae003802a80470bbc0fb8b36803b17d42f640158fb63b82003c1a3003a00540b486550046001a0d1c01d002a05a432a8acd0047008c29f4027881e4a7200ac01d067205a45638007004605a429f400782d2001c1d78027002905a6003828d0a1a0eba011c0070045007600e8169075200740b48007034505a60b48acd000e12b20b4d56109cd009e349868d0d0a1a5c7a9883b1599001e0138307000d02b630c84ca800f02b4101820d058214fc26e8007004e1a14105869725d22a6caad8a670d6a2b4c54a83412ace05a41de81c51576082453d87bf07ce0c343da8e0723d23f3c8c8897506a20d641ad42098412121a1a0c0ad0406083416092e914ce009c0038a9b15a6103c26e853f2ab62a5435a868d0d2e2b043f382b10f8e261c7ea83031486121c1f5827b14f60c3442940ad804e0bf4106834109ba14fc2438a8b05822b1c003802705d229bc26780ad15362c9a056c3e1106e556c55288e106ee2c1c21981c511be0ef44c195671b822c42003c027060608340568ac7004e1e3c3c2877b0f1620cc346868514aa13a453781eb2a8228ac57a81b309aa1ce428484dd0a7e001c9fc44e985fa009a056c20d04061374056853f0582009c3c787850ef61e2c41992e90606299c3468685148655041d68ab527f2135439c8007812259ac001800686830c0c013420d841a007419cd50d004d08362f28999067218ac0138647041a0d0219cc5e50a2a269a106c557004f009c566820303ee07f459089fb0a2226fa013c20d16420ce401384e8867308345908511067108360fc81ff03da27ec4df8a3103620fcc1068dd71bc2105c5968b17161a4b1441a85610bf652349578117057a2a42104c135074a082219cc027067108360d883f30419009e426845f004d1ae64438610890f0fdc09a8487296d1ade323855b06811ad641d883515a51ac69748604819f0354067802b047a3712355c70b05fa1a9613a804504dd13068ca93070e910e1626085ec834306841c244758cfa11d2351c61f023e15e22b2c56526151a7e17c92c289fb11d4a4784fd09ee1a762c086108d37004c007817c8d33045c0de422d883608b210ec38d04390b9e31882e688bf0fbc22f4361893e0d8234ac3792a611436183850c8d230fc4aed438780260e1a113c413044d1a2e320948682030f2408046878782303a17ac83f05e908be1e2822e83af02d40eb4683a8ee3d8a1d9c3b32b5119e60d988208ceb101c7d2422dab6a08b2338cef927f5087620d821c8cd3598474542c387ee0b0a140c20505010f461e8943685530aa4394461787d63a1a307cded0e8d16fe1d28f788b730c1ca6a420f87424b620d3c20f034d04061eb810081d320f407442e588322104172455384fa3b1a29fc53f275a) (ReplayFast.packedGroup 6 0x51dc15f89b3094e1bea15fc8170f5a053c3e086bb13421f744d18ef90d360d741ba82be8acf0b4c4dd84cf0f821bb2267c2d31376133c2b389c70ddb20d4376456785a626ec225844f099e541448c86370892113446b81af1f163dbc2b3899a899f166c37b89c70e32268c37f817b084a133a37fc2d3137618dc227844b0e0a168c0ac86fe8e331bdc4e3841f099d1c16227844d1232235c0d786ffa88e266a267c4cf13811bde3e389a30dee1bee4d482d3040626ea37bc3f32992212c4e046ed8c6e113c22595050d2621841da9544897712ec98546e38736288a370c835161d1b66419861e8acf12bc365420183fe080225dc5670245080610082d313ee12ec584468d85a63c34591405b80b623d231ac2d310a917a6428811089770b4c25d85a783ca28b227fc62115ed12ee32882d30b4e129e1f9841705190806169844f089613fc100863d0c6a27dc51684a70c3a17a457b84bb0bea1b8c0fe8ac9082e17b40a785a30afe247437088fd0d1a2b8a2f4c63109770b4c30e863d0ae2166c224844f08961b8c0fe8ac9291a045c2bb890b0db21b842f444a784021bb42cd8571097618f4224844f0c3a129a25dc2d30892112c7a88dd5097617a2376c2010c3a18f4371c449089e112c0c581910a7e168a31ac2010ae2166c1698449089618d43768f510bd212ec3718dd48ddb15c42cd82d30bd2080431a844b0dc21b8e30a8449089e112c0c581910a7e0b7a370c4af098e376a368c073235a4d8231ac6150c7a112422784a78db215fc48584a68be7212c22f439b882e0074a4642db8c2a11242279659022e20d42bb941b0cb5080627f82d305b628b451c820107350b6e16985f305b6188e0ff8b2885b70b4c0ff82da8c3f117c1b145f385a607fc594884105a6169e0fe8ac8894f06142bb442d87e6105c2dc439b9466211450c42db95362c8a169c4a7073617cc21682d305b6169c500862b2506523405281170dc2005e224844f089a005a2d3c5f305a60dfc20c85a70ff2548a2d3c2d3094e143642289fc894f129c2e682d307361bda253c39b094e18fc28685a70c3e054c4e3461f85a60e6c253850d0c7e169c0ac8aaf0826053c16d861f035a17cc1c8901d077e1bec1b645a785b6187c0d6857e8a1b18fc16d861f035a0b4c37d837e894f0e6c16984a71472211451944a7873617cc21682d305b6105c28684a7085654cc5808a930152188ca4d94a88a1b0b4c6f282db089657f40a786470c3e1784224844f09ea0dfc36587c10b4e246448685770a5217cc21682db0ae21784224844b0cce48c431481bb24fe4292253c1f1138d0e6e16982db0892113c286863d073606b430f86d91216129c36a86930aee15d40a787c7022e047c3d695fd142a1be450744a78bc2072c5a9839b0a1a18f416d861f035a077436c890b11f606e421682d30892113c22584a70daa1a4c2bb8081029e05643e081170dfe0eac0d5439b8be610ac31a850d0c7a17cc16982db073627a4315828b0da2287c27f89ae873718d4286863d05a60b6c224844f0dc606bc37688ff1206245c487839b0c56544ca46439b85a6113c22589cb073657f2376c5f3085a0b4c224844d09da13bc39280a5250627f44e881f513951b8e31a850d0be610b41698449089a1b6447f84ed09de1c7c39280a5250627f44e883f10d0b0c148dd96148c6b17cc16982db0c3610ac4f4828b143e07942f289ae8a1b17cc16982db0b9a14344f886e30d0a186c31a46858b9a0b4c1458a27035e4a0c05285f3085a1124227844d12462414277863588562bca286c63505b6187c2f9842d0b9a10ac2868af28c6b17341f682db0c3e17cc21682d30c82289c22f842b15122bcc054811f293a188a2f9c84d05a510b6169884d0be6184c21645f385a621342a185cd0bc21a1456f86ed15d618d42e685e115be18f431589e50bca17ca376c5e10d0a0b4c4228ae68d0b150c34293f08da30b4c16d8449089e112ca4683f3022e407437646358cce191c31a82d305b61124227844b0bca17cc368948d07e6045ca6486ed8aee242c48b86d90b4206bc3e38a148da3272c4ca81af0dd917ce16982db035a17cc349857f08260e4ca6487c1029e44fa2f9c449089e11340d685f30d26243c3e385770236268a342c6850da11bfe16982db132a268c08f803d13411bee3e086928da318a416985471602211436846f7963a1bd64228b188d0b18ac31486850b9a1bd431e854715e51bd616982db0b9a1124227844d0be6243c2bb86f5029e57f437b89f1139617940a989948def0b6c2278449089a17cc48785750f5a15dc08b82d30236047c37b86930f8e17944d086f913451bde2e685e5136d1bd616d85cd0daa27c42f2811b136d1a160d6854713d10b4e34282d30bca26a2169c68505a607c44f046d9889e113431e88d885a70b6c224844f0dea0b4c48c890d09cf18742bb42d38b9a1a1456186d915aa18f4227844b09ce168c50c814f02aa191c16946d98dea0b6c2e6868515861124227844b0db228642129447029e18742bb890b122e169c3e084cf159d1bd631582db0d0a045c08e8e7914f91b6616d85cd0d0a13fc56142db8d0a1b642eb82da8ddb054c2bf46e188562c02349c44f08961a4a16dc5e5136617342f08add0dc22c3c16d89ed0c4a211c27a81ad160a0bd455081550afe18fc5118de52bfa)))) (q (q (ReplayFast.packedGroup 6 0x5c0058b1305a60ed42ea89ba876b0b4c224844d03fa2b241f983b514ae0794516864d0b26105c25385ed161218741dc92852cb218c40528af70e4a13cc4818905121e25f41ae9519023a20cc22f8a8c877318741698449089a045c179835d25c2244457b89050e4a02ac27943b585a607f456485a705a619342c98417094e17b4584816f076a20ccb0a8110876b4a1c27f82d30d7607bc54643b188260e6e1f985b8872319ec2e2800286bb112422784e685bf0294a9242a785e617b2135c99f03df51bc09140a18142016a030c00b00c207bc13586f5158509ae1729553159d07be169820303d607f45898a2d0ede26ea030c01700c22c041698b290a921864224844f089a09ac05284ef12062414487897d04062b541f981ef161e15dc2ba81170f5a1ed4549839f06920d1c1e3843f087620cc153951914bd09ae1698b2905be045cb2c826a85bf0b4c59485490c321124227844d05be13b44818905121e25f42bb8b0f03de2b5441d964e85bf0b4c5948725165e297c0f68a3904d60b6e4258305218901860058b1d002e01841698b2903de09ae1018ad483df37844e382d30c45018658780610f6a2a4c1358ad503de212c597426ba39e1ad2100c56b02de04b4a0a41ef85a62ca41cf907103da28e2030cb0f05a62ca430c8449089e15d4487897b07fa2b541f981ed1472375c23b892b04d5005e03089e1001627c416989f703da07fc28a89ca8017112c00582db13c2005c4e5835d03de2804a2391c5029e0b7c4208f910a66031a0f7c35d0016005c4e5820103de556c4ec435d80160b6c4f082d313ee20d42868a00802f002c16d89e1002e0b4c4fb8637040206bc1ae8a010daa1a4c1d5814f02b21f044ec841306da0efca64884b13f90d7600582db13c210640d7801705a627dc31b820105be053c0ac89d907221a4c3e0836d077e210480e42df8016005c16989f70c6e15fa16dc00b00c30b4c10189f6802f002c169861913ed002e100800b002e018416d863709fe11242268203156e152416f81af06ba196c99f892f148a24041fc954309dd0d7650c8833106a2b5454d8ace85bf18dc1ec8693125e1f0432d81ed0dd90b6e030801709fe0b4c57b8ac916460d7452b872501560b7c41b82da86bb0fe41698b23250a17d41ae82db85b62ca21aec2d3106e07bc55392a7099d0b7e224844d0af6593a16dc2d3107a2a6c26741ef8c7a113c22587c72b5e3702030c01709fe0b4c224844d2cb202940308af703de13cc3928b2314ae211405a80af060a2ca427480690c7a28b455381af02b21baa0f7c2d31bc22c24224844f11fe240c4c1890f0aea1eb43da86dd151a2ca49ff86f9106637045534061802e59646f084ff00c213fc0f782db0a96179c56c42db8c6e0b6c0f68a1e85b752342fa96590892112c1cd8417252e51dc0a78161013215fc015804d1eae148c7a841ef8c6e59640528449089e112c226854909de23fc4818901122e2364487892f05be06bc2ba865b029e1eb43da883307364ffc50740618c6e0294224844f08961134577854909de23fc48b88d90b4606bc0a786e2802f13fc224844f089a045c09b813503de0b6c05281bf06ba18dc00b8aef0a9213bc47f890111b224bc0d7865b14461b64370401786ba18dc1f984ff0892113c225857700c2242c48683b10772245c497950505be005c35d865b0a922a0a00bc44909fe113c2bb891510ca20cc32c901d002e2a7c54183552a790d761698b09151a159c4198b2306ba546c31e8b2883df04d409b82d303de2c245468ac90ace20cc41b8b290c6a28b40d7863f076907be09b81350d0a045c27f863703de1c141018abc8e0b18dc224844f089615dc485890d122e24bca8287c10dda1bfe2a4865a8ddb20cc41d883514322f9c56a468585a62bdc55b8aef0dda2a0a16dc135026e045c16982db15ee2bbc54186370ace01844198835035e2c041b18a1e85b70fcc09a8137022e13fc1698449089e0b6c5848a8d0aee159c3da890f106625ec0888df32c72295c38f868485b704dc2a4870503da18dc51182db0dfd1c1609986fa89ff0b4c30c84fe8dff1b7451c46f78aea4d9c6f946ed9076159a0a5c449089a1c94279890512fa54640a5883b15a913a6109839a876b0b4c58483b5151907be0d781ef0dd9002e10085df09d21bdc0058a2326b6080c37d8abc801713a437b8631239e4d6c10186ff0c3218dc2cd8449089e112c1f38567076a1ed432c85751216243c48b897b0b46206c38f800b1f463e1c7b5850109ee3d343688e2d01e637c2005c5e70892112c9528f5100163774773400b8892002c40288011eba338c79946ff94fa283c37dc41703451bde0f684e88ddb2af41da8a7c89d30b4c27491cf151a159c2ef8b088c2b108408581d28acf187435d44e985a620cc274863d0c7e2ca431a8a2c89d30b4c419863106ba2b2441b8b290c6a133e0f58a2c876b1124227844d0c3a1ed4274435d85a61124227844b07e63784957901d250a2c245468aa7022e0f9c3da830d09ba242c48a891710ca168c2d0835506650186224844f089a185403042bf8426511a100c2d3040226ec4ca861905a626ec31b859b089e112c22684cf0f82541448c8567138e235c0d7899b057e20cc41d861f13510afe226844f1232235c0d7899b084a194c1dc83b1076a248446689770e0a) (q (ReplayFast.packedGroup 6 0xfe48e4471da73617549cc47058036003c0a441698ca221cc0b446e1ab0e545a35ad0b3215a207c85846358c6a24f22bfc01b091d0c961929640885b02d401543898f4a044c23e427f8712085c187852700724f4ca08827f025a00aa20acdd10eb6108c385883d1d8620ac3e98070874f1c2c1d6960687371b841d3857f05d20e6c21694e31b5d0e9e1cd857f085a1c9c216839b0afe1ad438282e9082a0e9c467871c8e0b1c14393c2e929c51c1668682ed19b51ad6216857f07361ad43828c3d07e20ba496481df191d1c1635a842d0afe0e6c38281ed03f22f6a38ec1f9187d1c161f882e925911ad61cd842d0e4e0e6c21686b50df607b4382442d885a180438e82030c011cae385883d0e55180621686008e571f6443d87590fa601c43c946019b0a07b463b442d8afe1cac216873525e618041788be903f2336239ac60105de2fcc0fc8d0a8c0336140fc8c16885b4ba4216450d884209f41fc8729070a185408582130c024a5a1c2c161024e0e12216c57f085a0bbc1018d0a885b15fc286839b1b0a10b4661472b8afe4ba468682ef1b0d1bb620b884b2a6d13ce16884f28dc71a044a3457f8afe1b862f2839a8aff15fc21486e10dda1b8c61e81df25d2323a376c57f08521b840f681f90dc64ba45ed46e38afe10a43708945073515fe37186ed0afe1c72376c2030dc515fe974857e8dc71bb42bfc6e30e5615fc38ec1eb191d15fe39586e3073636bc2bf81f7187a342c38e92f11b520074aad8d3711c2358238eccd92a821c72395c2030dc51ca61fc961e8017002ca4046ed9b0a07b437646e187361b8c370953b1b5d1c9ea728dae8e3b0ff46d046e187361b840fc953b187d1b860f686e10e391c8613592e08e3b0e6c38e953b19211c761cd83fd07e60e6c38cc3ab298e212c0f483f30756531c20b955b0ca2068c94b8133011a3c44b2c85f90096201c9a682728dc30e6c37087048e130c044674705a9ca324237ad2cd1c0d1b8e1cd8d8519ee07b40fc8c77182e1c1466186e30de91c166c281f9182e07b463b839b085b4a1c6ba85491b0e10b49788d7d1e1a55b400e80ad1a451be605785f702ca084c08a46f587fa35d2047c3f30756023a376d2e918ed132e181827487fb19449ad8631002e50641fe831e82cf0fd40d9830f02ce1074ab591c3046a132a375c3ab082e23ac4208971054b076ca8581a2853b0a7415283da8dcf17d478846e3885a5502370c4170736068c35ac133016a59622a9c0bd0cf50e6e1cd86b50aa607dc5a1950d17851b660be8671021a4b2a36ac81126490b0e31582c28017230c00546bb889e523a35ac1fd0aa5002e00589248c6b002c49a45c58f5a29422a9c55317420e6c35a863508922d642e281df168518d642785c51686077c5ac8bb30b8a2d0c22f86350bae2e245b583e917711ad62a98bc28c6b0fc420b884d27511716a678bc28aa7154c31a85c48d274dd40bc468d8b024c2a33dc8f329fe4bf231ac1f1073630fc33d86348d0b18743da96388cf7112433d46358aae175c31a867b83ca2f6a31acc35185a213c20b845f2c2a17845ff814717d2030c611811d0156151c83e45c58aa61712311c2ed04f6185a30fc7b90f7607ea2e2c1f1182d154e1cd85530b8a533c30f438f86020e3a30fc1e5192117162a981e518ed169e93f88592595154e1cd950d0aa5168e1fb84ce8aa70e6c1458d868737154c5e0839b03fa36122bfc833106e2a6c6d8457b87f20cba2a9c39b03fe080c5d0450985f2154a216c8330a122a6c216456b821657122b3c4db297513ce3f48ee0885b20ec6c3439b873636bc279839b085a2f040f88c3c873713cc0ff8bc3082e07e41cd8b42869b105c1a6454d881e4b5228ad4790409143617896028a1320d441d8d8889e713cc5e081e5191d13fe42594c089e707b40ff8b5889df10644208c8089db083c0d144e99082187a273d4bf0c5606c4407864509ea0dfca27851b0dce54ac30844cf8c564534942804906e310741b8809925c911960388452803b51bc95794b7026a17dc0578213003a0f1c08a8164871f104c1c788ce83b7193c0ed444f802611f20edc71d0fa6076a226c3a521fd112e426842a889318a42ad8c9a87fb02c410942e380d60b8a1ecc70923350ee642694c8876b3b8429987e483c31af4238400b801607e40f042d38506086a0f0c2d303c22b240fb800a83c3002c31282d3001606b41dc83d912320ed44dd83fd1626077c51682d303c22ca420b86510bda4a9c0a78509154d0ff6169800b076a26ec6eb81df14590ee616981e116521904516863d1626375c4dd83b583e2002a1aec8331f7204420f0c68d05a628b4169835d15920784005435d85a60d72153c4170c9a0a9c2c9435d9082211408843518a9a119216fc48d04d702c405b802a82974d9c2be409d8c9a158c31781b103aa4a5c18f805f079a0272030c2e7002f03441a8400b8016005c03083b5029607fc2ea826b03da266a135c5d5106a18e432682031352105c2c984a728ee17b44d9816f0ace268410289af0a924cfc135414b906a20741dc8af305be2a242b38b0507fa18646f092f10296555216fc639106a0ee45798ded160a1864224844d0896152432d892f1202243427782df06b9112e1018ac2829702940a58a5287730ee41fec1ff136d0ee68e78a890ace177c58243b585a6) (ReplayFast.packedGroup 6 0x21a641b938890b72cec5cf811f170116b605580a91669139e1bf864509ea203c0d8862b09ce513c28d85ac899b20fc06384cd0c56216a432d2e904e1217e5e4885d906e2e9242dc653084a203c8e2852f0d05214641d8d78908f194c212944728ee4e02417c15502a631aa415c82b17fa0474615482b8232046c69647fb87e658c23efc3ef29911e5e41a8c448d3f05540a98c688acf05543e392b689974b8c95b422d8eba08b2229c7b52c85009617c841d07f206cc13e802484ff203c13f42d385a6149a1edc39705fa08cc3558007183e0b4caf54025804a1b54397807100d64fda16ec70b099503561c6830f083a422ca08817102da086c0918566804b0be413e841d07f206c434f82b3045e02bc01283db05ba0354229457b883a15ea3bdc41706021dea3c5c387024514961018b6280ab015497485248f1320d45d3478590762e9a3bdc3a9119d1de641d86da8ed320d441d8cc88eaf0bf43ab95ba8ebf1c9462845258a4a1d2a3a4c23304e5149602a93370a4a57023a2c41b26fd1cae3cc879709b21c0c39d4709800a00921b1c83b06c51b6e41a8c1c8b73045ca81405580aa0b9436d80550e12105c0ff81f9167e0fcc2dc8bb68e1307b40ff8b548db71c2436d872783fe2df238ac1ed03fe2d2a384c6db03fe0b6c04e86efaa822dba36dd5ef00a900f601e81468da302ac5e5436d86da0efc21f45eb87da1fea051c033014509fe1fc827e836b06d4b234243826617aa011c1fd004501de03b8242876b16dc1da46cb87ea541a361c3a10e4d0e9e18183a68d6f0c0c395456590221592277c6290d6d11fe205847e896712cc36842af87de13ba0abc4b302ad06a615781a888ff055423f46498d9e1d122e0c549173914ee41a8d82890b54646594465906a33f2213c11b1a4101561018054865b2ef45c688e10d0d0c8602f85ec80ab57040ff8055174e02745b1883504e10c7e0568b9e80ab55bc02a832084e32e74aa08b74848733ec1768cc682ef4a5c1e4875f063d05ce67e80dd999255046bd407785de0bc465140558ba2570403b832d02e6035c9d7805501ba024c129824900861ff41a440dd8e160e8c23240778ba220cc0018485065a192404e8243275e554c1388f8d2bf600440bb84270b8220242fb86070c16158cb0d8ecd07f60f6c38d809f0a6e03743c4807684e3090c9d79553106606cc29d851d00064e64b2686ee84430884361804704e114ee1968243275e035c29d82ab10121c2229dc32d275e027440488070f2a59cc3844243ab8205ce2428649013a19548e2929710a20ef40b987790a82516c26d86da82e750640b98649252e19548e28851090a0cb429d88090eaa090c3844485891a12140ae832d0d96202432a88510e131c2c23246cb890a1b2cae0446584de09d40228092865b119404e83090f161e3c3bd87850c921c24a4c805504b6093c0368715250214dc19693e9005e181c26d8b250b82010c02f471587465264242848b0126010c59280391e7a00ba384c09d0612554c41985c70ddf07fc1018749174d1196232809d06120ef4324877b0f1e14f426d94570db73c649cc4465a7be5702012c27d00490c6e18d8708865b1f7c37743178e2a1b6c3b58768847f0cb4acd4025847e0c5c01283da862f0c5c1208464904319242f6816f02451fee1f38c0280ef01dc03682748feb19f486347f188ba51123f5c83518bd1836306944d0005028e015842d014517063f985c08fd320d46bd47e5906a34a23f1c83b106a363a3f0c1ed18f51f6e6a18d4108b634fa3e7c3f525691f362fb8eaa8f9307ec24587b68f7b0fd475b466988e21af433445b582ba3ef21dac5b507691ede26a85510a6d02ce0b980b28f4b011c99a40b3824602ca3b1c1b52b590ade26a8537139e0b42059c763016600aa15ac2b7056a013c01946a987f24a12067d26524c644bc91e85730d521e7c067479d85de2df23c6c21706064a2a3c3c5491af11e06216833c8ec71d8c015477d86961fbc1a147778fd21fd41a34775a0b60d8442e92308ee71e1c2ae47658cfa1efa3b1c03309ad1d263a48b9c8ebf17e4051475b8ad21eaa216c0af08591d4603996168e9b0bbc470474781264aac03681d483df0f24a3b8032813b195404e81ef0c0a4e94244c1f903da53945ef4363906a31f20f7c09d03de0d8c3a384890e9719549dd4489891207fc0f6883516bd1d1e04e81ef06c653940f682e50e3b20d464c436383de02741b185d50caa4eec18294d28e1300cc1ed436383da07fc0f7809d0baa2d340ff81ed250e2d541728b5f0a921d0c2e38b5683df02742ea95c0813b027420b8dd70e3a07fc0f788332c2a1d1c1b182db906a2f220f7c1ff0e3a027430c82db0c9a105c2f6816f0b26129c6eb956f05ca2e645df81ef02462e3c05a830d0f6a596408b94f706ea1c2216dc1ff013a0b6c38e474783de164a16dc59305b607bc6eb8b8d0c9a129c6eb8bbd0c72375c9438bb70e6b1524056455986f2156204ec5d5040607fc04e8833106a0c845d3409d8baa07fc101871d250e2e743268735174e1d2c94b81d5079205bc04e8ba50e160c0c3a38b810746085c95f81a925150276667809c8e974a1c5ce83f901ae032c0f7874997021d1e5cf85490e8718e40564737840251bc106812302e6017c2b3c0330acd1cd6190883d174907be10081ee8e4f))) (q (ReplayFast.packedGroup 6 0x9ec176957d02cf1eb40ed40dd81ba307431c8619043202740b38c17180a37044c68913183608c437f8c128463059c6028dc1131221843e386510bbe30542b089312a0a053c23d85ed0f6e187c11842198c720e945f28be104f6086460285d5182e37043e38987131225dc43084e50f5a08c497d81a28463175460b83a5078e0ef42df8c151262053cae983470252083210cc40f061e55ac10c8b3901921f04114882325360b2206ed1cf003a037409a8e790bea4a9c2ea956d07ee07148e782d50736007410282310f0e196a118d1cf07ee07141d2801d0baa0e6c09a8e790bea4a9c10281db05aa0f64a5b4205925a24bc4c189771b8212146a040d583f2080c06a883308be080c0fc80d503fe1e2206ac23103fe2cec5d38ba5081e18e430c8645073608145ce82710a922d8c36087c10f8e03545c842058536081400d86510aa2083400b95a68c8b0154a4c820105360b5a28ac1232af50b5e32682d684630fbc1cf81ff0c8a190428a8417119e0fbc32895830bda51dc068821d2cb208c486993808c8b17cc5a34515882e1452320c055054f18c4a4682a7038d159623d87b688d7175402a41fb8eaa13542b281fb00ba11acac042eb87be0bacac444f38d0e370461f444d8a922eda09cd1c5084a0e9409c81a3046a3e7c22687b909e50f6630f865b2ba20e942a19457276a50349d083d902ba4a520edce412b26069a09cc42503b6113409c86c68bd7098c1a445c58ffa0b7e8e795b3296d0b5e2a8812305be559439e872d05ad0b7e318864d09aa048c43582df0a710d960d9880f084a031c5f391c506ca511a2d6c64102b21f1c4b744d387ce31fa14ac3e712ee0a5225bc4d308b212da2b3c41d06b514f61df811489ff40d40c8911286cb1c6c1b244dd821a4df2265c469292e209a199c33308b6230448384dc89071f0436b44698c7a159a1f5c3bf09050dfe31e847f0f8e0554265434d8e0200ba17fc46d0a1d0b0e2029146818b4ba464b4023825204e40154011818a008c2e6837f109e549c1bf884f00222ecc5d885610bd62cfc0ef8b550e562d9c053845f170a03663da94a929de1a8a008c37f299e0fac008872b058616b40618621109e155c97480d916f22d045b4840f035a1c9431182ed04f655f4458940510c6117c0de8329170d036639595fd109e10a42f0845f069a051c2a3845b0b8a41f484e926d2cc211cc2388831001242ac34d86bd2152500440a8393244500461bf884f0aae4fcc00882ff09fe14f43ae80d9276a0f643cc401186fe213c9f994cf00220c1497340118aae11a406185ad0bc22d4c2a3845b213a11cc238800f002219f424788a087d7533c1f5872b108a17cc43943eb908a0faa2f5d4cf06ff2edc2eb837e8a7f14a4a27437f873621345de861b0ac20dfc5e4863d0a7e0a2c22f8b47171a17ac0d680a90f6a047ca54887f1106222446c890f130215f426f881a8a7f18f4426933d16ba0fcca648b9702b214fa1bfcbbd109a1064322837f09ce57cc1578b47267a2e340a380a91bca57f43da83e9023e1a6c5b7939507e241fc3f7843e8a7f1f1c2b0861b297e045c2f08b5308b614fc2d244cda59e52a2234cb5703be2d021f5cb4903be2d7a1a6cb65167a2eac1f48b8285870fb41f58b3480773704949929e8047031416180230b9a2e7401d8ba7099a0d342f08b9b1092175c2a385572a524fcc59d80a908d2035c35a85330dde511493f870b0ee91bbe5ce8b9b173e116c2a3909d24da19a442c847308e2011c35e8009170241f419890ae8d6b4ed41c1848f0f321e4437482ad0d6911a6234944a8b8b42cc93f9244899b2e745b180ab0e4a0d342f085d717362e7c09089091166188c2e2434daa1a4e5a01dc843007654a49cb40238586031401181f72a1a2cfa011c5e12a1a4e5c02b88490bae1f742f0845b1e1a0d3441b84cd0aae4ba42a38023060647ea266c0c30b5a133485187252cc242e2266c1f7166911a6234945727c22282196c725065a5462219d4672a310cb675d897c85872edc5d280c50dde4f540fb8b470c560b0c41683f9250a2df43ce80af016a133c20082c1099a2e5c31083c71792217c2198dc11786171c39b832c88670f844c3898f12ee238c40b84330f5a0dd41bb8e3d17191f760fb8b408ddf03149ea8bb7174a07dc5a386ef1066217c21294890fba1332377c6ef25d22df22e2d2e916e9129e41f80c688130bd4266434d83ee2d22062cbc50b8a03141a685c5018a2f145da8b6d110a20cc4228bc708be2e2c85f80ab07d61c9431082ed04f6188c207957d11621ed443186511776129c5a281ad037a0ca4a0240c58b8a2f145da8b5b274a0fcc20480c516d910260d7872501560fac42594c92a3a2e545bd840904f603341768623280a22ac44588b5108a0b245e383570d1517165e28bb5174605345a8889310d23c345e385c505de42fa2e2c88516da2e8c5ca862110f22e2c2e28dc10e6e2f02449cba3083a3c345e38837110a2db41fc802516f619442bd92970bda51dc5dd80d102da086c216946f03822e2c021804f05de2e8c41b84050e460dd41819514910b550485f45c5930e25dcb2785c526e121e61ff83e106ee10cc39188df1776260c6e085c717810c86326832090eb4ba45a8472b909e07d229ec6430aae1d74395853c90e72dc45c78b4907d22efa436cdc10735) (q (ReplayFast.packedGroup 6 0x54ec0988101191904c62f382132a761754075810107c6084c36e8131087a2d4c2a580ac887b07b463343e387c654ec10943e3820255fa109c5e707c6080c0808c490c76084c65f80eb194a2d4c2a280ad0bbe33021ffc1ed18e90f8e2ea83e3040604042f383ff2c422d4a1ffc6370c7631da1f1c203042604041b2c1ed18e50b1e1ff94d8842704041098293840607b4624421383da0d9431880eb042615449ad84d50526080c0808c6307c618641638c750b9204dc2ee8c7716a618dc2a580090cb624bc1d68977047e205a163c101040603ac1b2821318c64d6c163855109aa179c5a9854b015a558c76984f0858f15c42a884d50c62514c435850f022e53fc16384910da20e6a109c1ed0406084a1b2c10117a5084e0808c7a840b0c341bb95e08203177c080417387ba0812080c10102e60ff410992e909d23c3421e8d9d2a82080c6604213a5d20154080817307fa1dbc274839b0c6e3c341018787015905ce1b292e9020219540b983f30e3105ce168817306ca4ba4109843d00aa556c2428cc1196e0f841778204890b080caa08d72887b080c67a421399ae367caa08d0882e704040b9836525d20b44aad80550406084c2a48e0712ea260c6e086c10dda0f02109c74300a905869ad843d02c215ac109443d884218542f68127070a17fc29e417386ca080c21e8dd7253205ca21ec20306ca04041cd863725d2015405685491b4e1bb46bd436587fa04021a1c11705790b8e37a8dc0858730746e08c04840b0ddc161410183f20404102884501d60fec170c83d06c90816102829da5d21baa080c10109e654ec61c4101853a54ecaad829d1bae4ba402a82e10202381a14ec29d05a317541cd429d85c6556c21e8dc1130e25dc9748e0700a908161018c1a81d7186418e82d101d61a8c97495c081d70b440f6831d1bfe12148e783430dde081414180eb053a18dc36b892f0cb6152437746d7915a080c3118c488507473ca5b95d10b164abc2fa813507ee0e94211820b29fa01040608283164a3bf410495490fe64c521a1c31d049108160f682d1090a473c377831d0dae0a7407583430c7252dc05281351bda0fdc1d2820508ae434c2f387ad04222d4c2a5865b125e22b448696450db51bbe1018c728db731341758c74840b0d0c31c82048daf121410581ed05a20d0c31c91cf0baa0e6c102c5e716a6152c32d8203040913ce0fc820318291216168831d04922f4a21ec2032cbd0d0e1018c7c85c707e41018c1c85a30c74168843d0d450b4618e824905a10b860fc8c4485a307b418e82e1239e54ec17180eb05a2321a171c03505c31214abf4249a5d20152080c975130613ca035c2fd164a1d5c080806b05c60b841e382490685082e09a83f703620c3c20d820b08ad1b462e88c708d8f1b445eb8c4a830352dc8e7858b2ba20602171c2fd05c51b066bd8dc11a8114ee41d853a86a313541a842478c6211dc12346b5906a1e12033c80900cd082e3e8820a8d4b20041a446a380aa1a8cae0421d843a0702351c1ed03fe12145ae46458d0219f43f345c5901e193c43844e590762e9214ec29d073512b602e886a853b175414e80552bde1d2a242c30729a50a761cd829d08d5119602e8790853b015414e43578aa2545a16ac83b18f50b46aa08c50854b0294175429d8ea6570210fc05501d607b462940eb81d601540f6823d055e317c31c87eb043e0a74a728c5c853b473c62c8549267e311a11ec1ed0406315a118d2af0bf604d40d8839d07de104c1878069053a434a10fc1ed03f22f3204dd5d9013612b2075c0550e29035641d846480ab080c02a80d501d63384a9d8ce681d708c4075801d043d03ae64e80eb19fa18e411e8cf30a9220d499f423d8462473c10fc1f917e103ae7868cfa81ab035402a872681ab015406a85f303fe2dca06ac055040602360ff8b7480ab023406a8055040603ac10f82a5047a080c69342a580aa023406a820301d6564410fc833043e349c1d592de843f20cc0fa87e481d7023406a8055040603ac10f8d27047b0fc442094ec843f3c34075c0d5011a080c02a80eb04da349a075c08d013a035402a820329ca34a4691956d0c3208f49438d1f0a92196caad892d28ca344a046c0d500aa080c0468833043e09fc6938653254e25c421280ea843f0354046820300aa54ec4198a9b0fc903ae1d582a4811b035416a805506ae0b441fe867f01d6194420b95370756195495386fb02660234b2c85e7009601342ae8d91100e1ff43f98273247e4884898926124d600340ae8361043d0f6605480a719510d5e06a953b05ab01541018ca505da09ec16a89731a3d0b5602a820301aa0ff411e42d183f2300a13fc8351a79035602a80d504fd0b2e32883f31256005cac1427f83fe2e32138c417119d0356101805501aa0ea410180552a720352137c26f0d4a1d8211ec1f917f103560ff8b8080ab08f406a813900a908f606a80552b0a015406a823d061232c44b884250f4e068a133c2d1113d08f678680d480ab035415780d50ca6109440781b327324714a23947707ee58bc0688055043a0704138827f28de069c13382a1108e08f43be87ff17cd09c6338858b090d03761ab82ca81ab080c06a81f901ba08c620b95330df61ff497d4219882e54cc1ce92af003a17d42e2958281bb037436d83a5239e00743f4876903b7) (ReplayFast.packedGroup 6 0x32540058d0f001602346f08d8a811b002c066863f022220cc1f3808d00aa0eac0308e0712ea222c94f8d65082601a4174800b081a06bc4ba8981111622d40e7814f0766236c13d8cdc811b002c0668111106601540308e0712ea222c94f838f1ac901860058daa80ab002c6c540358222002e101800a804f0e9410b86c306061c2ca6b8284801707e40058027006a07fcaf78b46806b009c0059398804f009c01a802725d2034a013c027001657bc0ff874b05961d2c124839b00aa1134110841707e60cbc5de402781a6002c046809d020207fc05692870a86028431c80c70a4a0414077854b04f6009c5cd873f09aa0184abd40ad83fe170204ec00b01a601541f18101013a07fc0058243018e02b413f8b9e815b002c05086390159027600580a1018e02741fc839b03fe08845cf862f199e04bc9428143041a15ec0a7940b00f62e4418695e106ea0b72050c0a103fe2e9a080c1ff00162e92069d5c10017002c06981b7018e122408040d383d2031c0809287001607b406994e50a1d034e0f680c702024bc406994e51919034e063810129ca031c30c8101013a0e6c31b865b125a260c11081ed0142319c1188c9905621a1a005c2ab01a6539c06382ab01a619543028101013a0e6c0508055047a304c398800b0a96599c3288351254e305437a82c280170aac063810101a608f45f880a1183a02741cd863713ba186421e86550c0a0154005865a847b0aac06980c70caa181402a8101013a0e6c2a482210bbe13ca069c0c7020202741cd86370c3202849789287047a14341ff836503da1524069423d83d2031c080809d07364bc494382af03da0fe431b8619014231cc1ff823d0a92158420782210cb6318c496892f026a52dc9578983121a17d42fc8c930676115c39f87ad10ce15d42aa84fc855f07b40508c7d1b0635ec02a854904410aae1558c1a81a7088432d80d3125a260c64942ab83d21f8214ec3bd0bd9090626a93be81a7143413e83f903620a7463181350716434c002874480e30fe40d880d30eba0be413e841b0daa1194120870900e20aca14ec2f700d10a3631681fb051a51aa149c5510ca206cc39c848d05250a36a8b835108da0a32149c7b70aa218c426a860d0ec6122c308826b0ad212b2005c3e7081e24b4497898312ee20940058822851b000c109427f89aa18c432881b3174a15440fd85db2af6000c10980b705fd09266eb8484836f031c136810081d71c4c31a400b8f861f143a0881710321ecc00540a1818e02840db80eb082a028406381b7107a0f8c0758237a70e0f1c43d83a50fb21f4c8df823681ab0fe421692c28143028406a82030fc106de0db80a1814209220dbc0a101aa080c0f68c62814306dc786820303f20282110c637015b031c05640a181aa028460d41b7814203545e940a18406035406381b70c96027423581010c6257042129447238a51dc00a816f04d6514c1108563014108860638101063a4c842949348836f03541cd864f044210940f491c528ee03440db828d00b60fe412180b7002d090e06381ff10ca14920dbc0d50736088478691c5288e07a4212864f0c6e06c440782430c624a1c26a85c5002e06dc341847d2a4202dc1a086e32c51090e06381ff089a0c7a110c63701aa031cae08101250e4bc41b2873507fd07a60638133020105fe2a8883d04850526087814881ab07fca6880d509d2031c08088452671035642084190ff6031c0809336818f08840bf87e302fe07b411080d51066031c16a417f82fe07b411080d504920d8a0bfc83b106605fc0f481ed0442035463183e3074a20cc13f8fb910f60f1c3f68e4084ff07a41108bd284871d6443d87d921a21f4c02e4221844257d4419824303da117c38e4243855e08860f695f501aa20cc13f8c67018f031c3b3805483d3035441992b100a903560f480d50fc6088406a81e903fe0b6a110c0d503d220cc1d5822120e207b438e422181aa07a40fc879681ab07a4afa80d503fe1ad206ad5f503d207b41b192e92bea07a40f6836305260354099c221024e090c09980190859088639481a3078e0fe40e086f9250904ce3288133024e090c091817681ab07a414995f501aa1da4176827b03da0d8c2ef853b0f6a55f41fe8220852707a4afa81f90ef10a0617e870b258d08863f48839107635ea104c535288907a614e8293101e0c7441986550cb207b40ff81f905aa13942a2865317ce031c21293cb238a0ff418d87d305565794428867f0ad61c940f48077050208243838221075a578a0f4c1e923f10c6e0d983f928ee1ca41c2831a853b1724274829326760a742e4c2930b921b743a545c9852655fa287c549190d0a4e4228f0d05265702232c2f925a10a4e419870b0baa0e6c32b8f0d0eb23ee443d87d90d6e179c5e9883b077a1f4c1498b53038a0ffc2b084650a1e0d92232c55108c915be1df8e5a8ad720ec66345459076306a213c85b084e14f608c811d1829025e3da80968a1f116c27844fd88b62d4a278c7b50ded12fe221880b0f350d0e1a181c0897715bc03f402380420e8401186ca83f715440fd42138ca2084a1eed57f26b90b1e1ee82c6848f37b4123444d889a0042242c3f30c81114e30e8452854f0fcc153421f843e339221ec28902010f8e18e86a2856f193c15b4213836612ea098c4bf09f904062ef81ed0426))))) (q (q (q (ReplayFast.packedGroup 6 0x2c046801d00d2331402a80711aee058463c800b1a8a0c343ae8ed30aa2363404d88330501026e45e85ad06ea08a417e870b04de1e52038c00b00e21ed409b4071801618846a28df312ea260c17e870b25d21d747698c791b1a359c3e38dc1106601c2046c01d00760152034c00b003a143463c8055082a14246c68d770c4201a46a2875d011a1ed404e408d8f8e104417c83e7026620cc385807182b20c343c9871f2c7225d444588c5253e4d5c1af4069803a01c402a403b87320bf41ca82330d5608b200ec5e50016023401d821f239e4abc68085f50c2601a462d92a7043200740808cef19f2328468887c71e120f84392863d106e4ec44114069801607ac67c953b1a1d00ee005808d00d2026c01d82190dda34e201dc6dd037254ec063800b022220cc64a8687019a00ea063c00b1b65026e034809b018e0e948e7801d255e184c080812702ce0f841778143106e04bc099d467102d049e00591cf1aee076c6624101874a00748e284250d1e0b7c3dd8266818f002c04d808d1a4a031c69d88370266040465640c7801610941fe81331a5e32b41ae95408137002c034808d024e0fdc09a83a5013617a40e294b7239e029406381eb192e321441b832d189e1c2c36581a90f79031e00583af18f236346bf81590c7e03343e38561253e223c43085a48137002c0468069024e0e9409a83f70b360714a5b91cf014a026c0c08f8d035602443078b53018e0bbc0f58c8b189e321413d86170e4a2372063c00b075e31e46bb8d7f02b2033422d90c081370234093814103d6026c06341418016362c04dc83d046d01a6046839901360fcca64841300d2212c0698135061e434c3bb82452c4d034e0058d388137556c005808d024e0c3c04d91cf01a607ac6428c97106e55043618c4e81a7002c046812702820fdc09a84570f5a026c95786130bf217d4a5b80a5239e17a41cc8c791b1a35dc6bf80cd0ac2187c43385430aaa2d4c22d85750bde244444688af0d16188c0a780d31989026e1fb813507320c3c86981b1210652dc8e7809a824f002c04b8d24820355041fe8d2e815b002c797409780163192046c5e50016025c0568cf9024e33bc0468d11106e05cc6e082f1130e32844bb92f11c0e3412046c00b012e02b467c81271e120c74b2883e7011a04cc65082f107fa3404310872529f620cc42a40ad8016025c0468de1082e341436e8d11024e33bca9b883305c5025e005809705de040409380ad0bbe36b46ad883702e502b605681270202025c04687b507fa0bbc0a1883702e604ba0a1c00b1b4a565c66f410182023c34046412f80163554aa08cba812f002c080808d0dda04cc66282ed04f6177c6bf87b52afa025a093d55b01190406005808d024e10a42f4800b08020ff44759447238a053c064811105de040441988e1058e237c45a88c512521f04770873f27c636ac9788cdc824f002c04681b9024e17a40888de11066556c343812f1b82261c4bb8e0700c104be0058111106604cc66f954107fa3692093c00b07fa1b746bb8035106655040998cc48203002c08888331aaa55040998cba815b04cc046409787fa35da046c1012a1a177c00580ad18b60234177810119161ed404b8837192e049c627827b2afa05fc6424127801602b40468101012e20dc35b8c96812f002c645856118b60bbc20188e10e46381c636837512fa22bc04b8c4f2a82321431882bd022e0cac15281c2812f002c04b8c8a820f20dc64c4101815a1794063c00b192902b60f5808c8143002c68740978ac20fe41818107012e10b41a1409787f2049c0b180d30381023604b950d0119025e04695ef0016023463c8cf9035e18fc066840d015a363404b8cc505da09ec0808d4507320284aaa8d7f0ac21ed4abe8d770c62514c0e38117077e0ef4097861d0f6a243414a8455096e15f2050c00b011a31e467c80cd015a363404b8cc505da04046a28399018e028409bc5df1afd02860058631014a33e406680ad1b1a025c66282ed020235141cc827b081a18fc2b087b50c3a0a6438f80a1022e049c135816b026e261c45b93e305921cfc114855106de120c8684137921a15e2050c27b081a06bc94283bf077a0284097c88d116e56ac0e740a18c3a1ed448680a10af1031e00580a519f2331413d82ed18f2103406681af07ce35dc7c687252afa50143da8323065235fc09b90bc812f002c0568d8d19f21034066863f035e0fe40e292871afe35dc04b82e9075a031c446929f039e35140a78107025e070408b8127056a1c7c269412f81a6049c2164107810e041a069c3f9250a06ac2fb808728aa10b2063c61d0f6a1584063409780160fe40e28d7f0c3a15849438d770e52033431f81af0202351406981c1022e04bc04b861d0f6a1384271814b0d0904be0058d771afe179c6b6847308b60c0c8474101881a06bc1f38159061a1f1c94f950f111a2244447885311722324162867481a7034c0b1816b0859034e0058399014a4a1c6bb83f9038a35fc069886f0202049c21681a50606041e11c96228203002c0d580810bce505c08340d38c3a1ed4063c90d12ee115434284df0ae902b60058cf9081a033431f81af07ce1adc66282ed04f602b4429830b061a35141cc841f2b1d02b6005840d111a22dc94f82cd21aa3512050c27b07ce22b4192409da5e235fa046c5e50016) (q (ReplayFast.packedGroup 6 0x18a4a8b42a799461c94681428ba2f6487c0c4912e805300a4876859084e311e40538c32848b1d7c643421f97da1c9461841f582a6055463741c186f20c343da88be82e307d401a40fb848a156410f40018ef6000420b8593104203ec02180412cb103ee07d83a904e103ee000828b2c6a0a9c2c984171042375c0088439060e09f433f8255009217442ae80fb0106049a07dcfe501f64172040c307088100061cd801d0102595477c877b02e20fcc16586510ce200040e0417181020e6c00e841707e61a6c495948b0dce17b2040c4171a560e6c00e816d02e247041cd801d02da05c4390801105160204b2c842d281a0e4c1d8827d0cfe095627f819703263fe2040c41707e60e4c21f884b071e0ab41798171073600740b687210022095404081972ca50956145839b02da05c4390825505e60fcc1568417087e19fc13e843b003a0abc07d812300863f92157d05d0086093c9e287f3044d0ab60b8839b003a05b4390801105160e3c1d8827d0cfe157409185230a52124401680510086013c01a83930e1e09cc1b387fd001a0ab4157906d206a406483286cf09810abe0cb9225241659d490b42ada0de065c9154001882e560c00085ec8193194420e820f0bda4a5ca3b814f02da0324091814d07f251bc2bd842d03f208b40e0811d0ac2327c15e8453009e1c7c8d1890b056a0ae409788b5122e0ba413c863d081e0b3440f92b68557107410d8d2a854b1c1c1a642958c0a2a6c09742858bbe0182141c3bf2891040e0b5883702cd03fe40f86cf01fe1f2c33b866d129e192207fc6cf12ca249c4a889430cd61922069c28301a6040c63380ff171a0a2c0fe8d26850703fc5c681f118050a06313853e8017002cb0540118016004213fc00b0bd109f600595c684db002c5ad426780162db2124c00b16f509160058cee8487002c606423d8016346a11cc00b1a9d08de0058d448467002c645423180162eea116c00b1afd08a60058d048443002c61e4219801636ba109c00b1909083e0058ba28417002c6bb4205801635b2101c00b171507fe0058d3283f3002c69241ed80162e520f4c00b178d076e0058bc4839f002c5a241c580162eb20dcc00b189d06de0058cd0835f002c66241a5801633720c0c00b19a905fe0058bea82d7002c60c41678016310a0b1c00b184905860058c2e82b3002c600414b801630da0a1c00b17e905060058cf88273002c6d141378016310209ac00b1ac904be0058d8c8257002c68841278016365a088c00b1b31040e0f28b8d01ff002c2f28d3881fb306c0f38bde819735bc41b8d9a8123035c06881230196016c1fc858a810f15dca6e857480472044409802e800f040c03480230e5e001c07481248047021c1d38123001601a40818087074e0c0c3858023015e008415f812501fa306400581a3024658341e38091025620cc05285bb1afd03f600581f70606001c11783a700d2040c01180af010e20dc07e81a325d2084c20e80d9186e1d3406240fd800e0e9c043830300d24e540d18091877a46ea003c00b074e1c2c0348103004602bc04383030e3e1cc41f38007012207dc1bb8c0d083a068a048c00b183235dc05481a302460f1c0958d7f099a1a12003c00b1e864e5438f83ad012207dc07e8405022230340038bf481fb002c41b881912ea260c205811117ea4a644364091801630646bb80a9211a426c08280ff21323f7c07e8091212a35b42918495212d0446177953e81b3002c67c81f717e903160058c0d03ee3512057c00b2ae90236039848e810f040cab4839b238a55ac0118069024a02bc00581030046349404380f9001601a460c839b0bbe35fc2b080d8810f002c081839b00d204946a287c70046349460c8303010e177c0058d251afe047c3da87ed220a06940464087801643642ef85e701ce35fc815811f010e528488340af801607dc6068c01106e002c1028173029e0bbc0e9842117e9008e08180690c0a04e4011403380161112011c00b0206008c18185e88047002c08180690c0a085c1d08033022239bc38583a71cbe535c01192ab041900ce00580690206085c05783a10bd23ef4737870b074e3774a6b802300664a2c0628783219104960058c4303ee3632081d4e504da040603483dc819b002c77840af80160fd405783c7041e0f2403486052ad21dbc2f480c586061e348f392be815f01a497595670c0902766ee809b8a5a16c204bc62b1cf1023e00595c2811b40a407390d6810b002c6628d772a8233e2038c50124fd01ae0058f2080d30074168403b906e2382013c00b07a9007600e803b004e0fdc9694027803a4ba400580270076551ca5b91cf0b16574403483a5003a082c09a83f703620a0ca7e85e9281a01aa034c3a506260492013c00b00760e9400e9547026a06c487f94b7255e51bc05785f50bf217ec03480270bd101a613e842302063ea4042932f055a12ea01dc5e50016007401d8069011e349401d801d25d2025a034c00b1a7200ee00e894500160074034803b106620dc0f580c500163b4c088403b801600ec034801d00e202340b085091e4a026c6368c4f06ee0bc439185df1915026e0f58068811b02340f58ed325d2002c6368c4f190a10cc64b408d80160f9c286841503d6325c6368c850c4204cc978963c80e30074974800b077500ee00e803b0016007423085e880d3) (ReplayFast.packedGroup 6 0x87412682a305420a7c01c834b100658320b6c41d0a4e17b40b681ee81bb050410581af00d6188c13d8015115655f430089170f5a11a411b841d071a4a5cac9878a804f17d4013823701af05349538604804f05342ef814d00aa027c419860502d60fb430985f50c6608b400a82950c0215841d681ab076e4ba40a08f0d004e00543008551029e1c2c00381af00d6029c06e957b0f6e1e4406b85e70e3e123c14c86e92bbd03761db87c70e7e209c4c4898b10c222e406e85a483574ba40a080150c021f1c78680270aa2053c0d6870b000e06bc03580a704f65014429871f130e4d120a7c0151e1a180431e812e813f027c302814d037e05ac02a81d30c6608b40a780a70369053e30085610bea4a9c11b83ed0c2617dc2a88f0d025e18f46e087c70266261c4c487b5110221840fc81bd074a045c11985a10b4a11ec0a788a12c5a06ac068804502c9074e04f8605029a01543168007010906fe04f82ae836b001c0d7409f80d2083c0da812f013e00549cf409f841e18bc11686310bf617d43009509066a08dc0fc83f716a2021420e852728de4a5c2f6809f043506d616a8b5082ef062c0c890f082eb175c2394171858e20bc6a9415d83163fe2095c585028d04663ad831902f1044631484d5070102169748084815702ac053816082130a2413840fb8da650d205cc4270a7a2fe2059c0d302320ae204dd39d00210226313945080c351149d1405fa40e484c24b903080bb151c09c402fa23a06248b2402386f60df411e40158046175400a80110ba202cc00081770c5e0572013c0270282103c0974027880a10040954023802a17542e880b3004605d400081770022171c08840238c9a02cc0118696802b0054059864d036613543188551005e20cc02e8611004e15a417b90d080bb02cc31884d5002a008c326860910224bfc05880b700be06d416b4027802a1d543a78551016618c426a864d03661d8c0138610805f00542a880b30c6213542e8864d0366000c14987630c221d3c3aa80278ad2017401782e905ad0056059800102ee175432681b304fe203c21282d5002a55442e383b5004e135431887630b6617140eb96050ad202dc15b40278022009c20080a0804f009c069803510660df43918060804717540bb85c70ba2008c20e83bd0166193404d800103aa02244958016813710741de83270002017c495808982220042011c1090092014402185c7016600042ea85d10136203c2fd80b904fe008c044848b01f64c140e940238dfa1c0c011409b8c9a4a5c2e885c7016600040bb85d5013618c4008815daade044608881fd03f208b41058237061a0de416f409b8ba204240288043016600042ea864d0366026c2f685af0b660904297851d0022227c13f870b01c604460fe8204821317540bb85c7064e0c8207dc48b0a46008c4e787030022216404181091bcd02e6001880f02220812059d56f017202cc2e3814a8167175405982be8173175415782dd0166004405c8833023a3d0c1f381bf03e205c40e0817f0e4a058205cc559037d02ce16e83e7055e105c0bb85d5036602cc01a883307224ba407d815d1c0e25d40df8593061a101c2ac8821039e06b417194b904ce09e41f883010171057601a88330722018207dc24901f608a2059c15d055e105c32683050e625804059415d82ba15441578307109612fa0aec2af02ee0b942a88845257a105c32681b305ee15a4120850b05fa057417f91b10ee20c5c1d4826e85ff0abc29983071fba4ef43bf850285fb0bdc2b487b70ee21db42208443077e1f5440287aa85cb193440882e505ef1cb43e4805c85cb17ec20b864d10d60d5c02693db252d0b760bb81590baa07c410142af8baa0532059c5ed02de02ca0ffc11b03fd02a605480ab02fd05de0bb82e502ee10942ea864d05aa07f40a682af002105de2ea8177082e0004947830705ba07c40ed42dda51e0c1c09b41bf848607c40f641778baa19340d9814d04020b7409e820d0246017c94b84db02ee0f340df85b285bb17540a68e7904fe18c400881fd05b90bb66f6814c85d311bc3e6408f811e06ba171c3e5035a09ec053858910fe52a2088c83702210b7e1f387b5023a0cca16ec5d1040a52640a692e90e6e0fdc0568201028206bc16d820b12560b5a16dc0ab0e4a237431142d59e1a0152168c3f506261ee41a242cd984e07cc6b742cb8b1e1372162c3bd25d9038e162877506c2038a164cff11fea127c7fb40fd81fa07cc0ee8c7a858f20bc0a88c82858b1dd416284a109264142162d043093648ca15ec5f9294504e615e8c8702720b0e0f28010857b0af46bc8001186204e415fc1f100210af609c81fd002104e62f281388573034c08e8c38856b0fcc1dc42afa8ee091a153c51d0d0505fe5f6817f054e0aba158c84d08bd0abe2f28b34854f0a9c0fe8be4854f05fc427963e846718946e08133130e1eb444086990691077e0a581df046506e60dc81df02fd084e10981df02c1021e17d8307010e028214bc54f0c521b8447941218a6a4f841e740e58cfa0392043c301060e0bec174884d194610ac68182a7055e0e6c1d485d71a0e021c2f08cfe810f158431080ab0242116c481890909e2243c45980d3052e084404342af8856340c05585c30b96341c67f812112122414459897d052e37cc34282110f5a034c1d4954e855b))) (q (ReplayFast.packedGroup 6 0x4dc2052cdc1130e22b41ef81a703460ef41e485bf019a04cc3d6931b068e0844094823505d6059405284d6818f0354a2380c701d2097459242b9a43e481c0e89212856f1e8c40642af83a240ba151c01504410a861838032853f418c0e99256853757bc07a42998042004c2a940f580660044364803300ba00cc00893d526a203d45a34127903a00d614b8035107e06aa01ac127052e2d441368845006a07ac420820e824f0a5c09391c5002218a42238529094d0a5e5e48297109207a214bc011085607a2085c41d0216185494b860305a50a5602a814c852707f40a680250679008e011823706f207e212cc25910e90a160fe814d004a39e2141c32b22650a06405900484fb01cc1e7427ba096073c82b4279a48649540e9906084e341540e7905e84df01a4302424d80820114141424791e2091a124c12f0f8e08da123cddd06dd09062ea8678847b08f42e684bc847b1c2c0194239abfe5102119c5d70bc253fa114c01f0a6a1a4a10ec01d0b9e0e6a10dcc8d043657bc63a421b83ee07f45ec806916ad086637285fc84272f3c3da8bd8841b05cc05040578952015a102c4ab00ad0806251805683ff151c02b41ef8942015a0efc49f00ad076e24e805683b3126c02b41d78932015a0e9c49700ad074624a8056839f124c02b4115894a015a084c4790211024600d8114802f005c04841b98172216a051c4c5014506de0c1897881f7018c07d419f833e0b2a0d6c76b219506062de8388829706140c9915c81b318ac96580431d9903562e680d48047008c0d640cd8c3a18940a540c38bae198432e924c814700442ec8830810f00042e682b502f5020e041805680bb112c008405580d2179c2ef83a50302015c02a805d0c0a028c05382db01b101769468213036e033202acfe303020154061805d00ae028c053854708b61c9484e8773213d01760c0805d00ae021c2f98213036f0b6c0ef405d80ae0154061867f04fa157402e90aa8303015c02a80c302fe06e40db818103ee151c0d7839d07de4a34a638fe3213a1e3c2ae4181836e116c0c041098212334a0b1c3d902c507160c9818d21e9017e02f8056838331ec0a98d8682c3015c0b0919b097102e60c180b8837f44540c89038837b4a5c2f68683037a0bcc28b41bd9df21a6c05e405f80be5334816849b240906b60f683770405009e0fc8601004e04ba071c4d101c6015a0d2c41d016e0d6a09bc14103fa092206cd2e901b104d622d8056824f3c3401940cd810e38a406640cb8b021f3202bc127026e015c09380cb0bca0812093c127034a21340d5813703e204d20d2c5e50201049e01c963f024d00e6426803882db039437187e6826f032c09b8b53000254346b741378066032caf782048243153c14b9441024236e2065c16d08522d4c0d281ad175e0b342048d9b0196175c2e68d931b2a542419a81370b46034a0d6c5e502d906ae2158010834b05b45a984ef03fa1794008416d83ee05b4034813482db07f40e2416381522ff20b0c2c902c24474252911e82c3128c250912e823f3f640c590788017002c0e78203023e08c2005c00b03fe056209ac135184e05b4afa8c10826b05b46088163026a2f540d28163026a2f540d58c2302c230a40de8b3d299604dc6e0898712ee381c0d641bd82c606ac6118335035b175c610416182da30440b1813517aa37940d58c2309ea058459e8335050230820d5c5cd02c506961588bfa82db10a402b81618bca058a09bcd51026e34fc11c8b530002301c0f88b93082e213c39584492a66176465a8d491a2a0fa46a5413783fa07dc5c98069180d04d60e58b52823b170c239411580420fdc123858b04390406af7803281bb085c16840d5aaa600ca064c62b25964a14a22806d03b1031ea238075238902ae0a683f7015600440fe802516a239e409e812d018e05340fe80251cf204b41fb81c7085a04f45a881bf0419031e01281c71e2257441068015265502ae0a68b51048e0a6c00d855109aa083400a80170ca24fb429c40a7829607dc11640a3841607dc0b040a1802a0e6a04fc063254203ea02ac0a9015606da01cc84b006701541d68033006a210401c40338baa086400e80a30066021c06385d50432007405180a1013e04d401a88331b82261c44081371c52215c06981a5014e52a414240a3818e175410c801d07ba027c09a8035106637044c38137035a09fc064809f026a4b2494683f10145032601a88330baa086400e81370c4a0fb404f8135018e37044c38977102e1eb413f8435086e032497581a4819322040d6840b04f6029c2a68853037a3a0c06940a381a615340d2409f813e01560ed81f103fa4eec09b800100a9027eaad8100807301a401940278d2a08da012c5f50c260154013862f0c6208b41058069041e2d44786812f007207e41f3811d013e108447285ed004a08dc1bf81c10c021c7c392816f035e0be406a4025aade00943008531035d027e11681f9041e027c11b956f0c02327c0518725035d028eab786010192050204fc37f002a180201cc055013e20cc013806916a23c34097820f0c6218bc11685fb0bf217d42fb83f725d20374a37816d046e00e41e380a3040204b408a860103a2132c39f85b50a81028e2fa8b5128de17e40d581d5014606fe03d8fbc8357048c5a84039a8de4a5ca3b812328de0fdc0108311025a) (q (ReplayFast.packedGroup 6 0x1bcc0034069a2ca45c40e8917a80ab07f40f28c69004e31f434a8c628067147c9954027820e31ea012c82d000d008e2f0800680431f5cb0c4017a336003ca564015839e4022003c101000e07f40fb80a100d20152003c033004620f441980070ae204bc00b80ad004a0054135401784d600cc011883d025e20cc0138069002b015400b82370066001c00a839b1b82261c4bb8db50e3e008410595190369009e00b8033107a20cc0508015004d008e0528025004607f4050402580660bb40034023814a0284019826b002a0e6c00b823702aa3c34124812f029e00943858007004607e41f3830d08fe4e9c46388cb0e7e25dc48d887d014e06bc18194a70f321e4c739820b0e3e1cbc0418621103606642d282930f5a045c2af80950b31029e019826b002a0e6c786812f002e08dc05280a103f211fc465891b118e22b4011830d274e1cfc20581550492053c328814d04b20504b2086230be2082c2b285a8814b00cc2ef800681430a6c050826d0066005c09381e903da083c41b80a504ce0bc4055820d0405029601980a104da049c0f4820f106e001c00887310041028614d81cb16a1000615080a500ba079405382a1014a017405b94bf2506028400080bd056a0e6c183817b016a07d44269014816b0c0402480b4817b0c1c15080a5014e02dc180805d07364a0c27380a107e6000441994c9010e0f0405e842b2c9502f60fa80bd0fda05b48088815201d02f6a418c98816f173415040b5ac9656e413e8092816340540c6903c815f063481840a78bc20a82052c5e50541028608080a1043a0172050c5e101050276108829e8133065c80340918baa0042047d21d0022065c0c9818d20b244b41439178810b557ca50406b80d6023c04294e2811f072c2ab826a810b155c0e5830704d501ae2a882c280b740bc81981d105d5012e914921103a2487201dd21d019a484200bc0c7002d00860d986510aa20a3200ed4450391005eaad801700aa00740f8829a803b029400bc01d0b8e10740d98001072e09fc00b80110bb6135419786510aa207ec1df80210bd9005e00e841d065e00740fe803b000209fc1ed870b072e10741df83c507f24f4c047806b03fa18bc00081b30ca24a5c00b80d1027e016c05b80410096013410582e904e61c942ed809d04aa1dcc071403b803a000413f83970b8e10740d9857b065e194404283bf0bda15442ed84d503f60086a148536803b00ccaf4800780420074003820303fa07e200ec26b003a55bc1cd8007029a00ec107822d004a1ed42298c9f121e1c7c4bd809903864a141fc81af012237cc058820a8133001c01d820f045a09ac00e956f0736114c487897b193e1c7c3da8025029a1074010832701220a4c181822f016a05a2048c1af1be6082c32881a510d500ee135801d000e06cc0a681fd002211dc31884d50ca215442b3892b016e0b9c1e280df0385007600e826b000e0244974813703fa0bbc0f48231007607b2048c00704d60074116812f046e083c1bf80a0800f0084034826b003a029c092806900aa07dc0578007035e0294062840b061a4ba41718140804309ac00a8091029a026414a805503ee009413581b30ca213542a883d101aa184408581230042043c2b680bd0bce2c9435d9348824719440b281230a2a0064ad185e727c1042e00992fb0f7211f206ac3cd078a13b204cc091029a001c135409184d601a404880ab00d2083c142812d027a0fdc01281c7083a121cab7810b0032026499593aa812309ac03481fd00224a1c23b8091090e02aa00ec0d507363c344228605003a2d42135c26f16a1035e6ee80d680cb01941b941bd858e0b320b7d02d0322442a09dc62b0c8e02dc13584f906e204340b7813b03790bae816920503b64822174c2e9032e064c7f642e9a042064488042e583a24022170c1f103fa304a16fc62928e90b760ff813885b73fbc88681d322150b5e8ae80110316052c818910f00e6527a16ac011032e064c8279125008656e2169c51f0bf90a7e14f924485a3485c0e9920a859b48fc92881d320b90b2e80781d322e90b268be818b20b90b1e16381cf03b24112163d23503de414a15fcff703ae3fca151c2bf054607bc0ef9032857f481c8188201243d0a8e8168115241109c60c8818b225e43d40ec85b7224d090e8bd81ef22cd08e640586a4846b074c8b842278c5208e4479867b01ca003c24783388443459c8b981d32019084610881cf03b24132108d05903de48ea0acc15924a6417c0e99240834f077c100905e834749840f7906482e7077c100905c82d7415c100923882cf488481a81ef2415057635386ad247d05660ac923703b241220acc1ef04e1047e08f8191030a3f6a094c129198d050e0a18191030a403a0a1c15d21ed04a63928138823b12bc08e848e81770644822400b8176060c0058849016502ee09484710d7a0a3cb30882b010607fc05d906282674944982917c8253060c00585570165040e1de932281d3207c6c140d78bc6057c11340cd83a640f2063d3c900650156080814d0c0a01540bf800700650156080805504861814052c65101ad015602a81010d6101560a181010c0a00cc144805502b20fec170810102d60bc4081816702e60a8a02ac101029a0eb43028033069e0a240b58055018e040c0b38015044237044c38977014a4bec2ef87ad019a) (ReplayFast.packedGroup 6 0x65c7f580ad21e203c413481c503a243bc023817481e341e407c90ea815b00440cb818d1fd60dd403988f121f602b48798521288a04dc06890f9029241e487e8829103e10bc08494df212102b6008818d032e3fac07880ad03be08f40e240f180e6011c08e40b783ae073c0e284c921dd02b60c690ee80c301840eb81df2235018689381cf223d010615f8ff4801b02b40068061030602dc0e880f1243609948fb80ed21be56e402080f9214d03c60c68193052502de0c180b7241e06340c9828c816f09948f980ed21ba56e402080f9214102b600680ad030602dc14740ad80c202b42c780f1001a011c0c280f703ae4aac8bb40f7808e4aac8c140f1a256075c89a40ad801a011c06392ab00ca060c02395b92832024c00d8071051e3b34080933c801b0184056800d02d607440ed904a815b02b482b811524a90036032800d0106415a006c359001a141c03881db1bf237dc7f3901b052203c40288fff029206140dd901302fe03dc334800a81ef014409b80c709ee040430885b3016609bcb2d87ce81e3039423940618306496c030906903a607649249265018e062c0c8918b2272067c2c78051021a01c4766406180c2496c0c180f12492073c11580f7231601bc1439445227242d40c9922704ca03e48fe40f7830a063489c92272c76099403691fd01da439a078c04729fe4aac2c7918b030a44e2030d25b0306018493281cf2492011c07b918b2b72439c0c6922701e209948fe40f780c249940e780f7249101860068183052a4924129918b050e01bc9559139288a01140c990b50292474491381bb05220994030817e84a706140c69139244e58ec129826504be01b48f291fd23a213ac873429581a249ec0069425102a49e2149d177050e44aa146d16d050e448a13dc3cb078610fc0db427984f209ec0f781d924710a2e0ed81d71fe90a2609081370b0209b2142d25903a64192141c88704d901fe03f8ef484ff0e5c34d426b84d6497491d820120b109be305860904dd09ae13581d103b6413213ec065024a182c30480c3110e1672137c583228909b63088003878a000a135d06b03a6492a133cc350f8e302210fd16f039e461208ec4750239077612281dd043d0966354867e8493064c7fa423fa25e064c90f422f845e44ba11bd1630467075c8b34231a016401c0ef900c834f419c0d390488457495493281d12485052e3a8944500260362089c113029500b6085802c8297148c28f91c0806701f42918032805b034401640cf83fa4242016c23105ba1fd433f87a5051202e403281251012201c3f987fd0022023411994a10126052c009802d008a501c00480cf126622749818223221e488c903822b2425088e008819304460b52119c01b00de052caca81a901b108c616e87f501a202e40328809100e0044b3080e305464c140cb818d2015052e145814b045f4494111c1d12239079e258873b0e2e088a094c24503ce04a2116d4c908264a42113c23f050508766c081350271001e35f800684230b7c003420f855a001a08ec11d000d04ee09d8006841b1b64003420b8466001a101c299000d06ae0d580068147028c0034087810e001a06cc0d9000d030e061800683f74ddc00340898112001a088c111000d05d60ba80068193032400341f98562001a0fbc2b5000d07b615e8006812f025c00341e98b4e001a0f1c371000d072e2678006839319ec00341c783c6001a0e1c511000d06d619c8006835f0f3c00341a589de001a0cdc2f5000d0666160800682fb10ac003416d88a2001a0b4d4bf000d0596b34800682af36e4003414fa29a001a0a6d2f7000d0526965800682834fcc003413fa5fa001a09ec65f000d04de32e8006825f170c003412d8bb2001a093c5cf000d04962e680068247190c00341218c4e001a085c849000d041e32380068203156c00340e58a9e001a06fc83f000d0356333800681a3199400340cd8cc6001a063c661000d03163158006817b18a400340b98bca001a01ac85d006902de00380b702ae0f3a05bc0472b7102d605a80b720c2077c83440b7840207bc93240b5a492412c08a9242815b075c0ed90608153001c26a854f0c52190c11381210a6a57fc0728eec80cb175c003405591e6001a029c1f1043d000e00380b500aa014c2f285d7028e008c0018665000a0f5c1e6963100ca156c00887f1033602b470180a905c102d600380530bca008c33283cd016a58c40018065901e019205ac00700aa014c2f285d7028e008c33283cd0ab6020400880831b7e02b60fe80b88157155c0034055800e014c33283cd1902001c2f285e10006203c02a8065a73a217a02ac0070cca17ec9f94053800e19941e680532a8e17840018055190254a400395470bf64a1409685cd0156178403240ab800e180c1e684cf0bda51dc0be40658006203c02ec1e5004d0156003880f00ba02b2029c0070bae001c2f080070c060f342fd81c7250a012410e93c50bda1c14193800510260f5c1e985cd0736014c6ee848f0aae153c33e87f51e32004403282b30002203c02a4053800e17ec0e38071079a4a14332821d0e0a58ec02980010881014e0038003101e014c05580ad80220a5c2ad885c8157020c055405390260f4c30480528157377c6f381d11bb1029e3088585029100c60038003106600c2052d4f5000d02869f88006812b)))) (q (q (ReplayFast.packedGroup 6 0x5940a38049017a0354083817b29920fc4114813f01c2144a000c03908860bec05c8001010e01940b28147024a008c01c81430176110c14d80f1296a094440680f301f3039438840f3804602e409c8193032203e43d740f181ca000400180c7026e049405c806501e242ec20b80f30a3a221c0c096190d0503c603280b9024a008c01c80010286021c14d817b082603c20b2c039024a02e40fc87df02f5050e221824f0285000601c8443000202e4b2a9539267900760b483f30e0a00720adc3eb2991050e06381372556068400f822d030203ca09cc59d01760b6c0cb8ff71fe207447f940bb800625b405d4133846601a2017c061005e062411b40e781ce0102098d2a51019039e0738463030e06540ec915a825f40340eb900a81cf01040738463031240340eb90088227031401881e9025a0522020c0410226449c0ec912e801700447f1800b0082044c0cb9110825b013427d948f09861a0435c404980220b7401bc03700910386105850501c1049e09185368243184408ed14503022032089c04105160454892410984ce30ea030c061045d04161188243040204548b24015802a401a07dc30f1bba50a4a3e40f9855e40b207bc1d903b645ea079c1b32176147413640f1aa7210fc1f8867f01df014c00b40e7a06240bc0eb903281c3007c08380d481970ae406581cf03be4852065d20903ae4812051d3e10f31027e05e80d4812f08fc021921f047e06349e2917a8093092481840378322065c88740178092025c00b81bd006e20c4386804d00a900de024809f019607640418f9d002e06f42c080370146025a065c09f012e005c02481bd006e3e0c46a858122520644051c1110145027e04b809f100e41ca04fc09f002e01246f58097037a00dc0658833013e02f402491ff01a9032e026870d0196044204fc017009206f404b80651061025e0248017012e414c82e81d720c9025e04b811503b2496204bd26103b64942024c0170092025c07b809f01ca03c2044c003018e04dc4b480510b1e140427b813104da1a04044810f024e11f204fc0c7026e00dc0c18191013e25a42c7850109ee0224136409fa26e076c89440978172025c00b8049013e02fe0728010813f065c40582d0806b00440808034812f1acc8d2804901a2235403280b9101611c412a8101053600d407990b881231acc0728470809337ac01b8137018e039405c8011012e4194024851b0a52202c3088801206a0954092806504fa063408787a9201e4cac007955f0e0a3b3471e95d08093025c83280e5017200440638137002e01242a0880b006e37ac308903504aa06340878585201e16cc03a888701ce09740bc8251083a0082024c01701ca02e4008809720ca027c8228049059606343d8404981ca02e4008809720ca147404884db01ca02e4008809720ca027c82280ab027207f407380e1026a012405f800100ca360204bc0e5017200440558deb002e00dc37880f712d2056c38881431ff24064837833101da136c28e80d301c2025c16c40ed818e04dc3088289066e1a0423840e7a04e19cc07682f31fd1027e46a809190160952044c051021e3b342334017802e022422c8091013e00dc6f580bb201e04dc01980ab0a32148ca0c8fe90272073409a8c8d0b0a04b40a180108177031c03e80bb02fe060c089409f8402039c29190e48123022400b81730345022604f8091006e022436f8deb05a6403c29180ab002e1164019812501c202e440587f71bba466c1cd801106de11740aa83c0813f005c22c8033010603c2048c0c70113005c22c803300b20314044905d020a07fc16e80ef204e3fa4183838305c20242044c01708b200cc0f78963059203c202cc807014100ce05e80e52a2d005e01b803300b2005c072820f09aa048c05e868d0b6203e200bc033002e01667d78f650d66016200bc033006e022428c809f02ca00dc08e815b0a4614846ee8679002e042407d409f8112027c29180e721b503c605c80108113022404f8033248e258c8b480b90022063c40581668113048c04f8033006e04bc090808910b220c413880f0824300dc33c81210d3904be0ad80330a5a14ac0978ddd0cf2005c2c6896901f74734872927323c649d489b80fb2546174a097c09f0066122c982812f12d203c44189137030e461a019c033013f027c822411d83c2048c28c85868213048c28c8594813f027c2db810912d2050c0784109813e16ac6f580370221027e6f580370212377480f8deb006e056c4b4867920323fe4090858d0b02048c49b906f0c223fa42e9852b112a027c8364033806e0454019816b02ea377408e815b12d219e4090858d0b0205fc8988187026505fe091851904d904ce08a847b006e3e748ef800924d604cc49b85d30dca438444a9269254238ea08ec037023905d60b581150b6e05d407282c882eb25a40a1416b822a00dc07880e51f3a05ac2d5811082d700dc078811d81ca3e74084c0f90b02044207cc05502220134a4786810cfa15fc23e40f1802204b41204033822a48fc0688033017206aa05dc0c7026e234c28c80e504da004409688868067031c7b28037030603c405d8033224103de07b9247208a076c91a40f7850a08040e8905281e345a40c59044816f131c14740ad804600440cb818d1fd602b487880b721e6031c07887f10d52592a078c011031a) (q (ReplayFast.packedGroup 6 0x440118185031a062c01d87f7009601342cf808f004e4432026c0d1000248bc0139116809740bc2cf903a807702e4008818b031a061405580d1001e002c0008023004200ec02d8027824a0e6c0a9963b009601b4a0c819b004d00ee01d910c809704941cd8155004602e403283c1010901168ac81d122bd00ee88881d122150086008804b011e06348b781d12319003e01d80450042000c06380b900220004011812500ca06dc03780ab001e200402a8017009a030c03b814701ba014a03bc10d01720044005800100460494032807b0e0a47040bc878101b601dc1848083204501ee05c80110002049403280dd2b260fdc0949017039619c2026c7f71002049405c80650c0e147426c932b0e0a3d7c152400f800202e400881b70042031c0928065009a147426d932b001e01ecaaf8705202e3e6c060406f817200440fe8023008a000405580650439015600181250d5e50e43998717018500ee02280210002031c06880b90022002c011806500aa20043fb803b0326065c8008ffd1fe23ffc21780ab00a209640d682e1038e3fec09a80e880a3008c028403b808a008405c80110046002c02a8801037e034401d800105b61fdc032816f032215cc03781ad00a101be81d81c7206e207c0fe8d8280ab04e40c8819300b50086011812501724aac009801f280e06cc010851d009b000c063813701a20494032811d04d9008609280b900464aac00f81b30026501c0d0841d018e04dc0328257004214741414045817200440058023024a015403792ab03420a1ca228045003e10740a4808b012620043fb82690e16013412b82dd06d60024048824d044e058c83e409383260182048c0b903260042045c0230016019406580870e1601340594087a21e442c0e7910c80c71c2c10e405580aa002c071880703da06b409340558046002c0718807013a20040ac8051902a005a026c7f7100208e4337824b0205011e38582dc807f04bc804403d81ee45cc08a9170803b089cad8400b807a008c09280b900ca002c044801d00720394008828f0b3900e600180c7026e007ca4784730d0213dc35c401d8016000c063813701a200f4011812500ca007420e85ed237200e401f84f7024100fe001851d01d900e6011806501210076005802300ca024405c8023001604dc00e80470e8d007600580d1004601942838125017209cc13b801d0072506434d94b5026100e606888ef01f2203200ec2cf02d9002e01180650a0e049401c81070116018c005944701be2f9c44f81a104e651b413b400b80ca02e40928023007a00e40288063020e022c00e8507010e0134023869b007e002c2f681a5084206d402a93dd04e5021e03280b9024a008c01c806300620074a478473034a072405e810709f61a0c21093d10369014608380310a0e01442cb8859291e53fc340808723a651ca043c0bd28ea06641de931b029e051a031c039020e022c00e8023017201940cd806300a2021a045c02300ca201c04f8830810f018c023804d020e10742f694770226141c005827304ee1d2411d84d50a6e3b3c02a4063a9fe11cc15581e3042100e60328023007200fca47868103d200c401e81250172018c085813d010e006c04981c9003a008c032803f0e1a4a9405c8125007a00c40f4948f0d02021c1c3801b018a13ec09680a701ce03d2043c03f018a3b3423e947280c7025401c403f809a01440a44039817200e201ec0b9036206cc01cc001272d00760928065004637742598507003a466c139401d80460194283812509663774007870d04e50006011812500ca007401e8ddd0072089401c801d010e0004011803f020900e601e814d060e00e400e8087000202e4092829b004601943fb83832336120403180952abd018e0b4846300c60b7201fc14d060e021cb2a80b9024a0a6c1cd81f50046049401e8ddd029a0c1c00e8087000202e414d8065082607dc06b836f06d257540a383d3062a118ca90811105b900f60a68307003a021cb2a80010172049414d802300ca022c07187f704f20e6c01f801503ea07dc01e4015802a459411a900a802b00540ec81ef22c500fe02f8463007e025c0ca8014807f063c01f408b829a0c1c01c801d010e595400080b9024a0a6c01180650a0e022c3fb88d5047205a4231839b0166025c0fa841306d9025e87881d91fd5022e01180650a0e00e400e8087000202e4092829b01ce01442cb948f101a022c0fb88bb0c89022e0a3937d07de4dca031c00f0e1a07240ab80330a6a1a4418b403f8b3e06247f9402f843e45e200ec14d004602e40008039024a0a6c0328307060209a4017801d041200fc07088f1011a20343448764807f008c03280b7008e072200ec0c5003900be0008039012a04941cd831d010e595401180b905f629d4000825b011609a4180824f060e025c14d80650412021401f8b25005e12049b1808d10ee02a4362826105ba057410a81f5112a45748c1914f21864a84031938e805f021c00080b90536008c0328b2526c601840658189005e01a4078c1df039e45ca04bc039010e025a070c1470166018204bc443049e056a043c001007202e4092829b0046019404380e102ca051c07881072176105c22180d52a7210fc05e82dd077e0684147942904d2032c111809681e3007c95540e18172021c00080390046049403281ed2a72) (ReplayFast.packedGroup 6 0x7c4084400380021fe44058023001a003c00180c7026e049405c83930736008400ac01502ee00640c28ff2804305ec85d8417054d00767fb81d11fe1006e0008125017206cc0d8939705360e4c0bd8e68801f00044058809004602e4007826b024a0e6c3fc806507460e5c1d481470e0a00d40ce800d002a00640c58155207e006c0fe87da803704041e04019a2e640241009162802b167c11081db03a2401a007c8d1011100160008023017201941d1800480170a6c01a4009818e04dc34d817b291e11cc0d9868109ee0a0a003c001004604941cb81a08003002407280090002201c0be40058e0a5282000c0090016008c09280b900ca003c0718ddd000a041400d8000800b25b4469888704e60014088400180460494005800f01c6377400480bd00ca09cc13a800505520004091813f09aa00cc101853517521b32000c1b100460494005800f01c637741398005020a02e41518009000204fc0198111000e1e8400a80b506de0d545a781eb1721005609280650fda0e1ca90400f801e01cc004806d035d003e05c8023288a002405e800b269100260058023017200440048015001e00640638021003601cca50818d0022061416b911103be442a00dc18d0545006600e8015001e002405c80110002008c0928065005200ac0db8019003500ae008839b02aa054c03982470296148ca0c869f03e62f4200dc029002a002405c801b002100a601487f3014100a601480590056008c00a800b0172004400782a3031e0b74057402b804604940048ddd002a0dbc014801d001e02e40088065005607d46b18151192100ae0468689024606cc0ea8937089e56e2014c10b028100760118003006100560048023017202ec00e803100290076014800900464c1433e88d300ca057c4b180cd101a1efc0928ddd1f7a085c3fa801d04e500a606680c5004602e400480bb12c6049410c9305002212c43c880ef003b008c0928009043202e405d8963019a1e44982867d11a601940af880d0f7e515c0628011000259fc07d841d01f900560118009024601944698887017225b449b861109b6005401180b9024a50249554015804602e400480bb12c64c1433e8125043201f46ee801104ea09cc00a803705ba042c3c8830303cd0056086804f0055003e00480b90022008c0928065001e005425e919b004200b400e81b12abe00a2016c0031d4e07bc6e1402180460494004919b097a02e403280c5018e557c3858048803b0054403812301aa00660048023024a466c00c84bd100202e400880650b3a14640bf955f0e0a030c3d483f729d23c6200ac009017200440058023002a041400dc0d10b3a09ec00180c7026e034409280650a3205fc061810f2a420ada00ac0090002008c05c806500e6048c00a814b0a4607549cb401580460024092808d0d8a01cc9f0824711e2003c6ee801522ba077c8af4015838e008c0328015003600740ef9151231646241a9881f1abe04d46ac401da2f6453c8bf918306a603fa00ac0230216005416e9182803746140ef918c802b008c08587fd005a0b748bd9181229e45fc8be86a10f3e081c07584b4801f008c09280091bba02e4008800b000245648a5800f22ce02644788073048e45b49f0835322d603fc8b7810b1a8e07cc343400f824a02e400884bd0131002600580010046003c00d80210fee201c0048015005e0074217803b22da1c2c12b836f22960d4c6a3403b8046003c00d80090042002c403802f003a10bc000806500c500768ae915b039e4562004c009024a0e6a004c0210046002c05c801100361fdc004805f04f2063c2cf8047209d002601080b90076200400d802300ca098c385808505ba17ac004801d01a500ee0218021100e1fdc00d800f017200440058023024a01940e1839b02a6086c022813502e200ec1b782570139011601088070036070c03280b9002204941cd815304361fdc007800b0046012c0b8861d0089012e00587f7024a0e6c40381c300ca054c10d81550046186c022870b078101162b086f106de15bc0228577122223f412b805f04f2063c2cf8056808b045c05240438042201c3fb88010de2006c00780b900220004011812500ca010c0e1839b02a61a7c10d8c730ade158409a861b008a244422985770b72318a022c8fd03fe020c10240438172008c0058011001e006c0108801100e010c02288010016000401180b900ca045c0c481b90bd6017a022c011020e06cc0c6803103da17b402f80870256098c98d4043804202e40088001024a1c2c0e0403b82e2066c41b8c88804f01a4078813322c50086005801b01c602e40078023019601340218011031a01a4010810b05b9008607181ed2b7207ea00dc00f01720044005802301a2009c01d80210096006c026804522b5013600881930159006e01180b9000200440db80ab00060344005812500ca58ec04280430032006c382806d2832036406080dd035232ac06184d90a3601fc02e404b8442012c0cb82e5200d012e8ad81db200900ee0138001017200440db80ab001e002c01188010076167402a804b22b645640e98280809703440cb901100a202c201dc801000202e400881b701a2002c011806504c609a401d8193015a58ec042804300aa006400d870501b228f4060403ba2c245648a984310439009e0558001024a0e6c068800f0172))) (q (ReplayFast.packedGroup 4 0x4f140108160802b099403980a28027000409280b904fd003e000812501720aea006c03d007d002e05c8011001302f4001800110120282001c001001202e401180030176148ca0c80ab00ca031c99e81b10d5200940bf810f085a0e8c38240098002000c05c80230176148ca0c80e5002202ac0328125001219fc00b81e5048900260638265011a1d443448013067e11f40bf4003818e000401180b9000600141d48009272e1aa40a480e52c95002600080230172000c1d4800501920394055809a800702e40078003017e002c0048065004601c40a480ab273900260008023024a02e4032839300125952005c065004601c40a48359002e049400085070036202405c8039272e0a6c08f800b07e200341628080801b008c03280710172052499e400b81ca077403586c68007003c00d80c7026e000440488050ff2202c011812501720194135800307361aa40a480a500160efc006801d002a007c999826d110e046403a81af2ba100761de81370002049405c829d28ee0e5c09d820c800700044058809004609ac05c800b001e000440287f91016008c09280b900ca0034001939700ce0e5c00e402183fa06e200ec39b0032008400e811b03fa30743e38c04803b00740e981db223d008601091271fe6080488d4021832241542b9903e8033) (q (ReplayFast.packedGroup 3 0x440481ab000a000c000880b004604940328007001219e42398859002601040c2800c800f0014000880900ca05f405b400580060004404880b0046049405c800b000a001c1d481ab001e0054039944502924e72007c027030a0182005c02300021fe4001880b016a038c4048805024a02e4032800f020a00440d3800b030a048c050817d018a0e6c0a98017272e0b8403385ed03aa107403c85330032058409a8145209a411c7f0881f019d005e0008065073e59540f882128023000440580030046003c08288090172062c0d5400f8006000440580e31012008c09280b900ca003c009807d02fa0e8c1d481c30022) (ReplayFast.packedGroup 0 0x172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40025 : (runProg 6 (evenMask 217) (s40025,get4 s40025 0) p40025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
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
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h56 h62 h80 h84 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s40025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u108 Z3092 108) 124),Z6763,(R u1 Z3 1)⟩,⟨(R u16 Z796 16),Z4187,Z7686,(R u16 Z796 16)⟩,⟨(R u29 Z1555 29),Z5122,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z6034,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z141,Z3452,Z6924,Z141⟩,⟨(R u93 Z1077 93),Z4432,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R Z5273 u56 56),Z1789,Z1789⟩,⟨(R u113 Z2508 113),Z6204,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3672,Z7227,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u84 Z1238 84),Z4619,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1963,Z5554,Z1963,Z1963⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6440,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z564,Z3879,Z7374,Z564⟩,⟨(R (R Z1437 u20 20) u60 60),Z4980,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2164 108),(R Z5734 u56 56),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2878,Z6582,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3233 u61 61),Z6818,(R u65 Z28 65)⟩,⟨(R u84 Z925 84),Z4220,Z7707,(R u84 Z925 84)⟩,⟨(R u93 Z1593 93),Z5150,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6078,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3498,Z6999,(R u65 Z233 65)⟩,⟨Z1127,Z4487,Z1127,Z1127⟩,⟨Z1831,Z5426,Z1831,Z1831⟩,⟨(R u49 Z2525 49),Z6256,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z482,Z3724,Z7252,Z482⟩,⟨Z1310,(R Z4694 u56 56),Z1310,Z1310⟩,⟨(R u103 Z2009 103),Z5601,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u62 Z2742 62),Z6478,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u108 Z600 108),Z4071,Z7503,(R u108 Z600 108)⟩,⟨(R u84 Z1453 84),Z5006,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2210 u44 44),Z5802,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2921 113),Z6616,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3297 124),Z6840,(R u65 Z62 65)⟩,⟨Z980,Z4319,Z7745,Z980⟩,⟨(R Z1656 u80 80),(R Z5183 u56 56),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2398 45),Z6114,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3569,Z7058,(R Z296 u72 72)⟩,⟨Z1155,Z4530,Z1155,Z1155⟩,⟨Z1856,Z5457,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6360,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z504,Z3795,Z7308,Z504⟩,⟨Z1353,Z4914,Z1353,Z1353⟩,⟨(R u103 Z2029 103),Z5654,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2802,Z6512,Z2802,Z2802⟩⟩,⟨⟨(R Z718 u80 80),(R Z4107 u56 56),Z7540,(R Z718 u80 80)⟩,⟨(R u93 Z1486 93),Z5042,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,Z5966,Z2241,Z2241⟩,⟨Z2999,Z6682,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3333,Z6861,(R u1 Z99 1)⟩,⟨(R u84 Z1030 84),Z4368,Z7803,(R u84 Z1030 84)⟩,⟨Z1736,Z5235,Z1736,Z1736⟩,⟨(R u108 Z2472 108),Z6156,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3615,Z7147,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1197,Z4568,Z1197,Z1197⟩,⟨Z1931,Z5510,Z1931,Z1931⟩,⟨(R u113 Z2605 113),Z6402,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z539,Z3850,Z7352,Z539⟩,⟨Z1394,Z4954,Z1394,Z1394⟩,⟨(R u45 Z2084 45),Z5693,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,Z6548,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z780 16),Z4147,Z7611,(R u16 Z780 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5088,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5998,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3034 124),Z6721,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 (R u108 Z3097 108) 124),Z6770,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4198,Z7691,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5131,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2323 109),Z6048,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z176,Z3458,Z6951,Z176⟩,⟨Z1095,Z4447,Z1095,Z1095⟩,⟨(R u103 Z1798 103),Z5284,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2512 113),Z6216,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z406,Z3679,Z7237,Z406⟩,⟨(R Z1251 u72 72),Z4655,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1969,Z5571,Z1969,Z1969⟩,⟨(R u124 Z2671 124),Z6450,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z568,Z3883,Z7384,Z568⟩,⟨(R u84 Z1441 84),Z4985,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2171,Z5742,Z2171,Z2171⟩,⟨Z2883,Z6592,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3258,Z6826,(R u65 Z32 65)⟩,⟨Z936,Z4232,Z7722,Z936⟩,⟨Z1606,Z5156,Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z6086,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3506,Z7010,(R u8 Z262 8)⟩,⟨Z1134,Z4496,Z1134,Z1134⟩,⟨(R Z1842 u44 44),Z5434,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2530 49),Z6272,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z488,Z3738,Z7260,Z488⟩,⟨Z1317,Z4707,Z1317,Z1317⟩,⟨(R u103 Z2013 103),Z5607,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2763,Z6486,Z2763,Z2763⟩⟩,⟨⟨(R u108 Z611 108),Z4079,Z7512,(R u108 Z611 108)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5012,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2215,Z5838,Z2215,Z2215⟩,⟨(R u113 Z2939 113),Z6622,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3307 124),Z6845,(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),Z4329,Z7757,(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5211,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6124,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z300,Z3575,Z7084,Z300⟩,⟨Z1169,Z4535,Z1169,Z1169⟩,⟨Z1860,Z5463,Z1860,Z1860⟩,⟨(R u49 Z2577 49),Z6368,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z509,Z3810,Z7320,Z509⟩,⟨Z1357,Z4920,Z1357,Z1357⟩,⟨(R u8 Z2045 8),Z5663,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6524,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z722,Z4120,Z7544,Z722⟩,⟨(R u93 Z1490 93),(R Z5053 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2272 108),Z5978,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3020 u60 60),Z6696,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3352,Z6872,(R u1 Z103 1)⟩,⟨(R u84 Z1034 84),Z4380,Z7808,(R u84 Z1034 84)⟩,⟨Z1751,Z5247,Z1751,Z1751⟩,⟨(R u49 Z2490 49),Z6170,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3633,Z7165,(R u8 Z359 8)⟩,⟨Z1201,(R Z4576 u56 56),Z1201,Z1201⟩,⟨Z1940,Z5521,Z1940,Z1940⟩,⟨(R u113 Z2615 113),Z6410,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z545,Z3855,Z7357,Z545⟩,⟨Z1407,Z4959,Z1407,Z1407⟩,⟨(R u109 Z2121 109),(R Z5704 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,Z6556,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z784 16),Z4155,Z7631,(R u16 Z784 16)⟩,⟨(R u29 Z1508 29),Z5096,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2290 108),Z6010,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z3079 124),Z6743,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3150 93) 109),Z6776,(R u65 Z20 65)⟩,⟨Z883,Z4204,Z7696,Z883⟩,⟨(R u29 Z1569 29),Z5138,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2328 109),Z6056,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3464,Z6974,(R u84 Z187 84)⟩,⟨Z1114,(R Z4454 u56 56),Z1114,Z1114⟩,⟨Z1818,(R Z5299 u56 56),Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z6228,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3712,Z7242,(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z4674,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z5580,Z1973,Z1973⟩,⟨Z2681,Z6458,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z576 16),(R Z3958 u56 56),Z7396,(R u16 Z576 16)⟩,⟨Z1445,Z4991,Z1445,Z1445⟩,⟨(R u108 Z2178 108),(R Z5757 u56 56),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2887,Z6597,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3263,Z6831,(R u1 Z37 1)⟩,⟨(R Z960 u20 20),(R Z4238 u56 56),Z7733,(R Z960 u20 20)⟩,⟨(R u16 Z1626 16),(R Z5161 u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2364 109),Z6092,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z282,Z3533,Z7014,Z282⟩,⟨Z1142,Z4512,Z1142,Z1142⟩,⟨Z1847,Z5442,Z1847,Z1847⟩,⟨(R u113 Z2550 113),Z6284,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z495,Z3762,Z7267,Z495⟩,⟨Z1327,(R Z4720 u56 56),Z1327,Z1327⟩,⟨(R u103 Z2021 103),(R Z5621 u56 56),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2776,Z6492,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4088,Z7522,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),Z5022,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2220 108),Z5856,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u62 Z2953 62),Z6660,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3314 u126 126),Z6850,(R u65 Z70 65)⟩,⟨(R u84 Z1022 84),Z4336,Z7771,(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5218 u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6136,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3582,Z7089,(R u103 Z341 103)⟩,⟨Z1181,(R Z4540 u56 56),Z1181,Z1181⟩,⟨Z1867,Z5476,Z1867,Z1867⟩,⟨(R u49 Z2587 49),Z6380,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z518,Z3821,Z7326,Z518⟩,⟨Z1368,Z4926,Z1368,Z1368⟩,⟨(R u103 Z2059 103),(R Z5668 u56 56),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2817,Z6533,Z2817,Z2817⟩⟩,⟨⟨Z767,Z4131,Z7555,Z767⟩,⟨(R u93 Z1494 93),Z5061,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5986,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R Z3024 u60 60),Z6706,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,Z6876,(R u65 Z117 65)⟩,⟨(R u84 Z1038 84),Z4404,Z7817,(R u84 Z1038 84)⟩,⟨Z1759,Z5258,Z1759,Z1759⟩,⟨(R u49 Z2495 49),Z6184,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3642,Z7179,(R u8 Z363 8)⟩,⟨(R u8 Z1215 8),Z4596,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1947,Z5532,Z1947,Z1947⟩,⟨Z2628,Z6418,Z2628,Z2628⟩⟩,⟨⟨Z555,Z3866,Z7362,Z555⟩,⟨Z1411,Z4965,Z1411,Z1411⟩,⟨Z2136,Z5716,Z2136,Z2136⟩,⟨Z2870,Z6562,Z2870,Z2870⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4167,Z7642,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1528 93),Z5104,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2308 45),Z6017,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3083 124),Z6754,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u62 (R Z3182 u61 61) 62),Z6801,(R u65 Z24 65)⟩,⟨(R u84 Z921 84),Z4211,Z7702,(R u84 Z921 84)⟩,⟨(R u93 Z1583 93),Z5143,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6066,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3491,Z6984,(R u65 Z221 65)⟩,⟨Z1119,Z4472,Z1119,Z1119⟩,⟨Z1824,(R Z5309 u56 56),Z1824,Z1824⟩,⟨(R u113 Z2521 113),Z6244,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z471,Z3718,Z7247,Z471⟩,⟨(R u93 Z1299 93),(R Z4679 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2004 103),Z5592,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2719 113),Z6470,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z589 u44 44),Z4054,Z7492,(R Z589 u44 44)⟩,⟨(R u124 Z1449 124),Z5001,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2187,Z5782,Z2187,Z2187⟩,⟨Z2891,Z6608,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3274,Z6836,(R u1 Z42 1)⟩,⟨(R u84 Z970 84),Z4251,Z7739,(R u84 Z970 84)⟩,⟨Z1650,(R Z5174 u56 56),Z1650,Z1650⟩,⟨(R u45 Z2385 45),Z6100,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z292,Z3540,Z7030,Z292⟩,⟨Z1146,Z4520,Z1146,Z1146⟩,⟨(R u108 Z1852 108),Z5448,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2554 113),Z6352,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z499,Z3769,Z7281,Z499⟩,⟨Z1345,Z4908,Z1345,Z1345⟩,⟨(R u103 Z2025 103),(R Z5643 u56 56),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2784 u126 126),Z6498,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z671,Z4102,Z7531,Z671⟩,⟨(R u29 Z1478 29),Z5036,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u108 Z2225 108),Z5958,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z2976 124),Z6674,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3324,Z6855,(R u1 Z89 1)⟩,⟨(R u84 Z1026 84),Z4352,Z7782,(R u84 Z1026 84)⟩,⟨Z1712,Z5226,Z1712,Z1712⟩,⟨(R u16 Z2455 16),Z6148,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u103 Z345 103),Z3594,Z7116,(R u103 Z345 103)⟩,⟨Z1191,Z4555,Z1191,Z1191⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5494,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2591 49),Z6392,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z531,Z3830,Z7343,Z531⟩,⟨Z1380,Z4931,Z1380,Z1380⟩,⟨Z2068,Z5679,Z2068,Z2068⟩,⟨(R u103 Z2821 103),Z6538,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z774 u80 80),Z4143,Z7577,(R Z774 u80 80)⟩,⟨(R u93 Z1498 93),Z5066,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 Z2281 108),Z5992,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3030 124),Z6714,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3427,Z6901,(R u65 Z127 65)⟩,⟨Z1042,Z4422,Z7840,Z1042⟩,⟨Z1763,Z5263,Z1763,Z1763⟩,⟨(R u49 Z2503 49),Z6194,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3651,Z7184,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1231,Z4604,Z1231,Z1231⟩,⟨Z1954,Z5537,Z1954,Z1954⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6430,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z560,Z3875,Z7369,Z560⟩,⟨Z1416,Z4972,Z1416,Z1416⟩,⟨(R Z2159 u44 44),(R Z5721 u56 56),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2874,Z6570,Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4172,Z7662,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1534 93),Z5116,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),Z6024,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6759,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3093 124),Z6766,(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4188,Z7687,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1556 29),(R Z5123 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2320 109),Z6036,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3454,Z6946,(R u8 Z159 8)⟩,⟨(R u93 Z1082 93),Z4435,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1791 u39 39),Z5279,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2509 113),Z6210,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3674,Z7228,(R u8 Z372 8)⟩,⟨(R u84 Z1240 84),Z4620,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1966,(R Z5555 u56 56),Z1966,Z1966⟩,⟨(R u124 Z2665 124),Z6444,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z565,Z3880,Z7375,Z565⟩,⟨(R (R Z1438 u20 20) u60 60),Z4981,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u108 Z2165 108),Z5737,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2880,Z6584,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3234 u61 61),Z6819,(R u65 Z29 65)⟩,⟨Z926,Z4227,Z7709,Z926⟩,⟨(R u93 Z1594 93),Z5151,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2338 45),Z6080,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3500,Z7000,Z244⟩,⟨Z1131,Z4492,Z1131,Z1131⟩,⟨Z1834,(R Z5427 u56 56),Z1834,Z1834⟩,⟨(R u49 Z2526 49),Z6260,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z483,Z3733,Z7255,Z483⟩,⟨Z1311,(R Z4695 u56 56),Z1311,Z1311⟩,⟨(R u103 Z2010 103),Z5602,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u62 Z2743 62),Z6480,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u108 Z601 108),Z4075,Z7504,(R u108 Z601 108)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5007,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2211 u44 44),(R Z5807 u56 56),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2927 113),Z6617,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3298,Z6842,(R u65 Z63 65)⟩,⟨Z988,Z4326,Z7746,Z988⟩,⟨(R Z1657 u80 80),Z5186,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6118,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3570,Z7060,(R Z297 u72 72)⟩,⟨Z1158,Z4531,Z1158,Z1158⟩,⟨Z1857,Z5458,Z1857,Z1857⟩,⟨Z2574,Z6362,Z2574,Z2574⟩⟩,⟨⟨Z506,Z3797,Z7311,Z506⟩,⟨Z1354,Z4915,Z1354,Z1354⟩,⟨Z2030,Z5656,Z2030,Z2030⟩,⟨Z2805,Z6514,Z2805,Z2805⟩⟩,⟨⟨(R Z719 u80 80),(R Z4108 u56 56),Z7541,(R Z719 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5043 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2269 108),Z5968,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3011,Z6684,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,Z6862,(R u1 Z100 1)⟩,⟨(R u84 Z1031 84),Z4375,Z7805,(R u84 Z1031 84)⟩,⟨Z1737,Z5236,Z1737,Z1737⟩,⟨(R u108 Z2473 108),Z6160,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u8 Z356 8),Z3619,Z7151,(R u8 Z356 8)⟩,⟨Z1198,Z4571,Z1198,Z1198⟩,⟨Z1934,Z5514,Z1934,Z1934⟩,⟨(R u113 Z2612 113),Z6404,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z541,Z3852,Z7353,Z541⟩,⟨Z1396,Z4955,Z1396,Z1396⟩,⟨(R u109 Z2110 109),(R Z5694 u56 56),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2830 103),Z6550,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z781 16),Z4148,Z7618,(R u16 Z781 16)⟩,⟨(R u29 Z1505 29),Z5089,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2286 108),Z6000,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 Z3035 124),Z6723,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 (R u108 Z3098 108) 124),Z6771,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4200,Z7692,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5132,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2324 109),Z6050,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3460,Z6953,(R u84 Z177 84)⟩,⟨Z1107,Z4450,Z1107,Z1107⟩,⟨(R u103 Z1808 103),Z5293,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2513 113),Z6218,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3707,Z7238,(R u1 Z408 1)⟩,⟨Z1254,Z4656,Z1254,Z1254⟩,⟨Z1970,Z5572,Z1970,Z1970⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6452,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u16 Z570 16),Z3884,Z7386,(R u16 Z570 16)⟩,⟨Z1442,Z4986,Z1442,Z1442⟩,⟨(R u108 Z2175 108),(R Z5743 u56 56),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2884,Z6593,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3259,Z6827,(R u65 Z34 65)⟩,⟨(R Z957 u20 20),Z4234,Z7724,(R Z957 u20 20)⟩,⟨(R u16 Z1623 16),Z5158,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2359 109),Z6088,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3527,Z7011,(R u8 Z263 8)⟩,⟨Z1135,(R Z4498 u56 56),Z1135,Z1135⟩,⟨(R Z1844 u44 44),Z5436,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2531 49),Z6274,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z489,Z3756,Z7263,Z489⟩,⟨Z1321,Z4708,Z1321,Z1321⟩,⟨(R u103 Z2015 103),Z5611,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2764,Z6488,Z2764,Z2764⟩⟩,⟨⟨(R Z612 u80 80),Z4080,Z7513,(R Z612 u80 80)⟩,⟨(R u124 Z1458 124),Z5014,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2217 108),(R Z5843 u56 56),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2942,Z6628,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3308 124),Z6846,(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),Z4331,Z7758,(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5213,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),Z6128,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u8 Z302 8),Z3578,Z7085,(R u8 Z302 8)⟩,⟨Z1170,Z4536,Z1170,Z1170⟩,⟨(R u108 Z1861 108),Z5464,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2578 49),Z6370,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z510,Z3813,Z7322,Z510⟩,⟨Z1358,Z4923,Z1358,Z1358⟩,⟨(R u8 Z2048 8),Z5665,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6528,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z724,Z4123,Z7545,Z724⟩,⟨(R u93 Z1491 93),Z5058,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2273 108),Z5980,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3021 u60 60),Z6700,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,Z6873,(R u1 Z104 1)⟩,⟨(R u84 Z1035 84),Z4384,Z7809,(R u84 Z1035 84)⟩,⟨Z1755,Z5249,Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z6172,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3635,Z7176,(R u8 Z360 8)⟩,⟨Z1203,Z4587,Z1203,Z1203⟩,⟨Z1943,Z5522,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6412,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z546,Z3856,Z7358,Z546⟩,⟨Z1408,Z4960,Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z5711,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z6557,Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4156,Z7638,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5097,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2298 45),Z6012,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3080 124),Z6748,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 (R u93 Z3151 93) 109),Z6777,(R u65 Z21 65)⟩,⟨(R Z906 u20 20),Z4206,Z7697,(R Z906 u20 20)⟩,⟨(R u93 Z1580 93),Z5139,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,Z6058,Z2329,Z2329⟩⟩,⟨⟨(R Z189 u72 72),Z3465,Z6977,(R Z189 u72 72)⟩,⟨Z1116,Z4467,Z1116,Z1116⟩,⟨Z1819,Z5302,Z1819,Z1819⟩,⟨(R u113 Z2517 113),Z6230,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3713,Z7243,(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),Z4675,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z5587,Z1974,Z1974⟩,⟨(R u49 Z2682 49),Z6460,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z577 16),Z4050,Z7397,(R u16 Z577 16)⟩,⟨(R u124 Z1446 124),Z4992,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2179,(R Z5770 u56 56),Z2179,Z2179⟩,⟨Z2888,Z6598,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3264,Z6833,(R u1 Z38 1)⟩,⟨(R u84 Z967 84),(R Z4239 u56 56),Z7735,(R u84 Z967 84)⟩,⟨Z1628,Z5164,Z1628,Z1628⟩,⟨(R Z2381 u126 126),Z6094,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z283,Z3534,Z7015,Z283⟩,⟨Z1143,Z4516,Z1143,Z1143⟩,⟨Z1848,Z5443,Z1848,Z1848⟩,⟨(R u113 Z2551 113),Z6288,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z496,Z3763,Z7269,Z496⟩,⟨Z1330,Z4904,Z1330,Z1330⟩,⟨(R u103 Z2022 103),Z5633,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2781 u126 126),Z6493,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4095,Z7523,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z5023,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2222 108),(R Z5865 u56 56),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u62 Z2964 62),Z6664,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,Z6851,(R u65 Z71 65)⟩,⟨(R u84 Z1023 84),Z4347,Z7773,(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5222,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2424 109),Z6138,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3585,Z7092,(R u103 Z342 103)⟩,⟨Z1184,Z4550,Z1184,Z1184⟩,⟨Z1871,Z5480,Z1871,Z1871⟩,⟨(R u49 Z2588 49),Z6382,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z519,Z3823,Z7332,Z519⟩,⟨Z1369,Z4927,Z1369,Z1369⟩,⟨(R u103 Z2061 103),Z5674,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2818,Z6534,Z2818,Z2818⟩⟩,⟨⟨(R Z771 u80 80),Z4132,Z7559,(R Z771 u80 80)⟩,⟨(R u93 Z1495 93),Z5062,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2277 108),Z5988,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u124 Z3026 124),Z6708,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,Z6877,(R u65 Z118 65)⟩,⟨(R u84 Z1039 84),(R Z4406 u56 56),Z7833,(R u84 Z1039 84)⟩,⟨Z1760,Z5259,Z1760,Z1760⟩,⟨(R u49 Z2496 49),Z6186,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3644,Z7180,(R u16 (R u8 Z364 8) 16)⟩,⟨(R (R Z1223 u20 20) u56 56),Z4599,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1949,Z5533,Z1949,Z1949⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6420,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z556,Z3868,Z7364,Z556⟩,⟨Z1412,Z4966,Z1412,Z1412⟩,⟨Z2156,Z5718,Z2156,Z2156⟩,⟨Z2871,Z6564,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z789 16),Z4168,Z7650,(R u16 Z789 16)⟩,⟨(R u93 Z1529 93),Z5109,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6018,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6755,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 (R Z3183 u61 61) 62),Z6804,(R u65 Z25 65)⟩,⟨(R u84 Z922 84),Z4212,Z7703,(R u84 Z922 84)⟩,⟨(R u93 Z1590 93),(R Z5144 u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),Z6068,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3493,Z6986,(R u65 Z226 65)⟩,⟨Z1121,Z4474,Z1121,Z1121⟩,⟨Z1825,Z5418,Z1825,Z1825⟩,⟨Z2522,Z6246,Z2522,Z2522⟩⟩,⟨⟨Z472,Z3719,Z7248,Z472⟩,⟨Z1304,(R Z4680 u56 56),Z1304,Z1304⟩,⟨(R u103 Z2006 103),Z5593,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2720 113),Z6472,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z593,Z4055,Z7493,Z593⟩,⟨(R u84 Z1450 84),Z5002,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2189,(R Z5785 u56 56),Z2189,Z2189⟩,⟨Z2892,Z6610,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u62 Z3280 62),Z6837,(R u1 Z43 1)⟩,⟨(R u84 Z971 84),Z4252,Z7740,(R u84 Z971 84)⟩,⟨(R Z1653 u80 80),Z5177,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2386 45),Z6102,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z293,Z3547,Z7039,Z293⟩,⟨Z1147,Z4526,Z1147,Z1147⟩,⟨(R u108 Z1853 108),Z5449,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2555 113),Z6354,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z501,Z3774,Z7285,Z501⟩,⟨Z1347,Z4910,Z1347,Z1347⟩,⟨(R u103 Z2026 103),Z5646,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2785 u126 126),Z6500,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z682 16),Z4103,Z7533,(R u16 Z682 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5037,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2230,Z5960,Z2230,Z2230⟩,⟨(R u124 Z2987 124),Z6676,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3325,Z6857,(R u1 Z90 1)⟩,⟨(R u84 Z1027 84),(R Z4354 u56 56),Z7785,(R u84 Z1027 84)⟩,⟨Z1723,Z5230,Z1723,Z1723⟩,⟨(R Z2456 u44 44),Z6150,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u103 Z346 103),Z3596,Z7132,(R u103 Z346 103)⟩,⟨Z1193,Z4556,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5495 u56 56),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2602 113),Z6396,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z533,Z3847,Z7344,Z533⟩,⟨Z1382,Z4932,Z1382,Z1382⟩,⟨Z2070,Z5688,Z2070,Z2070⟩,⟨Z2822,Z6540,Z2822,Z2822⟩⟩,⟨⟨Z776,Z4144,Z7597,Z776⟩,⟨(R u93 Z1499 93),Z5067,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5993,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3031 124),Z6715,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3430,Z6907,(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),Z4426,Z7842,(R u29 Z1044 29)⟩,⟨Z1765,(R Z5264 u56 56),Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6196,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3652,Z7186,(R u16 (R u8 Z368 8) 16)⟩,⟨(R u84 Z1232 84),(R Z4606 u56 56),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1957,(R Z5538 u56 56),Z1957,Z1957⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6432,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z561,Z3876,Z7371,Z561⟩,⟨Z1419,Z4974,Z1419,Z1419⟩,⟨(R Z2160 u44 44),Z5724,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2875,Z6572,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z793 16),(R Z4174 u56 56),Z7666,(R u16 Z793 16)⟩,⟨(R Z1552 u126 126),Z5117,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2316 109),Z6026,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3089 124),Z6760,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 (R u108 Z3094 108) 124),Z6768,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4194,Z7688,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5127,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2321 109),Z6038,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3455,Z6949,(R Z165 u20 20)⟩,⟨(R u93 Z1083 93),Z4443,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),Z5280,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2510 113),Z6212,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3675,Z7235,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1242,Z4651,Z1242,Z1242⟩,⟨Z1967,Z5567,Z1967,Z1967⟩,⟨(R u84 Z2667 84),Z6445,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u16 Z566 16),Z3881,Z7376,(R u16 Z566 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z4982,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 Z2166 108),Z5738,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2881,Z6588,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3235 u61 61),Z6821,(R u65 Z30 65)⟩,⟨Z927,Z4228,Z7718,Z927⟩,⟨(R u93 Z1595 93),Z5152,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6082,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z247,Z3503,Z7001,Z247⟩,⟨Z1132,Z4494,Z1132,Z1132⟩,⟨Z1837,Z5432,Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6262,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z485,Z3735,Z7257,Z485⟩,⟨Z1315,(R Z4696 u56 56),Z1315,Z1315⟩,⟨(R u103 Z2011 103),Z5603,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u62 Z2754 62),Z6482,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u108 Z606 108),Z4076,Z7506,(R u108 Z606 108)⟩,⟨(R u124 Z1455 124),(R Z5008 u56 56),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2212 u44 44),Z5810,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2933 113),Z6618,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3299,Z6843,(R u65 Z64 65)⟩,⟨(R u84 Z1016 84),Z4327,Z7747,(R u84 Z1016 84)⟩,⟨(R Z1658 u80 80),(R Z5189 u56 56),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2411 109),Z6120,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z298,Z3572,Z7082,Z298⟩,⟨Z1161,Z4532,Z1161,Z1161⟩,⟨(R u108 Z1858 108),Z5459,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2575,Z6364,Z2575,Z2575⟩⟩,⟨⟨Z507,Z3799,Z7312,Z507⟩,⟨Z1355,Z4916,Z1355,Z1355⟩,⟨Z2041,Z5658,Z2041,Z2041⟩,⟨(R (R Z2808 u39 39) u56 56),Z6516,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R Z720 u80 80),Z4117,Z7542,(R Z720 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5047 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2270 108),Z5974,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3016,Z6688,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,Z6869,(R u1 Z101 1)⟩,⟨(R u84 Z1032 84),Z4376,Z7806,(R u84 Z1032 84)⟩,⟨Z1749,Z5242,Z1749,Z1749⟩,⟨(R u108 Z2478 108),Z6164,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u8 Z357 8),Z3620,Z7158,(R u8 Z357 8)⟩,⟨Z1199,Z4572,Z1199,Z1199⟩,⟨Z1936,Z5516,Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z6408,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z543,Z3853,Z7354,Z543⟩,⟨Z1402,Z4956,Z1402,Z1402⟩,⟨(R u109 Z2115 109),(R Z5698 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,Z6552,Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4151,Z7621,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1506 29),Z5091,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6006,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3038,Z6726,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3100 124),Z6773,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4202,Z7694,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),Z5133,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2325 109),Z6052,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3462,Z6971,(R u84 Z181 84)⟩,⟨Z1108,Z4451,Z1108,Z1108⟩,⟨(R u103 Z1809 103),(R Z5294 u56 56),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2514 113),Z6220,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3708,Z7239,(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),(R Z4658 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z5573 u56 56),Z1971,Z1971⟩,⟨(R u84 Z2673 84),Z6454,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u16 Z571 16),Z3885,Z7387,(R u16 Z571 16)⟩,⟨(R u124 Z1443 124),(R Z4987 u56 56),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2176 108),Z5746,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2885,Z6594,Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z35,Z3260,Z6829,Z35⟩,⟨(R Z958 u20 20),Z4235,Z7725,(R Z958 u20 20)⟩,⟨Z1624,Z5159,Z1624,Z1624⟩,⟨(R u109 Z2360 109),Z6089,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z267,Z3528,Z7012,Z267⟩,⟨Z1137,(R Z4500 u56 56),Z1137,Z1137⟩,⟨Z1845,Z5438,Z1845,Z1845⟩,⟨(R u49 Z2532 49),Z6276,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z491,Z3758,Z7264,Z491⟩,⟨Z1322,(R Z4718 u56 56),Z1322,Z1322⟩,⟨(R u103 Z2016 103),Z5618,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2772,Z6489,Z2772,Z2772⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4084,Z7514,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5016,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u108 Z2218 108),Z5846,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2946,Z6654,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3309 124),Z6847,(R u65 Z68 65)⟩,⟨(R u84 Z1020 84),Z4332,Z7761,(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5215,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z6130,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3579,Z7086,(R u8 Z308 8)⟩,⟨Z1172,(R Z4538 u56 56),Z1172,Z1172⟩,⟨(R u108 Z1862 108),Z5472,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2579 49),Z6372,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z511,Z3816,Z7323,Z511⟩,⟨Z1359,Z4924,Z1359,Z1359⟩,⟨(R u103 Z2057 103),Z5666,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2815,Z6530,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z729 16),Z4124,Z7552,(R u16 Z729 16)⟩,⟨(R u93 Z1492 93),Z5059,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5982,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R Z3022 u60 60),Z6704,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,Z6874,(R u65 Z115 65)⟩,⟨(R u84 Z1036 84),Z4388,Z7810,(R u84 Z1036 84)⟩,⟨Z1756,Z5253,Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z6180,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3639,Z7177,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1204 8),Z4588,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1945,Z5526,Z1945,Z1945⟩,⟨(R u113 Z2617 113),Z6414,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z550,Z3857,Z7360,Z550⟩,⟨Z1409,Z4961,Z1409,Z1409⟩,⟨(R u109 Z2128 109),Z5712,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,Z6560,Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4163,Z7640,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5098 u56 56),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2299 45),Z6014,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6752,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 Z3169 62),Z6778,(R u65 Z22 65)⟩,⟨(R Z907 u20 20),Z4207,Z7699,(R Z907 u20 20)⟩,⟨(R u93 Z1581 93),Z5141,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2330 45),Z6060,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z194,Z3488,Z6982,Z194⟩,⟨Z1117,Z4470,Z1117,Z1117⟩,⟨Z1821,(R Z5303 u56 56),Z1821,Z1821⟩,⟨(R u113 Z2518 113),Z6232,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3715,Z7245,Z455⟩,⟨(R u93 Z1292 93),Z4676,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z5588,Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z6462,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z579,Z4051,Z7490,Z579⟩,⟨(R u84 Z1447 84),Z4997,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2180,(R Z5775 u56 56),Z2180,Z2180⟩,⟨Z2889,Z6600,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 Z3267 62),Z6834,(R u1 Z39 1)⟩,⟨(R u84 Z968 84),(R Z4240 u56 56),Z7736,(R u84 Z968 84)⟩,⟨Z1641,Z5172,Z1641,Z1641⟩,⟨Z2382,Z6096,Z2382,Z2382⟩⟩,⟨⟨Z290,Z3536,Z7025,Z290⟩,⟨Z1144,Z4518,Z1144,Z1144⟩,⟨(R u108 Z1849 108),Z5444,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2552 113),Z6292,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z497,Z3765,Z7270,Z497⟩,⟨Z1336,Z4906,Z1336,Z1336⟩,⟨(R u103 Z2023 103),Z5637,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2782 u126 126),Z6494,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4096,Z7528,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1475 29),Z5024,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2223 108),Z5954,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u62 Z2965 62),Z6668,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨Z87,Z3318,Z6853,Z87⟩,⟨(R u84 Z1024 84),Z4350,Z7774,(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5223,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,Z6140,Z2435,Z2435⟩⟩,⟨⟨Z343,Z3589,Z7093,Z343⟩,⟨Z1186,Z4551,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5489,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2589 49),Z6384,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z522,Z3824,Z7341,Z522⟩,⟨Z1370,Z4928,Z1370,Z1370⟩,⟨(R u103 Z2062 103),Z5675,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2819 103),Z6536,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z772 u80 80),Z4136,Z7567,(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),Z5063,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5989,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z3028 124),Z6709,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3422,Z6887,(R u65 Z125 65)⟩,⟨(R u84 Z1040 84),(R Z4408 u56 56),Z7834,(R u84 Z1040 84)⟩,⟨Z1761,Z5261,Z1761,Z1761⟩,⟨(R u49 Z2497 49),Z6188,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3647,Z7182,(R u8 Z365 8)⟩,⟨(R u84 Z1228 84),Z4602,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1950,Z5535,Z1950,Z1950⟩,⟨(R (R Z2651 u20 20) u56 56),Z6426,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z557,Z3873,Z7365,Z557⟩,⟨Z1413,Z4968,Z1413,Z1413⟩,⟨(R Z2157 u44 44),Z5719,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2872,Z6566,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z790 16),Z4170,Z7651,(R u16 Z790 16)⟩,⟨(R u93 Z1531 93),Z5110,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),Z6020,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3085 124),Z6756,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,Z6809,(R u65 Z26 65)⟩,⟨(R u84 Z923 84),Z4218,Z7704,(R u84 Z923 84)⟩,⟨(R u93 Z1591 93),Z5147,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6070,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z3495,Z6993,(R u65 Z227 65)⟩,⟨Z1122,Z4476,Z1122,Z1122⟩,⟨Z1828,Z5420,Z1828,Z1828⟩,⟨(R u49 Z2523 49),Z6248,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z475,Z3721,Z7249,Z475⟩,⟨Z1307,Z4691,Z1307,Z1307⟩,⟨(R u103 Z2007 103),(R Z5594 u56 56),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2731,Z6474,Z2731,Z2731⟩⟩,⟨⟨Z594,Z4056,Z7495,Z594⟩,⟨Z1451,Z5003,Z1451,Z1451⟩,⟨Z2203,(R Z5798 u56 56),Z2203,Z2203⟩,⟨Z2893,Z6612,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3295 124),Z6838,(R u1 Z44 1)⟩,⟨(R u84 Z972 84),Z4314,Z7742,(R u84 Z972 84)⟩,⟨Z1654,Z5178,Z1654,Z1654⟩,⟨(R u45 Z2394 45),Z6106,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3563,Z7042,(R Z294 u72 72)⟩,⟨Z1148,Z4527,Z1148,Z1148⟩,⟨Z1854,(R Z5450 u56 56),Z1854,Z1854⟩,⟨(R u113 Z2556 113),Z6356,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z502,Z3793,Z7291,Z502⟩,⟨Z1348,Z4911,Z1348,Z1348⟩,⟨(R u103 Z2027 103),(R Z5649 u56 56),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2786 u126 126),Z6502,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z696,Z4104,Z7535,Z696⟩,⟨(R u93 Z1484 93),(R Z5038 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2231,Z5962,Z2231,Z2231⟩,⟨(R u124 Z2988 124),Z6678,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,Z6858,(R u1 Z91 1)⟩,⟨(R u84 Z1028 84),(R Z4356 u56 56),Z7786,(R u84 Z1028 84)⟩,⟨Z1733,(R Z5231 u56 56),Z1733,Z1733⟩,⟨(R u108 Z2466 108),Z6152,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z347 u72 72),Z3613,Z7135,(R Z347 u72 72)⟩,⟨Z1195,Z4563,Z1195,Z1195⟩,⟨Z1924,(R Z5499 u56 56),Z1924,Z1924⟩,⟨(R u113 Z2603 113),Z6397,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z534,Z3848,Z7345,Z534⟩,⟨Z1383,(R Z4933 u56 56),Z1383,Z1383⟩,⟨(R Z2082 u72 72),(R Z5689 u56 56),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2823 103),Z6545,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z778 16),Z4145,Z7606,(R u16 Z778 16)⟩,⟨(R u29 Z1501 29),Z5068,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2283 108),Z5994,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 Z3032 124),Z6719,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3437,Z6909,(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z4427,Z7844,(R u93 Z1070 93)⟩,⟨(R Z1786 u39 39),Z5267,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2506 113),Z6200,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3656,Z7187,(R u8 Z369 8)⟩,⟨(R u84 Z1234 84),(R Z4607 u56 56),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1961,Z5541,Z1961,Z1961⟩,⟨(R u124 Z2659 124),Z6434,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z562,Z3877,Z7372,Z562⟩,⟨Z1425,(R Z4975 u56 56),Z1425,Z1425⟩,⟨Z2161,Z5732,Z2161,Z2161⟩,⟨Z2876,Z6578,Z2876,Z2876⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4175 u56 56),Z7676,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1553,Z5118,Z1553,Z1553⟩,⟨(R u109 Z2317 109),Z6028,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6761,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 (R u108 Z3095 108) 124),Z6769,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4196,Z7689,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5128,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),Z6046,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3456,Z6950,(R u84 Z175 84)⟩,⟨Z1091,Z4444,Z1091,Z1091⟩,⟨(R u103 Z1797 103),(R Z5281 u56 56),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2511 113),Z6214,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3677,Z7236,(R u8 Z376 8)⟩,⟨(R u84 Z1245 84),Z4654,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1968,(R Z5568 u56 56),Z1968,Z1968⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6448,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z567,Z3882,Z7383,Z567⟩,⟨Z1440,Z4984,Z1440,Z1440⟩,⟨Z2170,(R Z5739 u56 56),Z2170,Z2170⟩,⟨Z2882,Z6589,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3237 u61 61),Z6824,(R u65 Z31 65)⟩,⟨Z934,Z4231,Z7721,Z934⟩,⟨Z1604,(R Z5153 u56 56),Z1604,Z1604⟩,⟨(R u109 Z2356 109),Z6084,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3505,Z7007,(R u8 Z261 8)⟩,⟨Z1133,Z4495,Z1133,Z1133⟩,⟨(R Z1840 u44 44),Z5433,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2529 49),Z6264,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z486,Z3737,Z7259,Z486⟩,⟨Z1316,Z4706,Z1316,Z1316⟩,⟨(R u103 Z2012 103),(R Z5604 u56 56),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2757 u56 56),Z6484,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u108 Z607 108),Z4078,Z7511,(R u108 Z607 108)⟩,⟨(R u84 Z1456 84),Z5011,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2213 u44 44),(R Z5813 u56 56),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u113 Z2934 113),Z6620,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3300,Z6844,(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),Z4328,Z7754,(R u84 Z1017 84)⟩,⟨Z1659,Z5208,Z1659,Z1659⟩,⟨(R u109 Z2412 109),Z6122,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3574,Z7083,(R Z299 u72 72)⟩,⟨Z1167,Z4534,Z1167,Z1167⟩,⟨(R u108 Z1859 108),(R Z5460 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2576 49),Z6366,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z508,Z3800,Z7314,Z508⟩,⟨Z1356,(R Z4917 u56 56),Z1356,Z1356⟩,⟨(R u8 Z2043 8),(R Z5659 u56 56),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6520,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z721 u80 80),Z4119,Z7543,(R Z721 u80 80)⟩,⟨(R u93 Z1489 93),Z5050,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5976,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3018,Z6692,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3351,Z6871,(R u1 Z102 1)⟩,⟨(R u84 Z1033 84),Z4378,Z7807,(R u84 Z1033 84)⟩,⟨Z1750,(R Z5243 u56 56),Z1750,Z1750⟩,⟨(R Z2485 u80 80),Z6168,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3632,Z7161,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1200,(R Z4575 u56 56),Z1200,Z1200⟩,⟨Z1937,(R Z5517 u56 56),Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z6409,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z544,Z3854,Z7356,Z544⟩,⟨Z1406,Z4957,Z1406,Z1406⟩,⟨(R u109 Z2116 109),Z5701,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2833 103),Z6554,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z783 16),Z4152,Z7625,(R u16 Z783 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5093,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6008,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3051,Z6729,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3147 93) 109),Z6774,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4203,Z7695,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5134 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2326 109),Z6054,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3463,Z6972,(R u84 Z183 84)⟩,⟨Z1111,Z4452,Z1111,Z1111⟩,⟨Z1815,Z5298,Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6224,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3710,Z7240,(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z4671,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,(R Z5577 u56 56),Z1972,Z1972⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6456,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z573,Z3886,Z7390,Z573⟩,⟨(R u84 Z1444 84),Z4990,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2177 108),(R Z5749 u56 56),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2886,Z6596,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3261,Z6830,(R u1 Z36 1)⟩,⟨(R Z959 u20 20),Z4236,Z7732,(R Z959 u20 20)⟩,⟨(R u16 Z1625 16),Z5160,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2362 109),Z6090,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z281,Z3531,Z7013,Z281⟩,⟨Z1140,Z4511,Z1140,Z1140⟩,⟨(R u108 Z1846 108),(R Z5439 u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2549 113),Z6280,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z492,Z3759,Z7266,Z492⟩,⟨Z1323,(R Z4719 u56 56),Z1323,Z1323⟩,⟨(R u103 Z2019 103),Z5620,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2773,Z6490,Z2773,Z2773⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4087,Z7516,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),(R Z5017 u56 56),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2219 108),(R Z5853 u56 56),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u62 Z2952 62),Z6656,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3310,Z6848,(R u65 Z69 65)⟩,⟨(R u84 Z1021 84),Z4334,Z7770,(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5217,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6132,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z340,Z3581,Z7087,Z340⟩,⟨Z1180,(R Z4539 u56 56),Z1180,Z1180⟩,⟨(R u108 Z1864 108),Z5474,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2586 49),Z6378,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z512,Z3818,Z7324,Z512⟩,⟨Z1360,Z4925,Z1360,Z1360⟩,⟨(R u103 Z2058 103),Z5667,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2816 103),Z6532,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z750,Z4130,Z7553,Z750⟩,⟨(R u93 Z1493 93),Z5060,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2275 108),Z5984,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3023 u60 60),Z6705,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,Z6875,(R u65 Z116 65)⟩,⟨(R u84 Z1037 84),Z4402,Z7811,(R u84 Z1037 84)⟩,⟨Z1757,(R Z5254 u56 56),Z1757,Z1757⟩,⟨(R u49 Z2493 49),Z6182,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3641,Z7178,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1209 8),Z4595,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1946,Z5527,Z1946,Z1946⟩,⟨Z2626,Z6416,Z2626,Z2626⟩⟩,⟨⟨Z551,Z3861,Z7361,Z551⟩,⟨Z1410,(R Z4962 u56 56),Z1410,Z1410⟩,⟨Z2133,(R Z5713 u56 56),Z2133,Z2133⟩,⟨Z2869,Z6561,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z787 16),Z4164,Z7641,(R u16 Z787 16)⟩,⟨(R u93 Z1527 93),Z5101,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2306 45),Z6016,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3082 124),Z6753,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 (R Z3181 u61 61) 62),Z6798,(R u65 Z23 65)⟩,⟨(R u84 Z920 84),Z4210,Z7700,(R u84 Z920 84)⟩,⟨(R u93 Z1582 93),Z5142,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2331 45),Z6062,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3489,Z6983,(R u1 Z195 1)⟩,⟨Z1118,Z4471,Z1118,Z1118⟩,⟨Z1822,Z5306,Z1822,Z1822⟩,⟨(R u113 Z2519 113),Z6238,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3716,Z7246,Z459⟩,⟨(R u93 Z1293 93),(R Z4678 u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z5591,Z1976,Z1976⟩,⟨(R u113 Z2713 113),Z6464,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z582 16),Z4052,Z7491,(R u16 Z582 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4998 u56 56),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2182,(R Z5779 u56 56),Z2182,Z2182⟩,⟨Z2890,Z6606,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u62 Z3268 62),Z6835,(R u1 Z41 1)⟩,⟨(R u84 Z969 84),Z4250,Z7738,(R u84 Z969 84)⟩,⟨Z1647,Z5173,Z1647,Z1647⟩,⟨(R u45 Z2383 45),Z6098,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z291,Z3538,Z7029,Z291⟩,⟨Z1145,Z4519,Z1145,Z1145⟩,⟨Z1851,Z5447,Z1851,Z1851⟩,⟨(R u113 Z2553 113),Z6350,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z498,Z3767,Z7278,Z498⟩,⟨Z1341,Z4907,Z1341,Z1341⟩,⟨(R u103 Z2024 103),Z5638,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2783,Z6496,Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4099,Z7529,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),(R Z5025 u56 56),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2224 108),Z5956,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2970 u60 60),Z6672,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3319,Z6854,Z88⟩,⟨(R u84 Z1025 84),Z4351,Z7775,(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5224,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u16 Z2451 16),Z6146,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u103 Z344 103),Z3591,Z7115,(R u103 Z344 103)⟩,⟨Z1190,Z4552,Z1190,Z1190⟩,⟨(R u109 Z1906 109),Z5493,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),Z6386,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z525,Z3825,Z7342,Z525⟩,⟨Z1374,Z4930,Z1374,Z1374⟩,⟨(R u103 Z2064 103),(R Z5676 u56 56),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2820,Z6537,Z2820,Z2820⟩⟩,⟨⟨(R Z773 u80 80),Z4140,Z7576,(R Z773 u80 80)⟩,⟨(R u93 Z1497 93),Z5064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5990,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3029 124),Z6712,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3424,Z6896,(R u65 Z126 65)⟩,⟨(R u84 Z1041 84),Z4420,Z7835,(R u84 Z1041 84)⟩,⟨Z1762,Z5262,Z1762,Z1762⟩,⟨(R u49 Z2499 49),Z6192,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3649,Z7183,(R u8 Z366 8)⟩,⟨Z1229,Z4603,Z1229,Z1229⟩,⟨Z1951,Z5536,Z1951,Z1951⟩,⟨(R (R Z2652 u20 20) u60 60),Z6428,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z559,Z3874,Z7368,Z559⟩,⟨Z1414,Z4969,Z1414,Z1414⟩,⟨(R Z2158 u44 44),Z5720,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2873,Z6568,Z2873,Z2873⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4171,Z7658,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1532 93),Z5115,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2314 109),Z6022,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6758,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3216,Z6813,(R u65 Z27 65)⟩,⟨(R u84 Z924 84),Z4219,Z7706,(R u84 Z924 84)⟩,⟨(R u93 Z1592 93),Z5148,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2336 45),Z6072,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,Z6996,(R u65 Z232 65)⟩,⟨Z1124,Z4479,Z1124,Z1124⟩,⟨Z1830,Z5422,Z1830,Z1830⟩,⟨(R u49 Z2524 49),Z6252,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z478,Z3722,Z7251,Z478⟩,⟨Z1309,Z4692,Z1309,Z1309⟩,⟨(R u103 Z2008 103),Z5599,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2734,Z6476,Z2734,Z2734⟩⟩,⟨⟨(R u108 Z595 108),Z4063,Z7501,(R u108 Z595 108)⟩,⟨(R u124 Z1452 124),Z5005,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2209,Z5801,Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z6614,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3296 124),Z6839,(R u1 Z45 1)⟩,⟨Z979,Z4316,Z7743,Z979⟩,⟨(R Z1655 u80 80),(R Z5179 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2395 45),Z6108,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3566,Z7054,(R Z295 u72 72)⟩,⟨Z1154,Z4528,Z1154,Z1154⟩,⟨(R u108 Z1855 108),Z5455,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2557 113),Z6358,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z503,Z3794,Z7307,Z503⟩,⟨Z1349,Z4912,Z1349,Z1349⟩,⟨(R u103 Z2028 103),Z5653,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2787,Z6504,Z2787,Z2787⟩⟩,⟨⟨Z715,(R Z4106 u56 56),Z7537,Z715⟩,⟨(R u93 Z1485 93),Z5041,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2235,Z5964,Z2235,Z2235⟩,⟨(R Z2997 u126 126),Z6680,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,Z6860,(R u1 Z92 1)⟩,⟨(R u84 Z1029 84),Z4367,Z7789,(R u84 Z1029 84)⟩,⟨Z1735,Z5234,Z1735,Z1735⟩,⟨(R u108 Z2467 108),Z6154,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u8 Z354 8),Z3614,Z7143,(R u8 Z354 8)⟩,⟨Z1196,Z4567,Z1196,Z1196⟩,⟨Z1930,Z5502,Z1930,Z1930⟩,⟨(R u113 Z2604 113),Z6400,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z536,Z3849,Z7347,Z536⟩,⟨Z1386,Z4936,Z1386,Z1386⟩,⟨Z2083,Z5692,Z2083,Z2083⟩,⟨(R u103 Z2827 103),Z6546,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4146,Z7607,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1502 29),(R Z5069 u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5996,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3033 124),Z6720,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3451,Z6914,(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z4428,Z7846,(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),Z5272,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2507 113),Z6202,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3671,Z7207,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1236,(R Z4608 u56 56),Z1236,Z1236⟩,⟨Z1962,(R Z5547 u56 56),Z1962,Z1962⟩,⟨Z2660,Z6436,Z2660,Z2660⟩⟩,⟨⟨Z563,Z3878,Z7373,Z563⟩,⟨(R (R Z1435 u20 20) u60 60),Z4979,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2162 u44 44),Z5733,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2877,Z6580,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4176 u56 56),Z7680,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1554 29),Z5121,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),Z6030,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3091 124),Z6762,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40025 ok40025)
