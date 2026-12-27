import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s35542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419363537) (lf 738667310608580620) (lf 57349)) (node (lf 846763051944411276) (lf 3514795) (lf 9445831958406169002064) (lf 846763051944411276)) (node (lf 1564861) (lf 7084360451406527102992) (lf 1564861) (lf 1564861)) (node (lf 1098999269653364884) (lf 7527172402059630149686) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 4899086345) (lf 16577896681) (lf 8781388851895389683734) (lf 4899086345)) (node (lf 3825606695) (lf 864770297789153296) (lf 3825606695) (lf 3825606695)) (node (lf 1614019) (lf 9371729699350954491928) (lf 1614019) (lf 1614019)) (node (lf 15101304989) (lf 1107970729612066824) (lf 15101304989) (lf 15101304989))) (node (node (lf 11745222791) (lf 3293443) (lf 9445669804630327558180) (lf 11745222791)) (node (lf 61026049777679) (lf 878297596391964716) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 7896017197248293535772) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 91269867438118) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108525703317) (lf 3277113) (lf 8560226095687728234544) (lf 117108525703317)) (node (lf 12282388627) (lf 1008918479804039244) (lf 12282388627) (lf 12282388627)) (node (lf 1071971074081079438) (lf 8265096202707324796972) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175177957) (lf 630578720528236552) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1597575) (lf 9445818463007429755056) (lf 8707800028486463782924) (lf 1597575)) (node (lf 794641) (lf 3162479) (lf 794641) (lf 794641)) (node (lf 4094074909) (lf 7527136352371890192400) (lf 4094074909) (lf 4094074909)) (node (lf 122609976533143) (lf 7896125303430559924288) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 2885804043) (lf 15906611389) (lf 8560036937906308562980) (lf 2885804043)) (node (lf 10920940896786848202788) (lf 1143993478645571600) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 125908377247941) (lf 7822284261949826400280) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827031) (lf 1098963530625744908) (lf 1827031) (lf 1827031))) (node (node (lf 5435957261) (lf 3162383) (lf 792724797640802342) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 1008901984982138926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 8265006121918684200988) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 1098975076504469552) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447000599) (lf 3260741) (lf 1044943972181000248) (lf 47832447000599)) (node (lf 134702322573461) (lf 1080987066810892384) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716465226405969936) (lf 8264961095818015064110) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13503584177088541540398) (lf 747672308692598792) (lf 13503584177088541540398) (lf 13503584177088541540398)))) (node (node (node (lf 9463472261) (lf 16443662549) (lf 8781388847497343172622) (lf 9463472261)) (node (lf 1368227) (lf 3277175) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 8265105194513416765456) (lf 8523358271) (lf 8523358271)) (node (lf 12691792317210438565960) (lf 8855355999663247949896) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 81000834017446539126980612) (lf 1148553160883421374) (lf 882795691481956388) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 954846689523949592) (lf 59926403964941) (lf 59926403964941)) (node (lf 127008023060679) (lf 8855392002071987912728) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709958095056) (lf 891797948303196180) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 936828446616682632) (lf 3490079) (lf 9445615762534310641702) (lf 936828446616682632)) (node (lf 3288702993) (lf 1008906378532012067) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947140) (lf 8265105201110486532124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 936856485035114564) (lf 16040911015) (lf 16040911015))) (node (node (lf 963870385950048390) (lf 3539277) (lf 936856480538820676) (lf 963870385950048390)) (node (lf 93694038668630720082395158) (lf 7895891089861657165840) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178546321) (lf 7822239241346715402292) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718383) (lf 936823494652919816) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 2617368583) (lf 13798732086116386258998) (lf 9002749779680795328532) (lf 2617368583)) (node (lf 1368103) (lf 684626312694005776) (lf 1368103) (lf 1368103)) (node (lf 70922862534705) (lf 9371648634557661675544) (lf 70922862534705) (lf 70922862534705)) (node (lf 1827019) (lf 698134917183275016) (lf 1827019) (lf 1827019))) (node (node (lf 7526974222789667537028) (lf 2105585) (lf 9002893903664964468772) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 878307490923020316) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 8264916049926136627228) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 792723704772952100) (lf 1876163) (lf 1876163))) (node (node (lf 46732801155093) (lf 3522861) (lf 1071953475719856176) (lf 46732801155093)) (node (lf 132504104607917) (lf 1008913531800387648) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707800064226900869260) (lf 7379517379178834346028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 1062963871671484496) (lf 7449976939) (lf 7449976939))) (node (node (lf 48932092846089) (lf 3178841) (lf 1153030364848652358) (lf 48932092846089)) (node (lf 3825655861) (lf 7084324422609508073488) (lf 3825655861) (lf 3825655861)) (node (lf 48933972254741) (lf 8855355988668131672116) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084186161) (lf 9445669789237164769288) (lf 70926084186161) (lf 70926084186161))))) (node (node (node (node (lf 155655) (lf 132507057856689) (lf 9445471633052583362572) (lf 155655)) (node (lf 8117414155484147122316) (lf 3424613) (lf 1153051255569743960) (lf 8117414155484147122316)) (node (lf 1564851) (lf 7896017190651223769104) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 9371846809433940754486) (lf 1761367) (lf 1761367))) (node (node (lf 110511187370119) (lf 140753999134952) (lf 9445525681745670045718) (lf 110511187370119)) (node (lf 7046897703) (lf 918841536031588368) (lf 7046897703) (lf 7046897703)) (node (lf 1613893) (lf 8264952076524132401176) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 738675560435449868) (lf 1810637) (lf 1810637))) (node (node (lf 1140973581) (lf 3449251) (lf 1098968476817227812) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 918841537910636588) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 7084369465202851627036) (lf 128106595131529) (lf 128106595131529)) (node (lf 107598678076773038304034852) (lf 91269867700262) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 99516339626117) (lf 3473723) (lf 1153018270220746800) (lf 99516339626117)) (node (lf 31339638579237) (lf 963886881576763476) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 9371954890327439704108) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 6125057697579801018376) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 1335443) (lf 16577896691) (lf 9445795892225754628108) (lf 1335443)) (node (lf 6509797401) (lf 3309935) (lf 6509797401) (lf 6509797401)) (node (lf 12953559197) (lf 8855301925681393827856) (lf 12953559197) (lf 12953559197)) (node (lf 1108007568553951382) (lf 7896161332227578953792) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 13624254603) (lf 140753327849660) (lf 9076545771971115532324) (lf 13624254603)) (node (lf 1400875) (lf 878287699444989976) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 9371810764144247308312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338129) (lf 747682759824424974) (lf 6510338129) (lf 6510338129))) (node (node (lf 5436219409) (lf 3326229) (lf 8560081975002093977638) (lf 5436219409)) (node (lf 1450033) (lf 864790095440904244) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 8265042150715703230492) (lf 1679437) (lf 1679437)) (node (lf 7986864231) (lf 107760394469432) (lf 7986864231) (lf 7986864231))) (node (node (lf 5838659591) (lf 3211591) (lf 127550328864824) (lf 5838659591)) (node (lf 1098981675319574692) (lf 1144037459110920259) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101206733) (lf 8265006131814288850990) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735783) (lf 9002758780282980319240) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 10000375941) (lf 2007221) (lf 1152999578522812430) (lf 10000375941)) (node (lf 3557138469) (lf 3187075) (lf 3557138469) (lf 3557138469)) (node (lf 516143) (lf 9371954874934276915216) (lf 516143) (lf 516143)) (node (lf 761939) (lf 8265105225299742343240) (lf 761939) (lf 761939))) (node (node (lf 95118293049483) (lf 70927023611969) (lf 1044925280483213348) (lf 95118293049483)) (node (lf 59926403915789) (lf 1080947480969371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023044231) (lf 9371909843336049639448) (lf 127008023044231) (lf 127008023044231)) (node (lf 140752589652176) (lf 1062934734143586324) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 936845489248239752) (lf 3162407) (lf 9445669805729839185958) (lf 936845489248239752)) (node (lf 62125695672337) (lf 900825489529700416) (lf 62125695672337) (lf 62125695672337)) (node (lf 100344827939107644646129676) (lf 9371954881531346681884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 1062957274601717828) (lf 1908841) (lf 1908841))) (node (node (lf 5972893719) (lf 3260753) (lf 1044942872669519940) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 6346382602065745772560) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839167571) (lf 7527136372163099492404) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202605) (lf 1152996279987929096) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 9597689991) (lf 16577880279) (lf 1153002877057695764) (lf 9597689991)) (node (lf 127005875364007) (lf 878287698908119056) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197744817) (lf 7895981166252251250712) (lf 141300197744817) (lf 141300197744817)) (node (lf 1663131) (lf 738675560167014408) (lf 1663131) (lf 1663131))) (node (node (lf 7527046286980976582788) (lf 17248952513) (lf 891802892078989348) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 954848888547205148) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745221) (lf 7084333436405832597532) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892547) (lf 882795697320525860) (lf 1892547) (lf 1892547))) (node (node (lf 83417800140907063963435012) (lf 3457327) (lf 7305793455477668479024) (lf 83417800140907063963435012)) (node (lf 1080969475564880044) (lf 1144019866924638272) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14027415751) (lf 7379562415175108132908) (lf 14027415751) (lf 14027415751)) (node (lf 15906726059) (lf 129752774836312) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268885140) (lf 3293529) (lf 9445831952908610863174) (lf 10268885140)) (node (lf 4362543157) (lf 7895981161854204739600) (lf 4362543157) (lf 4362543157)) (node (lf 102762089264516544363790356) (lf 9371900851529957670964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926083956785) (lf 9076861008551869251592) (lf 70926083956785) (lf 70926083956785))))) (node (node (node (node (lf 1106053) (lf 141303419314385) (lf 1071933684510556172) (lf 1106053)) (node (lf 237593) (lf 3260777) (lf 9076897092324469669996) (lf 237593)) (node (lf 1466523) (lf 7084369458605781860368) (lf 1466523) (lf 1466523)) (node (lf 65426915254295) (lf 9371954895824997842998) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 110511187435657) (lf 17181868264) (lf 1153003976569585686) (lf 110511187435657)) (node (lf 7046832165) (lf 963877532305375248) (lf 7046832165) (lf 7046832165)) (node (lf 97926681115943860034904130) (lf 7379517368183718068248) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8523620447) (lf 85221546852364) (lf 8523620447) (lf 8523620447))) (node (node (lf 26939175854089) (lf 3178761) (lf 8781695104366632828964) (lf 26939175854089)) (node (lf 97318524477583) (lf 1008900885470511148) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 7896026204447548293148) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 96767425577008) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822122132367603810436) (lf 3375425) (lf 891820483057057848) (lf 7822122132367603810436)) (node (lf 64325255864357) (lf 1080980471888609364) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 7527082325669036064814) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 7305649318299359805448) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 872488965) (lf 16309182643) (lf 6493992582353198022670) (lf 872488965)) (node (lf 4362280977) (lf 3457393) (lf 4362280977) (lf 4362280977)) (node (lf 1548469) (lf 8265042144118633463824) (lf 1548469) (lf 1548469)) (node (lf 53332287348821) (lf 8265105220901695832128) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 24740957888523) (lf 115457138711704186634616894) (lf 7305703376888051138596) (lf 24740957888523)) (node (lf 7181033515) (lf 819738699561877528) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504451858498) (lf 8265042148516679974936) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 70925010280529) (lf 882783600545136654) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 97316511015049) (lf 3391773) (lf 882796790993584166) (lf 97316511015049)) (node (lf 62125695688749) (lf 1008905283517022260) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551710789) (lf 7896125283639350624284) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798631) (lf 127553751547960) (lf 7986798631) (lf 7986798631))) (node (node (lf 118207768879251) (lf 3342663) (lf 1108015258624950328) (lf 118207768879251)) (node (lf 1098981675319459988) (lf 5756068777307456864272) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16174948553) (lf 8855337970971087274030) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735727) (lf 7305703361494888349704) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 13221666949) (lf 16443547861) (lf 738671706507608084) (lf 13221666949)) (node (lf 99517413499013) (lf 3383707) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 6641530511643681980440) (lf 12953575599) (lf 12953575599)) (node (lf 680011) (lf 8855392030659290234956) (lf 680011) (lf 680011))) (node (node (lf 112709673787525) (lf 17249067249) (lf 1107975676205924388) (lf 112709673787525)) (node (lf 90673421238059478307651596) (lf 878296495806578716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166964805) (lf 6420241642551826022428) (lf 48933166964805) (lf 48933166964805)) (node (lf 827459) (lf 747682760361295894) (lf 827459) (lf 827459))) (node (node (lf 12013707411) (lf 3375401) (lf 9076861025044543668262) (lf 12013707411)) (node (lf 62126769446929) (lf 954868685058244672) (lf 62126769446929) (lf 62126769446929)) (node (lf 112713566560397) (lf 7527055302971760164908) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145191) (lf 108862053744710) (lf 16175145191) (lf 16175145191))) (node (node (lf 1677893641) (lf 3391829) (lf 1153029265337024580) (lf 1677893641)) (node (lf 135802505322663) (lf 7084252365015470014480) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 7527172400960118521908) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 8560172030501967134728) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 10134610055) (lf 17114783927) (lf 6493992586751244533782) (lf 10134610055)) (node (lf 1035927981531652258) (lf 783715955024183312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 140750441922748) (lf 6641611576436974796824) (lf 140750441922748) (lf 140750441922748)) (node (lf 6510321741) (lf 882790748243132424) (lf 6510321741) (lf 6510321741))) (node (node (lf 3154239495) (lf 17248821441) (lf 9002902910864219226148) (lf 3154239495)) (node (lf 8707655931444491223180) (lf 1008892084880957468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852041) (lf 7895990175650529263644) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925283) (lf 90168208588836) (lf 1925283) (lf 1925283))) (node (node (lf 83418980840616371656237060) (lf 3424565) (lf 8707746005082144538672) (lf 83418980840616371656237060)) (node (lf 1080969475564863632) (lf 1008916280780783688) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16040845521) (lf 8855301941074556616748) (lf 16040845521) (lf 16040845521)) (node (lf 62129722662989) (lf 1071984265065775208) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1286299) (lf 3440987) (lf 1107999865461997648) (lf 1286299)) (node (lf 499763) (lf 6641611572038928285712) (lf 499763) (lf 499763)) (node (lf 102762974726248130400518164) (lf 9371954894725486215220) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 111225898279995991730552880) (lf 6051171644292049518604) (lf 111225898279995991730552880) (lf 111225898279995991730552880))))) (node (node (node (node (lf 1597573) (lf 9445818464107210014928) (lf 8707745985290935238668) (lf 1597573)) (node (lf 204817) (lf 3244397) (lf 204817) (lf 204817)) (node (lf 4362575925) (lf 8264961079325340647440) (lf 4362575925) (lf 4362575925)) (node (lf 103367511432038389123694614) (lf 8265042170506912530496) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 900803498022609030) (lf 17248985277) (lf 7231871364596804927524) (lf 900803498022609030)) (node (lf 3825606665) (lf 1080953530431176720) (lf 3825606665) (lf 3825606665)) (node (lf 97926681115943859833552900) (lf 8855256894083166552088) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040479) (lf 85221547114508) (lf 1040479) (lf 1040479))) (node (node (lf 1140957193) (lf 3195149) (lf 9076861023945032040484) (lf 1140957193)) (node (lf 131404458746023) (lf 1080971124496269356) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 7379562406379015110684) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 96767425839152) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957885309060) (lf 3547567) (lf 1107993268392067128) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 1008923977362178134) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843385361) (lf 8855247898978539700270) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438291503) (lf 8781388844198808289288) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 4630618117) (lf 13724904574675183108148) (lf 7674584203072756809742) (lf 4630618117)) (node (lf 10625756967207180632080) (lf 3309941) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1564735) (lf 7896125277042280857616) (lf 1564735) (lf 1564735)) (node (lf 53332287348761) (lf 9371954901322555981888) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 24740957888517) (lf 1153061708850118878) (lf 8781442902787499622436) (lf 24740957888517)) (node (lf 11745452171) (lf 900809545872900120) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504384708614) (lf 7896125281440327368728) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 106390194929471084095537232) (lf 738675560972320788) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 114908697043081) (lf 3359007) (lf 1062940778772758566) (lf 114908697043081)) (node (lf 35737416622097) (lf 900819991971561526) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928820162629) (lf 7896161312436369653788) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 140747891277880) (lf 15638257863) (lf 15638257863))) (node (node (lf 819738705199775878) (lf 3391821) (lf 7674737355146901635140) (lf 819738705199775878)) (node (lf 65424767508503) (lf 6715299469142098378768) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948497) (lf 8265096203806836424750) (lf 16174948497) (lf 16174948497)) (node (lf 16040943791) (lf 9002803816279254106120) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1543577607) (lf 69826975260727) (lf 738671708655091732) (lf 1543577607)) (node (lf 1026919682631049378) (lf 3506559) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114325167) (lf 7526974227183351070744) (lf 17114325167) (lf 17114325167)) (node (lf 1810643) (lf 8855446078252865290324) (lf 1810643) (lf 1810643))) (node (node (lf 95118293049477) (lf 17249067233) (lf 882795692824231972) (lf 95118293049477)) (node (lf 97318390292621) (lf 810733699330375708) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 7379472334386467536924) (lf 57729796874311) (lf 57729796874311)) (node (lf 942187) (lf 1062934734277804054) (lf 942187) (lf 942187))) (node (node (lf 1220629) (lf 3391789) (lf 936845484885475376) (lf 1220629)) (node (lf 106114751783057) (lf 963877535526600768) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306960629957) (lf 7379508371979579588652) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241481) (lf 1098987171132375110) (lf 15638241481) (lf 15638241481))) (node (node (lf 48932092846101) (lf 3408215) (lf 936857580050448454) (lf 48932092846101)) (node (lf 1107989974220161174) (lf 8264843985735028801552) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48933972369477) (lf 8855337974269622157364) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856716849) (lf 8560181037701221892104) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 13355901063) (lf 140204310421719) (lf 7674584207470803320854) (lf 13355901063)) (node (lf 3288653861) (lf 810727102260609040) (lf 3288653861) (lf 3288653861)) (node (lf 565315) (lf 7822203197156533583896) (lf 565315) (lf 565315)) (node (lf 6241755165) (lf 1044920334828765192) (lf 6241755165) (lf 6241755165))) (node (node (lf 96216999387271) (lf 3195139) (lf 8707800041680603316260) (lf 96216999387271)) (node (lf 1433647) (lf 1080971123422527516) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 6715425576528734748700) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 1071946881670430756) (lf 1876069) (lf 1876069))) (node (node (lf 99516339626131) (lf 3408183) (lf 891809489148756016) (lf 99516339626131)) (node (lf 7717953587) (lf 954875284275494988) (lf 7717953587) (lf 7717953587)) (node (lf 14966907023) (lf 9371846803936382615596) (lf 14966907023) (lf 14966907023)) (node (lf 16175177963) (lf 1099009161364930670) (lf 16175177963) (lf 16175177963))) (node (node (lf 1946329101) (lf 3375457) (lf 9445777915210640457808) (lf 1946329101)) (node (lf 417835) (lf 7895990169053459496976) (lf 417835) (lf 417835)) (node (lf 121510330671253) (lf 7822284278442500816950) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107185) (lf 738667308461096972) (lf 132507192107185) (lf 132507192107185)))))) (node (node (node (node (node (lf 90117) (lf 141303419363505) (lf 8560027917512914272268) (lf 90117)) (node (lf 990878240020267148) (lf 3162467) (lf 1062977062656868440) (lf 990878240020267148)) (node (lf 1548467) (lf 7379508356586416799760) (lf 1548467) (lf 1548467)) (node (lf 1098995421161226388) (lf 7896107283534492270646) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 79791760533807327459983364) (lf 17249001705) (lf 9002749780780306956310) (lf 79791760533807327459983364)) (node (lf 3288653833) (lf 878307490117713936) (lf 3288653833) (lf 3288653833)) (node (lf 1630403) (lf 7084360455804573614104) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 1153006725885853704) (lf 14832804045) (lf 14832804045))) (node (node (lf 783705509597364358) (lf 3318163) (lf 1044925280483475492) (lf 783705509597364358)) (node (lf 91276186993368266130636814) (lf 864785697394393132) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147913) (lf 8264952078723155656732) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 882796796832153638) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190661) (lf 3359035) (lf 9445669811227397324848) (lf 99516071190661)) (node (lf 16308953267) (lf 1080976073842098252) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065159822) (lf 8855392013067104190508) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057823949) (lf 9445363544462503018504) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 1204363) (lf 1990771) (lf 9445669791436188024844) (lf 1204363)) (node (lf 794689) (lf 3244399) (lf 794689) (lf 794689)) (node (lf 4094009373) (lf 7822284257551779889168) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 8265060184905422045248) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 5033287691) (lf 140753864851676) (lf 8707610890496253411364) (lf 5033287691)) (node (lf 10920940892388130586632) (lf 1144021517400522768) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 117111747289221) (lf 7896071238244798824472) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587351) (lf 1153006726154289164) (lf 17114587351) (lf 17114587351))) (node (node (lf 44533509398541) (lf 3244303) (lf 7305703377987562766374) (lf 44533509398541)) (node (lf 8781505959783715651726) (lf 1008901980485607470) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 8855301932278463594524) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 1107982275759226928) (lf 7986815079) (lf 7986815079))) (node (node (lf 3691175955) (lf 3293509) (lf 1153030364848504888) (lf 3691175955)) (node (lf 103915996881045) (lf 1080987063388209219) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716473473078722576) (lf 7379562416274619760686) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13503584176538450182190) (lf 7674593206973476683784) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 10000343173) (lf 16443662517) (lf 9076536752677232869390) (lf 10000343173)) (node (lf 1400995) (lf 3309943) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 8855401004873196158992) (lf 4228309039) (lf 4228309039)) (node (lf 12691760790363645214744) (lf 7896161336625625464904) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 86321394720907) (lf 2105473) (lf 891802890870915108) (lf 86321394720907)) (node (lf 26941055082509) (lf 1008895936929988632) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909063) (lf 9371900836136794882072) (lf 15503909063) (lf 15503909063)) (node (lf 140752589668572) (lf 936833944576983060) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7674638247921714299016) (lf 3522847) (lf 891803991590617126) (lf 7674638247921714299016)) (node (lf 7583703085) (lf 1008906383028650038) (lf 7583703085) (lf 7583703085)) (node (lf 100344237589254090412032012) (lf 8855401011470265925660) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 936856482887630916) (lf 16577781959) (lf 16577781959))) (node (node (lf 1253401) (lf 3178833) (lf 8560226106682844512324) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 8264825971336519286800) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353681) (lf 8264961099116549947444) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017710) (lf 74772696727560) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 4764852231) (lf 13798700558169410289718) (lf 9076536755975767752724) (lf 4764852231)) (node (lf 3691372583) (lf 878285499884830736) (lf 3691372583) (lf 3691372583)) (node (lf 8657575993) (lf 7084324427007554584600) (lf 8657575993) (lf 8657575993)) (node (lf 1826971) (lf 698136016694919176) (lf 1826971) (lf 1826971))) (node (node (lf 7527046280383705464964) (lf 2105569) (lf 9076680879959936892964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 900805692213452828) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852101) (lf 8855211860285916020764) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876131) (lf 792723702625468452) (lf 1876131) (lf 1876131))) (node (node (lf 29139004465157) (lf 3359023) (lf 1098975073886732336) (lf 29139004465157)) (node (lf 132503030833297) (lf 1080969474624847936) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707854109071898132620) (lf 7527091331768779194412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288176133265261412394) (lf 1071971070926241872) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 84122774184073) (lf 3211609) (lf 9076861042636729712710) (lf 84122774184073)) (node (lf 31339772813337) (lf 7379472327789397770256) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327403610133) (lf 7896161325630509187124) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722499121) (lf 1044909887320686600) (lf 62129722499121) (lf 62129722499121))))) (node (node (node (node (lf 548871) (lf 141303419347153) (lf 747674507715854348) (lf 548871)) (node (lf 188431) (lf 3178857) (lf 1153055653616320600) (lf 188431)) (node (lf 1564843) (lf 8264952072126085890064) (lf 1564843) (lf 1564843)) (node (lf 65426915254355) (lf 8265060179407863906358) (lf 65426915254355) (lf 65426915254355))) (node (node (lf 84122371432581) (lf 17181884660) (lf 882787994900561942) (lf 84122371432581)) (node (lf 7046750217) (lf 954842291477438480) (lf 7046750217) (lf 7046750217)) (node (lf 46734412161093) (lf 8855247886883911794712) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 738667312957390860) (lf 14832738461) (lf 14832738461))) (node (node (lf 26939175854093) (lf 3482023) (lf 1107975676206186532) (lf 26939175854093)) (node (lf 91277957943850287122137102) (lf 954857684640227372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035209) (lf 7379517370382741323804) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 1044926383417786406) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108525670533) (lf 3506491) (lf 9445777897618454413360) (lf 117108525670533)) (node (lf 31339638579221) (lf 1008922871206674499) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 6715425586424339398702) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 6493992579054663139336) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1597587) (lf 16443662547) (lf 6051198666989325418510) (lf 1597587)) (node (lf 4362313745) (lf 3342703) (lf 4362313745) (lf 4362313745)) (node (lf 1581245) (lf 9371810759746200797200) (lf 1581245) (lf 1581245)) (node (lf 1108003719927611542) (lf 8265096213702441074752) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 13624270987) (lf 134156258083004) (lf 9445480653445977653284) (lf 13624270987)) (node (lf 3154485291) (lf 774702703288090648) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 7527172385566955733016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510321753) (lf 792718756098211854) (lf 6510321753) (lf 6510321753))) (node (node (lf 79724190736521) (lf 3277079) (lf 8781442903887011250214) (lf 79724190736521)) (node (lf 3288719405) (lf 954862082686738484) (lf 3288719405) (lf 3288719405)) (node (lf 44535388921925) (lf 8855337961075482624028) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927751) (lf 108862053597240) (lf 7449927751) (lf 7449927751))) (node (node (lf 5838921751) (lf 3227975) (lf 140746079010872) (lf 5838921751)) (node (lf 1098981675319574676) (lf 1144046257687216240) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16174948557) (lf 8855301942174068244526) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 9445480638052814864392) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 11074117765) (lf 16443547861) (lf 9076861011850404134926) (lf 11074117765)) (node (lf 3557072901) (lf 3219847) (lf 3557072901) (lf 3557072901)) (node (lf 8523341871) (lf 9372026932528314974224) (lf 8523341871) (lf 8523341871)) (node (lf 761931) (lf 8855446071655795523656) (lf 761931) (lf 761931))) (node (node (lf 112710479093899) (lf 70926084087873) (lf 1062939679261130788) (lf 112710479093899)) (node (lf 90671650296583557193433100) (lf 1143997876692082712) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 8855446045267516456984) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843877) (lf 1071941933398343700) (lf 843877) (lf 843877))) (node (node (lf 1204243) (lf 3227943) (lf 1044926379995103270) (lf 1204243)) (node (lf 4362477585) (lf 900827140743299136) (lf 4362477585) (lf 4362477585)) (node (lf 100344827939109294114897932) (lf 9372026939125384740892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584161893) (lf 1071964473856475204) (lf 7584161893) (lf 7584161893))) (node (node (lf 31337759301641) (lf 3293521) (lf 1062957271447437380) (lf 31337759301641)) (node (lf 100617327796375) (lf 6420169578360718196752) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150867) (lf 7822284277342989189172) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 7305793433487435923464) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 10134560903) (lf 16577880247) (lf 1153002877057957908) (lf 10134560903)) (node (lf 127005338427527) (lf 774708755769425936) (lf 127005338427527) (lf 127005338427527)) (node (lf 141300197728433) (lf 8264916047727113371672) (lf 141300197728433) (lf 141300197728433)) (node (lf 999920077649821850) (lf 747682759421771784) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1171471) (lf 17248821441) (lf 8560181053094384680996) (lf 1171471)) (node (lf 130304812884109) (lf 954870333855924252) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933166948361) (lf 7379481341585722294300) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892515) (lf 891802896575283236) (lf 1892515) (lf 1892515))) (node (node (lf 83418980732527781374738436) (lf 3506479) (lf 7674728336952530599984) (lf 83418980732527781374738436)) (node (lf 1080961229026328720) (lf 918844286085726280) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14966988999) (lf 7527136367765052981292) (lf 14966988999) (lf 14966988999)) (node (lf 16040943819) (lf 130852286480472) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122707067016) (lf 3342681) (lf 1044949469739286608) (lf 84122707067016)) (node (lf 3825639449) (lf 8264916043329066860560) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400632852) (lf 8265105214304626065460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225898279995991999184944) (lf 9445795890026731372552) (lf 111225898279995991999184944) (lf 111225898279995991999184944))))) (node (node (node (node (lf 1138821) (lf 141303419314353) (lf 1152998479011184652) (lf 1138821)) (node (lf 237585) (lf 3309929) (lf 9445831973799331790956) (lf 237585)) (node (lf 1400987) (lf 7379517363785671557136) (lf 1400987) (lf 1400987)) (node (lf 65426780905495) (lf 7527172407557188288576) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 684626317392527492) (lf 1040507) (lf 9076861016248450646038) (lf 684626317392527492)) (node (lf 3825508361) (lf 1008895936393117712) (lf 3825508361) (lf 3825508361)) (node (lf 97926090784102505085681668) (lf 7527091320773662916632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 794719) (lf 882790748511567884) (lf 794719) (lf 794719))) (node (node (lf 44531361898505) (lf 3211529) (lf 9003056033251550101540) (lf 44531361898505)) (node (lf 131403519221927) (lf 1008900880973979692) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044945627757707400) (lf 8264961085922410414108) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443613413) (lf 882802294390292528) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957885309074) (lf 3408193) (lf 936856480001851448) (lf 7822230220957885309074)) (node (lf 64325255864341) (lf 1144030862041055299) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 7822230230848925761582) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 7674584199774221926408) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1409359877) (lf 1108019665060905138) (lf 738668407972724750) (lf 1409359877)) (node (lf 6509764625) (lf 3482023) (lf 6509764625) (lf 6509764625)) (node (lf 12684992669) (lf 8855337954478412857360) (lf 12684992669) (lf 12684992669)) (node (lf 48934106603593) (lf 8855401031261475225664) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 24740957921293) (lf 115457138711704186097745982) (lf 7674638258362913259556) (lf 24740957921293)) (node (lf 11745468587) (lf 864780748853870616) (lf 11745468587) (lf 11745468587)) (node (lf 12027664485213765386246) (lf 8855337958876459368472) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6510288977) (lf 1044920335231418382) (lf 6510288977) (lf 6510288977))) (node (node (lf 114908697059465) (lf 3440925) (lf 936839987327336486) (lf 114908697059465)) (node (lf 4362477615) (lf 1008905279020490804) (lf 4362477615) (lf 4362477615)) (node (lf 42336231399437) (lf 8265060165114212745244) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 129752774836280) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615582834823) (lf 3408201) (lf 1153051255569743928) (lf 100615582834823)) (node (lf 1499191) (lf 6346364587667236257808) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 7822338317239982850094) (lf 14027399313) (lf 14027399313)) (node (lf 16175194287) (lf 7674638242969750470664) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 13221798021) (lf 16443547829) (lf 7231862348601457147924) (lf 13221798021)) (node (lf 125906229502117) (lf 3408255) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 6715317487938654404632) (lf 17114341567) (lf 17114341567)) (node (lf 1007691) (lf 8855446073854818779212) (lf 1007691) (lf 1007691))) (node (node (lf 95118293082253) (lf 17249067233) (lf 1153011673150717988) (lf 95118293082253)) (node (lf 90673421238057828838834188) (lf 783715955829489692) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259987013) (lf 6641602571436743295004) (lf 57729259987013) (lf 57729259987013)) (node (lf 876647) (lf 792718756635082774) (lf 876647) (lf 876647))) (node (node (lf 14161191059) (lf 3424553) (lf 9445804913718660546598) (lf 14161191059)) (node (lf 106114751783085) (lf 954868679756505152) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323589) (lf 8264925065921484406828) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 1044943975603830854) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3825410069) (lf 3424597) (lf 9445777908613570691140) (lf 3825410069)) (node (lf 135801968320663) (lf 7379400270195359711248) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 7822320306140008218676) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 9445615746041636225032) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 11208351879) (lf 16577781975) (lf 738672806019235862) (lf 11208351879)) (node (lf 1035923583015338118) (lf 783705504496336912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620231151792) (lf 6715398552731947221016) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510321693) (lf 891797947497889800) (lf 6510321693) (lf 6510321693))) (node (node (lf 9961448974183116652550) (lf 141303419248833) (lf 9445624768634053771300) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 1008913529384468508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 8264925057125391384604) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 1044925283906158628) (lf 1990851) (lf 1990851))) (node (node (lf 86321931657363) (lf 3473717) (lf 9076680886557006659632) (lf 86321931657363)) (node (lf 1466419) (lf 1144024264971190339) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 7527172396562072010796) (lf 16040730767) (lf 16040730767)) (node (lf 62129722466349) (lf 1071986464089030764) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269907) (lf 3473755) (lf 1153035862406791248) (lf 1269907)) (node (lf 499755) (lf 7084333429808762830864) (lf 499755) (lf 499755)) (node (lf 134704470319301) (lf 9372026952319524274228) (lf 134704470319301) (lf 134704470319301)) (node (lf 111225898279994892218925104) (lf 6051198665889813790732) (lf 111225898279994892218925104) (lf 111225898279994892218925104))))) (node (node (node (node (lf 1138823) (lf 8892402629997261095088) (lf 891789697939456012) (lf 1138823)) (node (lf 532505) (lf 3260781) (lf 532505) (lf 532505)) (node (lf 4362575917) (lf 8855256889685120040976) (lf 4362575917) (lf 4362575917)) (node (lf 135804116164807) (lf 8855337980866691924032) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 900803498022609028) (lf 17248919741) (lf 7305658340891777351716) (lf 900803498022609028)) (node (lf 7046897713) (lf 1080943082922860560) (lf 7046897713) (lf 7046897713)) (node (lf 117111747322053) (lf 9371765728147973521432) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321431) (lf 1044920335097200652) (lf 15101321431) (lf 15101321431))) (node (node (lf 26939175837705) (lf 3244301) (lf 9445795905419894161444) (lf 26939175837705)) (node (lf 131403384938639) (lf 864786796906020910) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181279307) (lf 7527136358968959959068) (lf 7181279307) (lf 7181279307)) (node (lf 16443547813) (lf 1044931880975925296) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 3178821) (lf 1153029265336860728) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 1080981565829988419) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192721) (lf 9371756733043346669614) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541573222) (lf 9002749773083725561864) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 2483200005) (lf 2007283) (lf 738668410120208398) (lf 2483200005)) (node (lf 303139) (lf 3342709) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 8265060158517142978576) (lf 4362592311) (lf 4362592311)) (node (lf 53332287332425) (lf 9372026958916594040896) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 42334217805837) (lf 1153061708850118846) (lf 9002803831672416895012) (lf 42334217805837)) (node (lf 15772016811) (lf 900827138058944536) (lf 15772016811) (lf 15772016811)) (node (lf 14430052551) (lf 8265060162915189489688) (lf 14430052551) (lf 14430052551)) (node (lf 141302345490641) (lf 747682760227078164) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 114910844559501) (lf 3408159) (lf 1071947978161717286) (lf 114910844559501)) (node (lf 62126769446959) (lf 900819985864613942) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388872717) (lf 8265096193911231774748) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 140746079297592) (lf 15638257831) (lf 15638257831))) (node (node (lf 963853893275631750) (lf 3440973) (lf 891820484265033796) (lf 963853893275631750)) (node (lf 65424633258023) (lf 7084234350616960499728) (lf 65424633258023) (lf 65424633258023)) (node (lf 114912724066449) (lf 8265105211006091182126) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114718439) (lf 9445525674049088651272) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 2617319431) (lf 69826975162423) (lf 8560027921910960783380) (lf 2617319431)) (node (lf 1026915284114751620) (lf 3539327) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1144019871287656622) (lf 7895909108658213191704) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1810635) (lf 9371954912317672259668) (lf 1810635) (lf 1810635))) (node (node (lf 112710479093893) (lf 17249067201) (lf 8560172045895129923620) (lf 112710479093893)) (node (lf 130303739125901) (lf 819740898585133084) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453641) (lf 7527046286976412385308) (lf 44535120453641) (lf 44535120453641)) (node (lf 106994141370981130044981282) (lf 1098963531296833558) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 29139004465171) (lf 3440941) (lf 96762929283120) (lf 29139004465171)) (node (lf 132504104607919) (lf 1008911876090232867) (lf 132504104607919) (lf 132504104607919)) (node (lf 130305886822541) (lf 7527082324569524437036) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145161) (lf 114359611883600) (lf 16175145161) (lf 16175145161))) (node (node (lf 3825410057) (lf 3424599) (lf 8560226107782356140102) (lf 3825410057)) (node (lf 1107986125593821334) (lf 8855139796094808195088) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 46734814781461) (lf 9371846808334429126708) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926084186217) (lf 9445624753240890982408) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 13356032135) (lf 140204310323415) (lf 738672808166719510) (lf 13356032135)) (node (lf 3825524773) (lf 819744752043212816) (lf 3825524773) (lf 3825524773)) (node (lf 581699) (lf 7895990173451506008088) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 1062934733338279944) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731956871) (lf 3219847) (lf 8781587017975575740452) (lf 9731956871)) (node (lf 26941189316623) (lf 1144003926019784732) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 7084360458003596869660) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 1071946879522947108) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525670547) (lf 3424567) (lf 8560181059691454447664) (lf 117108525670547)) (node (lf 12282405043) (lf 963882476215304259) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 7822338316140471222316) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873101) (lf 1108016360619688046) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10478164998020038557708) (lf 3408225) (lf 8781713142954398154832) (lf 10478164998020038557708)) (node (lf 1007667) (lf 8264925050528321617936) (lf 1007667) (lf 1007667)) (node (lf 134704470204565) (lf 8265006136212335362102) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 7231862344203410636812) (lf 141303419363561) (lf 141303419363561)))))) (node (node (node (node (node (lf 155653) (lf 141303419347177) (lf 8707601870102859120652) (lf 155653)) (node (lf 990895282651873428) (lf 3309923) (lf 1071984262045827160) (lf 990895282651873428)) (node (lf 1548459) (lf 7527082309176361648144) (lf 1548459) (lf 1548459)) (node (lf 9003002017000365523092) (lf 8265042165009354391606) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 84122371432583) (lf 17248985321) (lf 9076536757075279380502) (lf 84122371432583)) (node (lf 7046832167) (lf 918823943845543952) (lf 7046832167) (lf 7046832167)) (node (lf 1663171) (lf 7379508360984463310872) (lf 1663171) (lf 1663171)) (node (lf 1810645) (lf 698136016963354636) (lf 1810645) (lf 1810645))) (node (node (lf 1187857) (lf 3326211) (lf 1062939679261392932) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 918828887084204067) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035269) (lf 8855247889082935050268) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 891803996086911014) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108257235077) (lf 3391803) (lf 1044931877553242160) (lf 117108257235077)) (node (lf 8929043885775664726162) (lf 1144026463994478659) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978771065127054) (lf 8265105209906579554348) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175177933) (lf 666607515399782408) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 1335435) (lf 7986913395) (lf 1044912086343942156) (lf 1335435)) (node (lf 1946361873) (lf 3260783) (lf 1946361873) (lf 1946361873)) (node (lf 12953559221) (lf 7896071233846752313360) (lf 12953559221) (lf 12953559221)) (node (lf 1108007568553951430) (lf 8855355995265201438784) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 9597722763) (lf 140753864851644) (lf 8781397866791225835556) (lf 9597722763)) (node (lf 10920940896786848202760) (lf 734172511369134104) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 8412670172896167502018) (lf 8265006119719660945432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2089183) (lf 738675560569667598) (lf 2089183) (lf 2089183))) (node (node (lf 3288473609) (lf 3195157) (lf 7674638259462424887334) (lf 3288473609)) (node (lf 8781505959783715618958) (lf 1008913530592428078) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925323) (lf 9371810766343270563868) (lf 1925323) (lf 1925323)) (node (lf 7047274567) (lf 1153018272033013808) (lf 7047274567) (lf 7047274567))) (node (node (lf 5838659603) (lf 3342661) (lf 114355115524152) (lf 5838659603)) (node (lf 134702322458773) (lf 1080987068958376032) (lf 134702322458773) (lf 134702322458773)) (node (lf 101553901350691461164236816) (lf 7527136368864564609070) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194347) (lf 747672310840082440) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 11074084997) (lf 2007269) (lf 7231916388498450808846) (lf 11074084997)) (node (lf 1466531) (lf 3342711) (lf 1466531) (lf 1466531)) (node (lf 516151) (lf 9371909838938003128336) (lf 516151) (lf 516151)) (node (lf 12691792317210438467608) (lf 8265096218100487585864) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 95117487743115) (lf 70927023743073) (lf 936838887815708708) (lf 95117487743115)) (node (lf 59926672416805) (lf 1008889885857701912) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430036103) (lf 8265105198911463276568) (lf 14430036103) (lf 14430036103)) (node (lf 1153045214564942032) (lf 85222083985428) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 936845489248256140) (lf 3244321) (lf 9445624769733565399078) (lf 936845489248256140)) (node (lf 35737416605713) (lf 1008906378532118582) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827885064449117683724) (lf 9371909845535072895004) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 107762542116932) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301653) (lf 3211601) (lf 8707800059272789360708) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 8855121781696298680336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609772716176) (lf 8855256909476329340980) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 1044909887320424456) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4764917767) (lf 13798732086115580952630) (lf 792714902036152340) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 734172510832263184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657575985) (lf 7379472332187444281368) (lf 8657575985) (lf 8657575985)) (node (lf 1728715) (lf 698139315229851656) (lf 1728715) (lf 1728715))) (node (node (lf 7527046286980976582794) (lf 2105537) (lf 9445615761434799013924) (lf 7527046286980976582794)) (node (lf 130304812916909) (lf 918820090991370268) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729796874309) (lf 9371720694350722990108) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 90170355810340) (lf 1925351) (lf 1925351))) (node (node (lf 46731190509573) (lf 3408175) (lf 1107982273275691056) (lf 46731190509573)) (node (lf 132504104607889) (lf 1080969471201927232) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854107422429315212) (lf 8264961094718503436332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 1153035864219058256) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122707067016) (lf 3227993) (lf 9445795924111591833670) (lf 84122707067016)) (node (lf 4362543159) (lf 7527046280379342618640) (lf 4362543159) (lf 4362543159)) (node (lf 64327135043605) (lf 8265096207105371308084) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153425) (lf 1152996279988191240) (lf 70926084153425) (lf 70926084153425))))) (node (node (node (node (lf 155659) (lf 141303419347121) (lf 792710506137124876) (lf 155659)) (node (lf 516111) (lf 3211625) (lf 9076861061328427384936) (lf 516111)) (node (lf 1564827) (lf 8855247882485865283600) (lf 1564827) (lf 1564827)) (node (lf 65426915254343) (lf 8265096208204882935862) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 110510650499205) (lf 16510779624) (lf 1153003976569323542) (lf 110510650499205)) (node (lf 3825606693) (lf 954870333050617872) (lf 3825606693) (lf 3825606693)) (node (lf 55531042086981) (lf 9371756720948718764056) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810589) (lf 747682759690207244) (lf 1810589) (lf 1810589))) (node (node (lf 44531361898509) (lf 3514795) (lf 1153011673150980132) (lf 44531361898509)) (node (lf 97318524510375) (lf 963864884029186092) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044949476249747652) (lf 7527091322972686172188) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443580645) (lf 1062940781927301158) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136348821) (lf 3522875) (lf 9076861030542101807152) (lf 117110136348821)) (node (lf 64324987412517) (lf 1008922877850550356) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418185) (lf 7084360467899201519662) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676909) (lf 738665109437841416) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 7158066364012550996100) (lf 16443662515) (lf 6051207674188580175886) (lf 7158066364012550996100)) (node (lf 6509797393) (lf 3375473) (lf 6509797393) (lf 6509797393)) (node (lf 12685058221) (lf 7822320286348798918672) (lf 12685058221) (lf 12685058221)) (node (lf 1108007568553853078) (lf 8855392024062220468288) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 7453250302387237781643) (lf 2089087) (lf 792723698129174564) (lf 7453250302387237781643)) (node (lf 3020251147) (lf 783709902542848024) (lf 3020251147) (lf 3020251147)) (node (lf 8412670172895966150788) (lf 7822320290746845429784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321745) (lf 85221681070094) (lf 6510321745) (lf 6510321745))) (node (node (lf 97316511015053) (lf 3326231) (lf 9002803832771928522790) (lf 97316511015053)) (node (lf 35737416622125) (lf 963869282075697204) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162635) (lf 9371846795140289593372) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449927719) (lf 114359611818040) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517546404981246148614) (lf 3260743) (lf 1153049056546455608) (lf 84023517546404981246148614)) (node (lf 1098977826827436180) (lf 1144046255204073539) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14027432081) (lf 9371810776238875213870) (lf 14027432081) (lf 14027432081)) (node (lf 132507192058031) (lf 792708304966385672) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 13221601413) (lf 16443547829) (lf 6125057704176870785044) (lf 13221601413)) (node (lf 6778429477) (lf 3416479) (lf 6778429477) (lf 6778429477)) (node (lf 1040447) (lf 6346382606463792283672) (lf 1040447) (lf 1040447)) (node (lf 778323) (lf 9371954905720602493000) (lf 778323) (lf 778323))) (node (node (lf 86321394720901) (lf 1729453183866765376) (lf 1071946878650089508) (lf 86321394720901)) (node (lf 90673421238059478307651620) (lf 774708756574732316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 9371954879332323426328) (lf 1646665) (lf 1646665)) (node (lf 876645) (lf 738675561106538518) (lf 876645) (lf 876645))) (node (node (lf 1543675923) (lf 3309863) (lf 1153012772662607910) (lf 1543675923)) (node (lf 7583834161) (lf 918839888039215168) (lf 7583834161) (lf 7583834161)) (node (lf 114912724082829) (lf 7084333445201925619756) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161865) (lf 1107993270875504708) (lf 7584161865) (lf 7584161865))) (node (node (lf 48929945346057) (lf 3342673) (lf 1071964470836396100) (lf 48929945346057)) (node (lf 135801968418983) (lf 6641530507245635469328) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309199059) (lf 8265006135112823734324) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 7674728314962298044424) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 11208302727) (lf 17114783975) (lf 9076861015148939018260) (lf 11208302727)) (node (lf 127005875298439) (lf 774698305241579536) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115624304816) (lf 8855211858086892765208) (lf 106115624304816) (lf 106115624304816)) (node (lf 1810525) (lf 792718755695558664) (lf 1810525) (lf 1810525))) (node (node (lf 3154255887) (lf 17248952545) (lf 8707755005684329529380) (lf 3154255887)) (node (lf 6936768500368374268044) (lf 963856087936163868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 7527055294175667142684) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 936838892849070116) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840616371656237074) (lf 3375413) (lf 882802289893998640) (lf 83418980840616371656237074)) (node (lf 8855301943827497320592) (lf 918844288233209928) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040730823) (lf 7822284272944942678060) (lf 16040730823) (lf 16040730823)) (node (lf 1071986469458493610) (lf 140747891277912) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10268885128) (lf 3359067) (lf 1062963868517204048) (lf 10268885128)) (node (lf 4362543129) (lf 8855211853688846254096) (lf 4362543129) (lf 4362543129)) (node (lf 102762974708232082422267924) (lf 8855401024664405458996) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111225344864161882050265136) (lf 9445804897225986129928) (lf 111225344864161882050265136) (lf 111225344864161882050265136))))) (node (node (node (node (lf 1204357) (lf 132506789224625) (lf 7305793435686459179020) (lf 1204357)) (node (lf 532509) (lf 3359083) (lf 532509) (lf 532509)) (node (lf 855787295240175770) (lf 7527091316375616405520) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 103366625961301253300994070) (lf 7822320312737077985344) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 900799099506311300) (lf 1007723) (lf 6494001601647080685604) (lf 900799099506311300)) (node (lf 7046897701) (lf 1008885487811190800) (lf 7046897701) (lf 7046897701)) (node (lf 97926681079912863791333380) (lf 7822239225953552613400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523604055) (lf 891797947766325260) (lf 8523604055) (lf 8523604055))) (node (node (lf 5435957263) (lf 3326217) (lf 9076843009546522525732) (lf 5435957263)) (node (lf 131403519221903) (lf 1008913530458210348) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747592) (lf 8855256896282189807644) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676933) (lf 891809493645049904) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230218758660702340) (lf 3473729) (lf 107758045659192) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 1144030866671910996) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 7896017207143898185774) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574767) (lf 738665111585325064) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 4630585349) (lf 2007157) (lf 7231862345302922264590) (lf 4630585349)) (node (lf 6510092313) (lf 3178869) (lf 6510092313) (lf 6510092313)) (node (lf 1548461) (lf 9371846788543219826704) (lf 1548461) (lf 1548461)) (node (lf 48934106603545) (lf 9371909865326282195008) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 42333143965709) (lf 115457101795695841518534718) (lf 792723700276658212) (lf 42333143965709)) (node (lf 11611234443) (lf 864774695835664408) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 9371846792941266337816) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8657838169) (lf 1062934733740933134) (lf 8657838169) (lf 8657838169))) (node (node (lf 114910844559503) (lf 3473693) (lf 91265371144230) (lf 114910844559503)) (node (lf 3288719377) (lf 1008913530995081268) (lf 3288719377) (lf 3288719377)) (node (lf 59928551710733) (lf 8855355975473992138780) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927463) (lf 130852286480440) (lf 16040927463) (lf 16040927463))) (node (node (lf 118207768879239) (lf 3162443) (lf 1153052355081388088) (lf 118207768879239)) (node (lf 31339772698647) (lf 6420151563962208682000) (lf 31339772698647) (lf 31339772698647)) (node (lf 16175079633) (lf 8265060175009817395246) (lf 16175079633) (lf 16175079633)) (node (lf 17114718443) (lf 792708307113869320) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1105927) (lf 16443416757) (lf 7305649324896429572116) (lf 1105927)) (node (lf 125905692565637) (lf 3441023) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 7084252369413516525592) (lf 12819292335) (lf 12819292335)) (node (lf 12765696389844770111562) (lf 9371954907919625748556) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 112710479126669) (lf 17249067201) (lf 7305793448880598712356) (lf 112710479126669)) (node (lf 90673421238059478307602444) (lf 783712101566103580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 6715389547731715719196) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 85222217941014) (lf 942183) (lf 942183))) (node (node (lf 14161207443) (lf 3457321) (lf 882802288551723056) (lf 14161207443)) (node (lf 97318524526737) (lf 954870336271843392) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724033677) (lf 8855220876281263800364) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257865) (lf 1062958374113345606) (lf 15638257865) (lf 15638257865))) (node (node (lf 5972893717) (lf 3473749) (lf 9076861041537218084932) (lf 5972893717)) (node (lf 855784546461073558) (lf 7822122127965194256400) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8929188018558074372242) (lf 7896107282434980642868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084202577) (lf 7674737322161552801800) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 13355835527) (lf 16577781943) (lf 7231862349700968775702) (lf 13355835527)) (node (lf 1035927981061849222) (lf 878297594512916496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140750441922736) (lf 7084333434206809341976) (lf 140750441922736) (lf 140750441922736)) (node (lf 6241820749) (lf 936833943771676680) (lf 6241820749) (lf 6241820749))) (node (node (lf 96216999387275) (lf 3162371) (lf 936838888352776228) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 1080953531236483100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 8855220867485170778140) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990819) (lf 1044925281758674980) (lf 1990819) (lf 1990819))) (node (node (lf 99516071190675) (lf 3506485) (lf 9445615768031868780592) (lf 99516071190675)) (node (lf 3691421747) (lf 954875276826345507) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 8265042159511796252716) (lf 13624729743) (lf 13624729743)) (node (lf 110016382146554406048989228) (lf 1099008061853302892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1269899) (lf 3490139) (lf 8707908152260916215888) (lf 1269899)) (node (lf 516147) (lf 7379481334988652527632) (lf 516147) (lf 516147)) (node (lf 117112149942421) (lf 7379562420672666271798) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 6051207673089068548108) (lf 132507192107241) (lf 132507192107241))))) (node (node (node (node (lf 1204359) (lf 9445818464107209818288) (lf 9445624755439914237964) (lf 1204359)) (node (lf 794649) (lf 3309933) (lf 794649) (lf 794649)) (node (lf 4362575901) (lf 9371765723749927010320) (lf 4362575901) (lf 4362575901)) (node (lf 118211661586583) (lf 9371846814931498893376) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1138699) (lf 16443613405) (lf 7674593222366639472676) (lf 1138699)) (node (lf 7046832137) (lf 1080971122617221136) (lf 7046832137) (lf 7046832137)) (node (lf 112713432342661) (lf 7379562404179991855128) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 1062934733606715404) (lf 1843423) (lf 1843423))) (node (node (lf 44531361882121) (lf 3260685) (lf 9076870031144286797860) (lf 44531361882121)) (node (lf 7010555477762724118670) (lf 900815593925050414) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12175328511995280900106) (lf 7822284264148849655836) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15369543845) (lf 1062946279485440048) (lf 15369543845) (lf 15369543845))) (node (node (lf 3691192343) (lf 3195205) (lf 936857579513495608) (lf 3691192343)) (node (lf 93091568025198314593222676) (lf 1080981571400237142) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396716473473078755400) (lf 7084369475098456277038) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 110621361578709332567834670) (lf 9445471630853560107016) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 4630683653) (lf 16443662549) (lf 8560027918612425900046) (lf 4630683653)) (node (lf 319523) (lf 3162487) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 8855355968876922372112) (lf 4362592303) (lf 4362592303)) (node (lf 53332287332377) (lf 7822338331533634011208) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 80999653353768227677749252) (lf 1153061708849987774) (lf 9076590807967389319204) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 918817891968114712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503794375) (lf 9371864807339775852568) (lf 15503794375) (lf 15503794375)) (node (lf 141302345474257) (lf 792718756500865044) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 114910844559497) (lf 3440927) (lf 1153012772662345766) (lf 114910844559497)) (node (lf 62125695688721) (lf 954863182198366262) (lf 62125695688721) (lf 62125695688721)) (node (lf 59928820162573) (lf 8855392004271011168284) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 891820488761327684) (lf 16577847527) (lf 16577847527))) (node (node (lf 963870386017198226) (lf 3457357) (lf 8560181070686570725444) (lf 963870386017198226)) (node (lf 65424633258007) (lf 7379382255796850196496) (lf 65424633258007) (lf 65424633258007)) (node (lf 132506252353741) (lf 8855446057362144362542) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452463) (lf 882780298319167496) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 4764803079) (lf 69826975031351) (lf 8707601874500905631764) (lf 4764803079)) (node (lf 1026919682161262724) (lf 3342721) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581121) (lf 8264843990133075312664) (lf 1581121) (lf 1581121)) (node (lf 1810587) (lf 9372026971011221946454) (lf 1810587) (lf 1810587))) (node (node (lf 112711552966797) (lf 141304358904033) (lf 8707745998485074772004) (lf 112711552966797)) (node (lf 103915728511141) (lf 864780749122306076) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745223) (lf 7822194192156302082076) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 747687708499165220) (lf 1892581) (lf 1892581))) (node (node (lf 46731190509587) (lf 3457325) (lf 1044931877552980016) (lf 46731190509587)) (node (lf 132503030849681) (lf 1008911880586788928) (lf 132503030849681) (lf 132503030849681)) (node (lf 8707854109071898132676) (lf 7822230229749414133804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110461640) (lf 114357464399952) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5972893705) (lf 3490135) (lf 9445669823322025230406) (lf 5972893705)) (node (lf 1107989974220062870) (lf 9371648630159615164432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133264076869) (lf 7822338320538517733428) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129722695761) (lf 936823495189987336) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 7305658333200028598407) (lf 9372058511608756486326) (lf 8560027923010472411158) (lf 7305658333200028598407)) (node (lf 2617548809) (lf 819734301515366416) (lf 2617548809) (lf 2617548809)) (node (lf 614467) (lf 8264925054926368129048) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 1071941932593037320) (lf 15101305037) (lf 15101305037))) (node (node (lf 11745239183) (lf 3260675) (lf 9002947946860493013028) (lf 11745239183)) (node (lf 61026184060967) (lf 1144000075715338268) (lf 61026184060967) (lf 61026184060967)) (node (lf 110514274869385) (lf 7379508363183486566428) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 1153011674963247140) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321931657349) (lf 3506487) (lf 9445624775231123537968) (lf 86321931657349)) (node (lf 12148170899) (lf 1008918477656555596) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159878) (lf 8265060173910305767468) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906726093) (lf 1108019659154571380) (lf 15906726093) (lf 15906726093))) (node (node (lf 103914386137229) (lf 3473761) (lf 9076861048134287851600) (lf 103914386137229)) (node (lf 1007659) (lf 8855220860888101011472) (lf 1007659) (lf 1007659)) (node (lf 1098999269653364932) (lf 8855301946572114755638) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074449) (lf 7305649320498383061004) (lf 132507192074449) (lf 132507192074449)))))) (node (node (node (node (node (lf 90119) (lf 132507057856721) (lf 8781388846397831544844) (lf 90119)) (node (lf 990895282651873420) (lf 3342691) (lf 1108015258624950360) (lf 990895282651873420)) (node (lf 1548443) (lf 7822230214356251344912) (lf 1548443) (lf 1548443)) (node (lf 1098999269653250196) (lf 8855337975369133785142) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 110510650499207) (lf 140753999134952) (lf 7674593214670058078230) (lf 110510650499207)) (node (lf 3825524745) (lf 918813493921603600) (lf 3825524745) (lf 3825524745)) (node (lf 1728707) (lf 7822230218754297856024) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 698139315498287116) (lf 14832803997) (lf 14832803997))) (node (node (lf 9346855575561) (lf 3350935) (lf 1071946878650351652) (lf 9346855575561)) (node (lf 91277957880799342247591950) (lf 918828892922937388) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912455598217) (lf 9371756723147742019612) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 936839992360697894) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136316053) (lf 3440955) (lf 1062946276331159600) (lf 117110136316053)) (node (lf 1482805) (lf 963886874261880899) (lf 1482805) (lf 1482805)) (node (lf 1071978770662473870) (lf 8855446056262632734764) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177901) (lf 666607517547266056) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1597579) (lf 7852679251) (lf 9076861010750892507148) (lf 1597579)) (node (lf 4362313753) (lf 3285391) (lf 4362313753) (lf 4362313753)) (node (lf 12953559213) (lf 8265006115321614434320) (lf 12953559213) (lf 12953559213)) (node (lf 999917328870719638) (lf 9371864829330008408128) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 11476770955) (lf 140753864720572) (lf 9002758795676143108132) (lf 11476770955)) (node (lf 10920940896786848186376) (lf 702645109250031640) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 7822338331541218279556) (lf 8855301930079440338968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 738668412469018638) (lf 1843297) (lf 1843297))) (node (node (lf 5435957257) (lf 3277077) (lf 792724799788285990) (lf 5435957257)) (node (lf 8781505959233624260750) (lf 819754099167117364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663115) (lf 7896107269240841109532) (lf 1663115) (lf 1663115)) (node (lf 7047274535) (lf 107762541953080) (lf 7047274535) (lf 7047274535))) (node (node (lf 3691175943) (lf 3162439) (lf 1153035862406725688) (lf 3691175943)) (node (lf 846776247694688404) (lf 1144037461594194016) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14027432137) (lf 7822284274044454305838) (lf 14027432137) (lf 14027432137)) (node (lf 132507192090799) (lf 8560036922513145774088) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 13221568645) (lf 2007253) (lf 8781442890692871716878) (lf 13221568645)) (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 8855446040869469945872) (lf 8523341879) (lf 8523341879)) (node (lf 12691792317210304249880) (lf 8855392028460266979400) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 112709673787531) (lf 70927023743041) (lf 90165859516452) (lf 112709673787531)) (node (lf 59926672416781) (lf 1008913529116033048) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503777927) (lf 8855401009271242670104) (lf 15503777927) (lf 15503777927)) (node (lf 140752589668560) (lf 1044920335634071572) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 936845489248256136) (lf 3326245) (lf 936839987864404006) (lf 936845489248256136)) (node (lf 62126769446957) (lf 1008913531129298998) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114947084) (lf 8855446047466539712540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1044942876092203076) (lf 15503777959) (lf 15503777959))) (node (node (lf 48929945346069) (lf 3244369) (lf 9445669822222513602628) (lf 48929945346069)) (node (lf 93696104730989123407757334) (lf 9371630615761105649680) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 7379562419573154644020) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 1098953083654176776) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4765048839) (lf 17114783987) (lf 81369766494228) (lf 4765048839)) (node (lf 100617059360903) (lf 702640711203520528) (lf 100617059360903) (lf 100617059360903)) (node (lf 96718788228421268288241712) (lf 7527046284777389129752) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1728667) (lf 698140414741495816) (lf 1728667) (lf 1728667))) (node (node (lf 7527046286980775231620) (lf 17248952545) (lf 7674737337554715590692) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 918841536836894748) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 6641611578635998052380) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 90168208326692) (lf 1990887) (lf 1990887))) (node (node (lf 46732801187861) (lf 3440943) (lf 1153018270220484656) (lf 46732801187861)) (node (lf 864788446912544912) (lf 1144019869408149568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898083468) (lf 8855256905078282829868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 127553751547992) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122707067016) (lf 3277145) (lf 9445804931310846591046) (lf 84122707067016)) (node (lf 3825655833) (lf 7822194185559232315408) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632900) (lf 8855392017465150701620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 9445777875628221857800) (lf 62129454063665) (lf 62129454063665))))) (node (node (node (node (lf 77978150488493595035746308) (lf 132507057660081) (lf 882782497342423052) (lf 77978150488493595035746308)) (node (lf 1288081174635397134) (lf 3228009) (lf 9076870070726705397868) (lf 1288081174635397134)) (node (lf 1466539) (lf 9371756716550672252944) (lf 1466539) (lf 1466539)) (node (lf 48934106488855) (lf 8855446061760190873654) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 110511187370117) (lf 17181884648) (lf 936831191771381782) (lf 110511187370117)) (node (lf 3288637449) (lf 963849490866397200) (lf 3288637449) (lf 3288637449)) (node (lf 46734412128261) (lf 7084369463003828371480) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510338135) (lf 792718755963994124) (lf 6510338135) (lf 6510338135))) (node (node (lf 1140973577) (lf 3547567) (lf 8707908128071660404772) (lf 1140973577)) (node (lf 105015240155303) (lf 963877534184423468) (lf 105015240155303) (lf 105015240155303)) (node (lf 936859236700815496) (lf 7822239228152575868956) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638241477) (lf 1071947981182058534) (lf 15638241477) (lf 15638241477))) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 9445795912016963928112) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 1080980466318344259) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 7379508373079091216430) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906480301) (lf 7231862342004387381256) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1089541) (lf 16577880275) (lf 6125057700878335901710) (lf 1089541)) (node (lf 6510092317) (lf 3408241) (lf 6510092317) (lf 6510092317)) (node (lf 12685058205) (lf 7896107262643771342864) (lf 12685058205) (lf 12685058205)) (node (lf 9076798001593970114710) (lf 9371900858127027437632) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1155085) (lf 70927023792239) (lf 7231916400593078714404) (lf 1155085)) (node (lf 7181017131) (lf 810731500307120152) (lf 7181017131) (lf 7181017131)) (node (lf 1630279) (lf 7896107267041817853976) (lf 1630279) (lf 1630279)) (node (lf 8657838173) (lf 882790748645785614) (lf 8657838173) (lf 8657838173))) (node (node (lf 114908697059469) (lf 3375389) (lf 9445525690541763067942) (lf 114908697059469)) (node (lf 26941189365777) (lf 963877534721294388) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388921869) (lf 7822338307344378200092) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798663) (lf 10402594872) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615582834835) (lf 3293511) (lf 1071986461069115448) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 1144046259834699888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 8265042160611307880494) (lf 15101206729) (lf 15101206729)) (node (lf 17114734831) (lf 7231916385199915925512) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 11074183301) (lf 16443416757) (lf 6493992585651732906004) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 3359103) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 6420169582758764707864) (lf 12953575607) (lf 12953575607)) (node (lf 778315) (lf 8265096220299510841420) (lf 778315) (lf 778315))) (node (node (lf 95117487743109) (lf 2105599) (lf 1098968476816965668) (lf 95117487743109)) (node (lf 90673421184014633310388236) (lf 774704902311346204) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 9372026936926361485336) (lf 44535120453701) (lf 44535120453701)) (node (lf 942181) (lf 738672810515529750) (lf 942181) (lf 942181))) (node (node (lf 10134659219) (lf 3326247) (lf 9445777892120896274470) (lf 10134659219)) (node (lf 7583703057) (lf 918841539252813888) (lf 7583703057) (lf 7583703057)) (node (lf 130305886871749) (lf 7379481350381815316524) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960349040712) (lf 1153029267149291588) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 48932092846103) (lf 3375445) (lf 1098986069003272260) (lf 48932092846103)) (node (lf 105015642742935) (lf 6715317483540607893520) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 8855301945472603127860) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202601) (lf 882780299661443080) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 13355786375) (lf 17114783959) (lf 6125057705276382412822) (lf 13355786375)) (node (lf 819750800901554310) (lf 878296495001272336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1153027620231151792) (lf 9371720692151699734552) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510321749) (lf 85221278416904) (lf 6510321749) (lf 6510321749))) (node (node (lf 3154239499) (lf 17248952513) (lf 8781541981979301953572) (lf 3154239499)) (node (lf 8707709976289488486564) (lf 1008895937198424092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333810761) (lf 7822203199355556839452) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925315) (lf 90170356072484) (lf 1925315) (lf 1925315))) (node (node (lf 83418980840614172431630340) (lf 3391797) (lf 8560172052492199690288) (lf 83418980840614172431630340)) (node (lf 1080969475564880016) (lf 963880284506996808) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14027382927) (lf 8265006130714777223212) (lf 14027382927) (lf 14027382927)) (node (lf 1941613) (lf 1062977065811017832) (lf 1941613) (lf 1941613))) (node (node (lf 10268868744) (lf 3391835) (lf 1071971067906162768) (lf 10268868744)) (node (lf 11511056563710617616408) (lf 9371720687753653223440) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 102762974726246480931749908) (lf 8855446060660679245876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111225898279995991998988336) (lf 9445831918823750402056) (lf 111225898279995991998988336) (lf 111225898279995991998988336))))) (node (node (node (node (lf 1335429) (lf 141303419117745) (lf 882782498684698636) (lf 1335429)) (node (lf 794653) (lf 3178861) (lf 794653) (lf 794653)) (node (lf 1548349) (lf 7896026197850478526480) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 7896107289032050409536) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 900803497552822404) (lf 17248985325) (lf 747687701855387684) (lf 900803497552822404)) (node (lf 7046733833) (lf 1008913528579162128) (lf 7046733833) (lf 7046733833)) (node (lf 97926681115941660810297348) (lf 8264961083723387158552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778327) (lf 936833944040112140) (lf 778327) (lf 778327))) (node (node (lf 44533509398543) (lf 3178765) (lf 9445777891021384646692) (lf 44533509398543)) (node (lf 131403384971431) (lf 1080958479508570156) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044949476249731208) (lf 9371765730346996776988) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906676901) (lf 936845489918836784) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230220957683957892) (lf 3522881) (lf 1044942872669356088) (lf 7822230220957683957892)) (node (lf 93089501971846011145191444) (lf 1008923970718318659) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192777) (lf 8264952088618760306734) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324271) (lf 8560027915313891016712) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1409392645) (lf 1675403390463279188) (lf 7305649321597894688782) (lf 1409392645)) (node (lf 6510092305) (lf 3277173) (lf 6510092305) (lf 6510092305)) (node (lf 1548445) (lf 7822338300747308433424) (lf 1548445) (lf 1548445)) (node (lf 53332287348809) (lf 8855446067257749012544) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 42334217707533) (lf 141304358953199) (lf 8560081973902582349860) (lf 42334217707533)) (node (lf 15772000427) (lf 878307490654584856) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 7822338305145354944536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8657838161) (lf 1071941932995690510) (lf 8657838161) (lf 8657838161))) (node (node (lf 97316510998665) (lf 3490077) (lf 1044926379994841126) (lf 97316510998665)) (node (lf 7583703087) (lf 864791194952532022) (lf 7583703087) (lf 7583703087)) (node (lf 51132727140421) (lf 9371864809538799108124) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577798375) (lf 134150821412920) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782161559) (lf 3375437) (lf 1153055653616320568) (lf 118209782161559)) (node (lf 65424767508519) (lf 6641512492847125954576) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206673) (lf 7896161322331974303790) (lf 15101206673) (lf 15101206673)) (node (lf 140203773485231) (lf 8560081958509419560968) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1006706695) (lf 2023543) (lf 7674584206371291693076) (lf 1006706695)) (node (lf 810742502000967812) (lf 3473791) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325175) (lf 7379400274593406222360) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 9371909876321398472788) (lf 1827037) (lf 1827037))) (node (node (lf 112711552868493) (lf 17249067249) (lf 7674728330355460833316) (lf 112711552868493)) (node (lf 97318390292645) (lf 878297595318222876) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852103) (lf 7084324429206577840156) (lf 48933703852103) (lf 48933703852103)) (node (lf 843811) (lf 882790749182656534) (lf 843811) (lf 843811))) (node (node (lf 7748434236364146507923) (lf 3375405) (lf 891809487940681776) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 963875879145463872) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323533) (lf 7084360466799689891884) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145189) (lf 1071965573368102982) (lf 16175145189) (lf 16175145189))) (node (node (lf 48929945329673) (lf 3359063) (lf 9445795923012080205892) (lf 48929945329673)) (node (lf 1107989974220161190) (lf 7895909104260166680592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1744981) (lf 8265042163909842763828) (lf 1744981) (lf 1744981)) (node (lf 70926084202545) (lf 891787498916200456) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 11208417415) (lf 16577650871) (lf 7305649325995941199894) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 810737552788455440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441906352) (lf 7379481339386699038744) (lf 140750441906352) (lf 140750441906352)) (node (lf 6241820701) (lf 85221278679048) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731956875) (lf 3187075) (lf 8560226089090658467876) (lf 9731956875)) (node (lf 8707709976289488437388) (lf 1080949679992627228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99135754527527676485861384) (lf 9371729701549977747484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 1062939682415673380) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108257235091) (lf 3359031) (lf 7674737344151785357360) (lf 117108257235091)) (node (lf 3557187603) (lf 954875276826345539) (lf 3557187603) (lf 3557187603)) (node (lf 16040845511) (lf 8855337969871575646252) (lf 16040845511) (lf 16040845511)) (node (lf 13429720636300764741676) (lf 1108015261108060268) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1286173) (lf 3318163) (lf 8781695128555888640080) (lf 1286173)) (node (lf 516139) (lf 7527055287578597376016) (lf 516139) (lf 516139)) (node (lf 134705007206597) (lf 7527136373262611120182) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107217) (lf 6125057699778824273932) (lf 132507192107217) (lf 132507192107217))))) (node (node (node (node (lf 1335431) (lf 9445818464106941382832) (lf 8560226075896518934540) (lf 1335431)) (node (lf 532497) (lf 3342701) (lf 532497) (lf 532497)) (node (lf 4094074925) (lf 7379562399781945344016) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068487) (lf 7822338327135587500096) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 1006739467) (lf 16443613373) (lf 747687704002871332) (lf 1006739467)) (node (lf 7046897673) (lf 1144003925214478352) (lf 7046897673) (lf 7046897673)) (node (lf 125908377215173) (lf 7527136356769936703512) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114603743) (lf 1071941932861472780) (lf 17114603743) (lf 17114603743))) (node (node (lf 3288473613) (lf 3326221) (lf 9445804912619148918820) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 954858784151855150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679563) (lf 7896071240443822080028) (lf 1679563) (lf 1679563)) (node (lf 1892455) (lf 1071953478740197424) (lf 1892455) (lf 1892455))) (node (node (lf 5838675991) (lf 3227973) (lf 108857557303352) (lf 5838675991)) (node (lf 99517816152213) (lf 1144031961552699459) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632368042000) (lf 7379517380278345973806) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13503521126143666995246) (lf 6494001586253917896712) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 4630814725) (lf 16443662517) (lf 8707601871202370748430) (lf 4630814725)) (node (lf 1351843) (lf 3252619) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 8855391997673941401616) (lf 532543) (lf 532543)) (node (lf 53332287234073) (lf 8265060189303468556360) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 81000833945388945089052676) (lf 1153061708313116862) (lf 9445525689442251440164) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 918841536568459288) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 8265096191712208519192) (lf 13490512007) (lf 13490512007)) (node (lf 1153045214564942032) (lf 85222083723284) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 792713258540826760) (lf 3473695) (lf 882796792335859750) (lf 792713258540826760)) (node (lf 4362477613) (lf 963870381587324982) (lf 4362477613) (lf 4362477613)) (node (lf 59928551661581) (lf 9371900838335818137628) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 891820486613844036) (lf 16040911047) (lf 16040911047))) (node (node (lf 963870386017198214) (lf 3490125) (lf 9445624786226239815748) (lf 963870386017198214)) (node (lf 65424633159703) (lf 7822104113566684741648) (lf 65424633159703) (lf 65424633159703)) (node (lf 132505178579089) (lf 9371954891426951331886) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 891787497708126216) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1543626759) (lf 13798732086116386390070) (lf 8781388850795878055956) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 734170311808974864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 8855139800492854706200) (lf 4362543153) (lf 4362543153)) (node (lf 1827027) (lf 9372026976508780085344) (lf 1827027) (lf 1827027))) (node (node (lf 6346382602072256233604) (lf 141304358772929) (lf 8781532974780047196196) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 864776894858919964) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964745) (lf 7895981168451274506268) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 747687706351681572) (lf 1925349) (lf 1925349))) (node (node (lf 29139004497941) (lf 3506477) (lf 1062946276330897456) (lf 29139004497941)) (node (lf 106114751766673) (lf 1008911876090257472) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117504253868195217548) (lf 8264952087519248678956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 1044949473161969744) (lf 1925227) (lf 1925227))) (node (node (lf 5973155865) (lf 3539287) (lf 1044943972181147718) (lf 5973155865)) (node (lf 35737953558581) (lf 6420241635954756255760) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610181) (lf 8265060178308352278580) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084186193) (lf 8560226073697495678984) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 1122313) (lf 17249001717) (lf 8707601875600417259542) (lf 1122313)) (node (lf 7046750245) (lf 864780748316999696) (lf 7046750245) (lf 7046750245)) (node (lf 680003) (lf 8855220865286147522584) (lf 680003) (lf 680003)) (node (lf 1843421) (lf 1098963530357309448) (lf 1843421) (lf 1843421))) (node (node (lf 11745222795) (lf 3285391) (lf 9076734923155465437220) (lf 11745222795)) (node (lf 61026184060943) (lf 783720904101576748) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035271) (lf 7822230220953321111580) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 792724804284579878) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516339658901) (lf 3522871) (lf 936845485422542896) (lf 99516339658901)) (node (lf 16308936883) (lf 1008918473160097859) (lf 16308936883) (lf 16308936883)) (node (lf 999913480043151502) (lf 8855355984270085161004) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15906726061) (lf 6051162634893771505672) (lf 15906726061) (lf 15906726061))) (node (node (lf 121506572181645) (lf 3490145) (lf 9445795929609149972560) (lf 121506572181645)) (node (lf 11585104751533025017898) (lf 6715425569931664982032) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 990909030104334484) (lf 9371810780636921724982) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074417) (lf 7674584201973245181964) (lf 132507192074417) (lf 132507192074417)))))))
set_option maxRecDepth 524288 in
private def p35542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21940414923a1ce248c39d9365a13a4d8e14390c4924743d486284b580ba11ec143829903c24274859824104e64d3417c831121f640e439584b5134e26ac5248a3f1222248c041800301e54d864d492e0a6bf008c073535da1fa221435a9100a593175c964535b8eca1e429acc62320f14b262ef85e321ae4b2482b53578576105296ac5250ed9219696a899c90c307f40cb46d590ca1b5443053558e72120c43b8881099643f427d90d726a700d49a35351841640e29a7c47b0e5e183425b534d86264a229a5d0b3062609ca171c28921890b6617182d908294d2692b89a88ddb1bb43e1534788f21c142ef8496a59f177c87e462d890613f4967462b8c56197c316534580f61d1c27e8483099609049a281b724a94d1677686a1008e090431480950cca174c2e580fd005a129c15c80c701594d0e2f08496a6834cf49a081ac940712045015341a66226b299fc60f195d4cf63978613096d4cee035809687bb1d0c03784ca87b70f6c20483dca67301040959302a66f252c99aca3f12454cce00a801103714cc6513892a876316dc95543ad8762100c1d6532f8d4212ec312532d8cf64cae34d86c0a4ab01ec92a532983021a1c30053278b6a4c9634e86c4a6471a943d788b8a4c7116493153218cae115c45e41bf8082024c00d80e2837b06fc00e81bca51f21c4947531f847e012c12b531d8a3e15fa98dc67b0d812576519895c815716142be80ab020525864cc8960a6330aac18453178e3a097a98ac5f50cd54c4e3b287c2a5eb4bd4955531188aa0f52987c14f03754c3636e86df0f854c2e47886c6a5e70c24912c893244925669798958a613053c0ca5307814a040a982c6a10cd54c0e05280e2a603086463552f3949a294a0bdc17b25e54bfe10c8221199509de3a28276a5fb195c32d857ca5eb120433d867d09591b2611092f48d8f1b2432b86c6931b296c1ff899913194bee1e292f994aa25ee523897aa5ef120438c84ad0d0e17ec90c52f58432084c62e52f38d0e4862978c2210432087c652422d83e2081a112c225046e08cc1168c54a5df087c10c821318a94bb60fa81f101c14bae2e68832a5d3090c15a802ca5cf2ec410b8bc2a5cb114423652e3803e1bda970c73325bf11ec25a52dd80a2180296dc6630afd4b6623d8067096d28de5138a36a5af0dec20a494d84821d0437b4903929a240c4d784b8a5ab292c48949cb93ee272a969d2c113854b464d38a491221274e52389d2a59f011c25552cd985208545ed52cb8dee20bc33552c980a212aa963cd470426311a962c43d08cd125623c8494a58711ec25852c19492269a95fc21d189d4af632e86690abd4aee68c821b18ad4ae610a8bbaa56f2f040d58bb8a56b01cc959c07b0afd4ac623c86fd09ca1252957c1d50bc232fa956c51f0abd4aae34e86c0905720ac33552a990aa229a074c14f03210396072801301d14a9e2298867254b236c45e484190a2210437b529f88a61a7c46f88bd0e7a10ac33f88a90eca06622a5c69f253d15162a2864b0a954a8e337863b0d714a86342884711554a7e46f929d88a622fa112c22518ba08ac6524225844a08c4690529b8d1222a223bc5250d4a1ed445f840b0ed9066645388a910521c4c37b4193832600540cc447588ee100423a409b8136004404c529980d6026247dc051094d23e600788fb11f11536054854d01c54a5e43388bd0cbe20ca94ad21d13f148fe1a9923e9183116446052938e1e1292948c7110eb94a3e22b88baa51b0f64314837b0b96065a945c73b04e94a26120873b04e54a1e1c18414a50b1a0c2b15283890613fc39c84ca93cf0dec1eb48ff91fe279c3214981944e2602940c481047e014c016527f8d0619aa492ca4b124928865248a209473240c51c456b8ad215ac30e866a9d6f3adc335527d8e3a014c254527b93ee268a005c5e100120004005494782a21052483c907128d49e64f5816b120e24a293bc1f501590c3e187830d0829002e321800b13c6292c05a892502d549d651389e6a4e715bc2b68322a4e3008c0e0526f8e8a09d2936c433040949ae29180ac8317062c0bd802ca4d305dc0c2802c840b1a1c10252678d0617fa932c1f1249d498e35287c1117d4986120874704ed497e2148472a4bb267c48dca3f1235496e2158472a49b07c49265259944e249a50cca3f1431495e525899ca4ab1d1c13a49d794a2275a929ca4d12b1277650089dc921324244ed525193ba28044be524183e24902927c68b249b10a4103524b8d121592924c4272471002e00580010926491e3219245933a292c4f149378d1624da920c68d2481490e4ce8a4b1419490621b8206949f28b43f74a3185660c7a516ca4f14a228b2485c90b146148fe213846ca47b103c193523b8486091420a523985660bca91bc4350f1e22aa914c43b245124c65268930a46b264c4b7ca4d12dd48ce24284870cd548c62e48616a45f0dec159842d082948b6217817f243148ae1038203085e0652914c3750789489e0c381ee94071c642554949949225224cbca5b08ce243e487899691ef23dc50186daa44b22cc911ca5712d328cc4b4496394a2258a910c5cb0c0124e65288938a43f29644a0ca01128148765288a4ea4371094236493783e203742198206921b243449b420583e20604102521983e2081290bc76d082619aa90ac5250af9) (ReplayFast.packedGroup 6 0x132c304907921ea43140e78105012a2cec02380430082435c82b8fff001627aa258c1c5021e3e4c87b90e7020a43142588b6f20f202640498509008643d486b905703b232b4303909c96df0414032809901262cec284804321ea435c82b81cf0c1e27aa258d0c521ce070c258850921ea435c5b781e320ae1784656909d273243fc441888122021b1c87e83ad0c061ad41c98de4995b11ec120873b04ea0ecc1e990ff0e5e18344f44b6fa1ce12c428490d721ea070c862907900ca183c59d875516de1cbc39590ff21f6220c6568733213932b687a91010d6a1b1c87390790c1e43141208275270e4d3423a90b308c238c25b7c47b096e269c9ae8a4921fe278444092cf0c852cee1d983b516dd12c60e190c5020a12c483c81e321ea02540208fff023e0424859903926d642749cb939e8963070c0828065012a005c023804321ae415c9c890f5213a183c39d8275076627aa0e2c10f1f2643dc2588503218a43d40e28097008e010c86b90570bc2076465688472719071639c84830a06132c0e2862321fe43d486286a10c12070c0f181b70362415c9b0909d26b21cc46098b39167627a4045828121ae00b4859870f01ee149c3ae87ff0b054d861209254838b431439c84830a06132c350907926c2025c023804321ae415c0e2938d110243d431485e10b9632b29b0d0790906132c3508eed03d2010c04a8207267e4d82103c483048209cc92a845510ee0f64314840306f60e0432c85cb032e00b40618206a66f4cdc079539590ee0f6a945c1e3012d12c60878f93096243da5b7d09d04824a2a258d0e7218a2dbc9cd87550a1243d4258909d03be4e529d0c04301254e5686b90f5272a4314303804301264e7c87a90c51106220488090fd0bbe1b1c23186b50c8e32944f18475149604dc4ce8fff00724d1a303d0d721ea431482b85e1274243fc44090fd075a0e4c64386038c06196430353a18e6611ec30683b713d112c686281df048209d41e990ff0c1a1cbc1d9847b096127a62f0803d0c86278c4f48a4b13ee267452184970d9e218a9cdd0e716de4e5486290f52736427404b804320ae07649c68881273f4e6487f539d90d61bda9cdd0f521ce090439d8275012e0f4c023804321fe435c82b860d0bc207646568caf0b9617fc32b8624a72b43140e181e321ea415c9ca909d273243fc4418881272e440436390fd075a024435a839318154e6639980670c1a0edc9ae934ea72f415c87a90c51106220488086c721fa0eb435a83931bad4e5687a81c308f6090439d827507660f4c87f872f0c1a12c6258935d935e269c4fb8a49148627844319355104a4e5a5b7d0c521ce41e40328b6f0a1243d486b81cf0c1e4d749ca909d076a27ac82b804301260a0499f90b2a72b4d74873907916de43d430790c5039e1d543ad824104ea09cc9c38455198e4e549c9c45f0686328c91f8c68a6bb439c83c8b6f21ea183c86281cf0a12435c032847b2726427439984b7134e29244f086430c8a177c9ae5397a1fa2214880539396de0244873907921ea183c86287550eb6090413a8273270e11546219393272b42cc9b59350a727117c1a18c25247e2fa24f5c14d0bc206b4321892d131e27aa5b7d079218a2dbc0e181c520ae010c04b4b6fa0f2439c5b7909d272343141da873300ca11ec87a860f096e26b4513892b035a0a040a690b320ae4e3e0218095267f04c49a84b6fa0f2439c120873b04ea2dbc87a9387267d4e3682b90c521fa0eb41c98c8496df1cec120827520f2439c87a860f270e30bc83c90f50c1e2dbc39d824104ea09cc22a90c5011607a49c4936b01ea42cc016845f02a2385c1ec938b910611d29c4d35120f14e1e43b862aa4d7120438784a9095605dc01682b9018e03d4935538583aa415a9c1c48109554e0602181d320ad4dfe0ef90f4a6fb4b7c9bdc0f3266a26aa9bcc68704054dde33286610c494d8684e90c5050242ca25ac99d1496019c9b0410fa1ee043c25a533d8cca189251ec28721391b4636886cf0d96184c99e83b9135e28f4431410fa18a0a1c14c909d021e42ca9bac51f0b054d661db83b526b243fa9b9c1e121e94dc64ce85e11496278c323536f8ec21dd29b6d057029a06b29b5c31125114da637486eb0059043e9448311021e40e29b3c72b0f3d4d9639592dea6ab1ad43224a2b8cfe0ec242fc03301051e7643386f687a301749a743cd879a0f4420a44b5a1ee1e7425a90c48f4713ec3ae44b5a6aa43fc38582870532427485982410e7609d4139934d10120ecc17c831121f61d7481c872900ae43d40f084b521ce13ec86b80350106244c48a8a4b131e26745158a45268e43f44429101115e217c36c87a2a6ab1c2c39b90f5218a0a1c14c81e1096a427485990e7048209d41e9880926aa41e43ae899d00b213ec52590d7122600d40414a3d93ee290a51cc24104e91e763ce9364946b00d42ef9347106e28e44d14923906e218c51a8a4914791e76491936721f243d48628739048209cc17c90ff05320784859934d062243ec81c80570f3a435c27d870f26d11e763948761006a020c48989151496263c4ce8a2b268e43f444291010f9222bc3ce5369a1f643fc39c848309961d74350881306ba230488088af18694d9e39c8483218a0a1c14c909d2166090413a8273269a21dc435830d09961d6496a86f690cb)) (q (ReplayFast.packedGroup 6 0x1d2477690ff0c561b443a7820b0442085c3e29039062204c4139836f260e02545488bd70dba493c256850c8af302b484e8a2500da026402190c50af241e493590b3267e024a2bcd0c5144a01b4021800b0e923bb40a7926b2166025c7c980930a1a223409b84810e3217ec07484ad0d1648aa255c1f9017d0b8e28f85628133026413ad09d015b0b8c0054099a1ce002c86290f509ba415c392847b144a090403680ad20f205343078099096e43fc4d687450af102b6512806d0482439c311800b218a43d426e90570e4a3bb414d8f93216643fc306934f135e269c4fb8a491426290c4f0864326aa175c2f185e1220243f486b87190902011c25684ab012209d41d983cf079606bc431802d0d9e208c3a787c5015a0dbc1b5846b25d21052056c523090209041348313061a0c4437b80ad0ab61db213aca2500160a6c859806d048209d2311d0f5218a002c87b800b218a137482b872508f62894120806d24de43fc3a292c920f2183c25b89ad0af3289c49586230af14b2682b90c524de43fc512806d1f2549be00584dd144a18349a789a9134e292c524891913c2190c2eb85e30bc243f486b87190902011c2568529144a011c0368093020a49ac859813702623ffc81c803703f2027c05f526b8536002a87bc28921390b6609b82d9037d3e4e12083d324dd026623d8098990f4314522c00b14770a6c8594a2580163e4c14f90c4944709cc188935093b703cc04f8ffe93a30be4079492386224e2213ac92304e924b652689d0918311e437e9342905711ec4604155905619ac0aa85d48bf317e498a449788f2125a491c26f0e820c442c0427780ee09041e98276920703fc01648c18c1e12da3cdc24107a6495236ac65513b6291c4f84623876609d230ec7c1118115e60a681c70359081e2bc866a80ab120c03c86230995002e87b80550e72120c00584cd218a081c84e861d00de132c304935921ea1b5437c870f0e1a435c87e85df0f3643fc412873112451e6e103909d218a0a0485990f70daa1c3487e90f50e1e435c2ef80550016133439c84830c3a01bc26593590c4621dc83c938f0f411b568628207213a015487b873900161334241861d00de132c9ac8609125a43fc39882810eba42cc3e288090ffe204c87c90fb22021d8445786d512061e6a4f5c8130eb924b602a800b099a43dc39c84830c3a01bc26590c5040e42743119079050242cc9c790f500aa120c00584cd21ee220487e92c90e72187403784cb10ee186c8628207213a4d643d080470c5a12a4494c6830c011e8687e90c520ae0eb430183931b81187610389eb2139081e86290f700aa1ce4241800b099a3bb4120807b0996182487a861d04e609d41d9887721fe1e8487e8825040e415c1d681d9072624a40239345012d24a682b90fd21ea435c2ef8603270e321c51d81b7131e41e44948cac840f120c03d84cb0d42010c04b809503c6081a3d0c2f921ee015439c800b099a221438691010eba1f143d990fb0e5222bc36a87a1120729045138a248c3b015487b807b218a3e4c9358055218a3e4c96e9397271a43fc87d872921fa209487b90f5001613ac86b870f00aa01ec9b98739099a120c265860910c629144c7892d1206172c30e84ab20f2014402c936c9207015487b873900161334241807b099643d427590d70e1e1a8448190f700aa01ec9b58a22a72f43dc005805500f6133439c848309964e4643b9360a5bb43dc02a807b218a49ac87b888121fe221488090f5001613ac86b870f00aa43ec96e938d87664d8296ec8af0e5243dc02a807b0e72002c26684830996182436a8a41144e2894944875d05f21f143d0526ba69a288e14c90b29207160c32d851f09524b74949405580aa4312309c7ff0eb90156873938d14463e4c036909d0e6608f4034903900d641e402a847b21ee0ed493587350e6e43ec87f83010c26240a935d38d14463e4c036909d00d641e41da90e70e6608f4034903900aa11ec00584cd21ee43d4268860f24d6435c859870f0eba1ffc87d83011205288e873800b09be43d24a5c2fb0e6608f423d9391144628fc4d5894b097206ac132526ba71a01b493553918ec21f343cf538da1ce11ec00584cd21ee431487a84df09a23e4c86b80470e1e4e3404a81312072018c9c8875d0e3e1cec39a8737213a43ec87f823d060218341db8903920609929c8c7ff0b014e3687b90c521664e3439d926aa71b42cc00590f509a2435c87b84cd09be3e4c8628eed0b0a49ae140909c907b147c335458589021c3c02384ab09521a0c120827304ea025c04a875d24d6161441e888b0c02201433285cf0ac6031c016483d910a20f437b87a70ef620722c2c3d303d116062c086610b094e1e38285e510714dbe00a81baa6c703cc9aeca4912414d0616387010a7e4dba967c0fd0135260e528898307fd27ae9b18f92801727ac0054cad829a071c5b7c5e1007a05ba59dc1d70bc6190a51ed37b26c927ae4f5806b00d24e224f5d0c51f2628f403b8073271112ce38584b18eca1fd43c843b98d964b7a0e2c915131e26c4087c47b0965026630983b92681002e87b810f1f2607142588503020a002c04c49e988f207644f4400ba18a002c87a87390906140c265862321fe182408281c3036e078c82b809526c2011c84e90d726b21cc4303c47913d1002e39c84830a06) (ReplayFast.packedGroup 6 0x2dc4725802d018a35d41a190b11493183485e4a479256120401680c70a4e12a4253857f0e32197c3004a438016290c2c087d3148a291c3598e49147e1cd452490952136117c3068e19271642a2524c281209e42c447d89ab135a271c93a85a30f8a1d7438790af0bc2191a522ca45148f427c14090b4948b135c85882812135290e4ff8a3f947e0a2414d909494834aac34e85f6947f42dc14090a0872701ac1c98a0114771604513c31313ef1d04139439380d6025409b809703c6002c4fb85810fa624ac1018a270c261c3c385870d0ace0eb43018a3514761acc82c9001221207e41c98cfc947734a471f8dd71c8a059c7f9853b20a528d651a90e9099e436251ac4e309ae4352513ca271467427c1449102944f1acc5028d29144a0a2482d81f92005289682681f91fed27de08284af0906132c02a89ff0e3e1bac36e873f13ee28cc5128289213d28960e1810500161acc2778a250f8a168c4e289c90512495c93a904d129e191c84c85d72705289600584ef0d66289c5124a33805a149c93b8099038128960d78a24944f002c14490a50fa24c2c7254a25801613bc14490a50fa2386c1f28e0693ef40f4850900313ee4444030809f06024cdc1324a15876606f2509d259001d2826652821518b9281e1098d28940b13bc26b90ea94031d1c2654129822a04a481849ff8e72132a4fbd0a121d60edc02a911493eb30c43e9d2ab0d3a1f4a0aad23302a9252e030894a93e713ac51a40ab890202aa13bc04104ed269e03489a68c271cd430949f18f9a4d024f7d29f0a95093e11d824e892311e4248449388f2124a24cc479093126661ef922884cb08f413244b788f612da45ac893116922c644988b0897311ec25c48b3912622ca4a7c4e9129d25fe4cc897e928726644a14989940226224dfca0113fd263e50089be920b263c482491f931e247a48ac98f122924064fb8900935f27dc4d749bd946626f24aaca3312a91c26523870892e3291c4b84953948e254a4c3ca4d130d23f652688fc937329344dc476394a21d8a4d1ca51134525de528897693db289c52049c7947e271a4a2ca3f1289246652589188a3b292428e48f5949223d23b1ca150ec51c2650487088db7281c36d49db940a1b6a32ac9f10ca926d64f98654934727b432a498993ea19524c3c9ef0ca914764da851c87ff261c1ff498593120ffa47ec98507fd003e47e800e91eb23d400749019202003a482c905001d26760f89378924f018c9b243dd89060f721e8c4df07a1248611f931691f7019c9704899890223ea3e3c451247d1e8624092928c471cec948415783e6055a15ec243057909ce120827284e30904138420183e20802101c1f1040508260f8820884bf08fc12f425d847e097212cc23f04b1096e11f825a84df090413744a78902129a256c4810959132e24184ca870b09141c245d5890e175212bc23f04ad12a624084a8894b1204252462180ee3e4a30ec6a50c3901563a180548be701cc9b5455580f649821e9c48124f90b963449236815b018c033902e815715542544099881e102c1eb400b8016289405690e70132018c81c80ab026242cc14d90c4815702b451287c700d602ac005874925320b94049430f805a1ba413942e5808e143213ad36f012502ae05690e70132019c84e824100c640e451287c700d63bb400581e321ea415c862829b1f2642cc87f82f702620c44306874104de06dc05593070cae1a747ff820303f235041108bd6815b09d487a80ad038612ec9c28a250f8e0b66035930e84ef04dc0494275a18a02b40e18a250f8e01ac9c08096815b289400582750e8e431451d87c7015a2894035848304ea1d1c26590f50c4243141208eed00160a6c13b92552166160c1e581b7079e196c28f82e5012e0b6486b80431ffe080c274905703f2315a172c0ad0f8e1d1c02a8a2500d6120c265862100161d2477685f3111902b651287c700d602b40f184bb261d09de1208a250f8e01ac005829b269502b651290f5015a42743a382411486002c27e90d70dfa13343e3806b1dda415c2f0894f134626744d089f71496289c50989e3124e190c3048623207209dc3a782e5001249541398b6f079643141c9829b21fa42cc189830f21f61f3c44c910084ef43d486b90570bc21f1c00587230e4243fc87d827707a61f043d0882910f90b96005894f1336292449089a313ee284c3a382410dfa28943e3806b1dda1d3c92a827307960be4862829b21660c4c18790fb05ca041409b89da8c471d1c512800b0af60bdc87d90b30e42188a521c0ad271a42723e3d0c5144a09d483c800b0f8e019402f90e720721d1c51dca3b05ef01b4120831104e50bc6178840505ed17de32d85828be7011c24187190c5a12a42fb85f31079288e9a392450c8d269e0988092924704c408146cf8caa0ffc36789f4918313a446047c78016431449190f685cb002c3e287c70f9e43e488082e508d60dc2491cc87048202643a38a2500de248c139498b85d610524a7c03d118124ae32b87d38cb615fa368c455245d1b3e500898a813302649bf90c48c471f4c3a74579931e253a04cc00b218a43dc8628a45144a01b412080990af2078c83c86230e8a288a311ca2500da090487a800b21ce137404c857903c641e4307872508f612dc4d38a4913c2190c2eb8645135e27dc50990c50086))) (q (q (ReplayFast.packedGroup 6 0x78c98a905b022a1acc01e85e10c8e278c4f29257138e4d1c24b84930b46444c380853b0f8a443c80182e706d60dc444b889f2683114423853158512414435992dda6e2253a949c99b092523d647a814b037549be51a8ff291f31acc2d141a5834a23e283cc2e701c93ffe96088fa9c9314a429c80e305ce4412617d34914690f761ee905903be41421eec1d303aa431a1c9c39300da0f7404d8097008228049494a3580723ffa1c9c393185e392491b8a3507ba40dc83c902c985f0e4c61792dca4531c1424b4c2f872643dc1c983dd146a392491b907700c6002c04d8137020a23ec4d489ab24ae4cd41058ff5013e03cc18090810c261be43879075007230ba724ce4921fb40bc87cd0f9207941e683c81c9207541e6657860f207539261c992989c07011c38784a8946b002c83c83dd00160e4c51a820b245128d651a804700de025a2c2c42924310f7670183dd206e0e4c816903b0c1e161498a43dda4de380c2c283dd072643f409b90770416392299fc88322153926839907108be002c83d86b30fa6392470c938b25914b76105907320de0a04838526f9c0616140e18393001649bc816903d25ba40ea964d07b0c1a421283bc20b20ed49be93783930b0a380c03690fd07ba04dc00585810fa61d0413987b3041641ec83e90710d661f9c725526f9c0616140e18393001649bc816903d205e40ec81b872700ce183c9645337935a49d4322526f9c0616141ee839321fa04dc00587d324de4b8610592e0a62f4cfc88152e1a62e41f287ec00b0fa6045487e4e0387261614701806f140227fc1ee92e1026e082c99b533f850a42d299bd07d20de4c5e1429070a5c301bc915c0410129380e701903a8b0b002c51a800b0b0a41e683c903709ae40ea83cc06f13fe41e287cc2892065291603680948b0b43e42c24a05848200b22c2c3dd0082002c502870f095248ac2c0931d0e6a184c3318585148943e61c9800b00de27fc87c4a3f947e432484b828521594a6685990fb051243da4fad0db051243021eec9f50726002c51a83dd1fe240d4816903b1c0640dc032860f253240f40058a35262d4a6601c87251ffe4d2425b526b8bc238f21eec00b07ba48dc4fa8a35072624ac64387d325321c342fe927d041641d484186b30bbe3912930c06d144d0f760058a4307ba27d451a83930b021f4c87e9261010a0514513926b24dd43fe29d909d80723ffc2cf9039938e267a1eec00b13ea28d41c9806f07ba2804852800b14820f6c81c820b20f6421483786b3076e381251aca3500de27fc84e90d909ca440a4fac39313ea43fc005903b25c240f498bd03b072640b491b90370c1e4c5600586b30fa63922970d02d0386380c96ed03700ca183c39292c9896e26b493a929f8d661912701d02d00de0f745009043205e0efc30883db1c051616036858493eb27d438790ff2533002c5219237072616043e98613028a43f2948cffd03f2415293ec20b20f543f69488c3093eb002c52190fd21fe49f403689f5252728ec0a249f5872627d4005929184161acc83d527da1fa1f4c87e90ff0726002c937926b24c341cc8619261218d49be837909b24c2427a935ca33051241f487592618d66183c72452558e2a0b8a927c6b321d1280e2fd8a02a1fb0e4c03783dd09961b7402390fd270548fe4238600a46f01bc4ff50ffa47e01b4037800b21fe291491550ffa47e01bc91b90fea47f48fc0238145012948fe87f89ff246f1c3c917c6130b0148ae86184d7218d48a683d84d720ed43fe00590ff20f144462919276a2033bac335400fa662003a87fc393001643e610590f8a1fb07a42fd888ca1f7082c83e50f9a0f613bc83e50f7841641ba859c20b20e530be29d8494985b0ee424a4393a16643dc0358c2f13fe0e4c0218041008e30b400550f780d630bc4ff8393008e28d400550f5a136430c14090b0985f30bc859c06b26de0e4a5b7cb6f21853e4e875909b050a42c2617d0b300160e4c02380411f26010c616c08b148630bc4958c870fa6080c2ff8c3117a630b4318900103f24162859c393002a01ac0dd806b214a28040058393008e01047c9808b1466290452190b29f2701ac84e8f93140228ce51990c6a1cf3fdc29d9098a1af430429d8ff89f273e4c87584e521a9427627784e321b50e4e1c9806b001642744ff80970386078c3e990c72186414435984d71c9218348688621212e23ec4d692751102191c2f190cea18b42f447d50a58e7e132a84ec39300d6002c84e8a05214a02540829033218e432486190ad00c61acc39287e725be42f696985a2a1671acc61850a5a13a1f4c0058a0512560e4c0358095012e04dc0f18ff9218e414410181f90d6634a284ec39300d6002c2658a010e7e290481c5079a07613bc81e50578fce1f648885039a19a40cc86390c9212e1f4418081150d6613bc6188daf1c960a141ae90ac9fff14ec9584f9389b2133c86d4eed8e2a12a2643c65f0cca15fa524ca4921692dbe858829b21d5294614d90b4949b0d743ae4a4b818600b2523c8f308e9236646c86c6948704540908ff0940b281487484d922050e4e035800b012a025c08281c303c60e4c0a28a430482188450085810fa61d041398a3905f21ecc0d78a47146a292c81d90e9216a442c031872f25be26ac99a80f3013a00b4370875d0536440a525c6b31c92) (ReplayFast.packedGroup 6 0x1ccc0318ff520720bec1328a14a07302b485b828921593e4e380809f00720b1c060925d09291b2e7fa80ad0726133400581150d96425484d909f0d66140c03784fd214242643f385a3138a495c4a7904d261e43da4a4d30f21aa43a4005924f20aa1f4c81c92ae8d970e4c4a4850320ee0e4c0568ff51292140c85882fb0016493c03585030a12435487484cd0d9607547c946cb8d963e4e98790548d9701843654949815a4c5c0568f9312924b8283fc20b20e1285614290fa9293002c0568393099a3fd403584fd261e1acc030907d05f60a1486d905b03aa1b2e2f0803d0c8e278c4f092571292125c3658265942a099283ed0af216e27d48274ff5801602b41c9907d20fe28fc284909f21321acc7fa507f815a41fc85a909d8502431a83fc00b07261334056907d20fe142484e8063022a070c851828121661acc0f183b920a1428e25783930122070c266800b0d6628941dc860f209e078c838509da15e0a04860507f815a28fa83ec393015a28fc28190f4a07324ac64385fe944b1f4c620489fa5620b6681c85a0837f43a427e90d8815b0e4c16c8503037e40bc81b80ad0e660e4c2819037207613340058a25205a183c7f9889f096d2896005839320761acc28490350a0640dc266806b144a09dc7f880390a7641f40ea9078a0fb01ac83a85e120f34c3c81550758c8e4914249506191f64b4c2cf4a258386078c1dc902a837f0e4c16c8503037e426c031800b213e1334512906f0c1e043c7fdc89f1fe528961c981bf05b2140c84d909f0a12426400581150d663fd4266806b04ee3fdc873809f00724c3c512891e9feb018c26681c321f20ee601e85e10c8e278c4f0925725820ee424b41bf85b206fc85142758bc2124a0dfc393099a002c47d89ad24ea26ac4e389a9123226c4030823d1ff641840df811504ea04dc800809f007214ec05f82170b3d09d613a806b24f909d613b80932002010c2559058837f002c1c9823d00c2133447d89b11356271c4d692751ff6418408a81bf010e04dc13a8ff50c1e3fce35981c90c8909d647d89ad24ea26ac4e386b30b3e14ec13a81d5261e3fca13ad30f20e906fe0058393047a018426688fb136226ac4e389ad24ea3fec830907d0b3e14a429c8275072614242819079037e0b9c878907ea0f313340058ff503924272830c4cd11f626ac4e38945266a26a448c925700c20244047906124fa04540e181e3218e416401e84ab2002438488686b708c6167c11c85290a7207dc83c9104a1c3204c84185391c92441404e82e701e60be41b55083892a1c144429108895700f408a809f0a7612aa830c8fb135a49d40e1906103c6420c307929ea1071acc32386450bbe4b244409082a13b13340058ff50c1e1914495875b255a42727facff50d6614ec2cf50618d66191c32285df0bc21834830888120c541d6359859f0c8e14ec2f08ff29ff711ec28484cd21b2045435990e121fa021c09b8ffb013e082c83a930f0376414c0a59278a1fb09d483a90f18392183c5e0427580d609d2870c1c30c8e1914307860d20ea438c0f190530bc6220487050a387260b642848503099a002c87490d5214604140488087026e3ff404f853b25224c3c83b50a387260b64281850921aa133400590fd21d2493c851929304ed428e0e190a320aa00f42f0864713c6495c9a38497092643c4380852921da2024173837101ca10a444e9218a1fb0e4c16c85030a124354266800b1ffa14ec04f810d21d2493c94890fd0086024c949c06b20ed43f67fe853b007243f2948cffd0072415494885e1017e497424950fd9ffa027c086891f2522428e0f1907694671bf43a742d994660b6487e489fa4ea26b237dd34f0c1a4cda16cc393113e1434266800b05b2428484d80630e4a4b7c4d589ad2582271c93a8a0b0df6428c38a8047022a1acc2cf8529095a175c32381df212d49e601b8904a22719fc451507d8d66002a3eec5d709590b6644f83930a1a133400582d9219243ac47d89ab135a271c93a87dd008e045435981df0b3e191432385290c1e175c83e84ad00d61c5413b910f0a7a400a3eec8fb135a49d44d589c70386011c08a86b30b3e191432385290c1e175c83e84ad03c61c6482d85e322250b661c9889f0a1a49e416c46fb8df61f743a7509d9886164461c42d980160e4c26686b3022a011c84e8289218623ec4d589ad138e49d42d1859f0fba14a48658715095a175c32381c905b241ca84ec00b0726133408a83dd213949e644f83930386133400581150d66427414481e3218641cc47d860f266d427600586b300160a24861905111f626ac4d689c724ea168c32386450fca178c30690d3219e21fc868489f87261334005806f09fa227c81790a1213e49e413b8ff7021a1acc84e5279872613f484c909f001640bc26689f521f341340f190f6a13b42647fb90e72139227e44f90f8a4df267c4e386b30b3d435e4a7926e93eb1acc0ea92dc923f167c05f891f1399245e93c864691eb082c83a489f80c208f41c984fd00de13340058a3313ea227c86b827720064a6429d8039013e043423c929311ea175c2f0891720b602fc02181f701d14a4e23c809f0a7623d494950d78512435c04980432629435e08281370d66435a98ac3dd2629227e0058393099a13f451989f50122227c94c50d79ff2435c84e489f8386)) (q (ReplayFast.packedGroup 6 0x5ac88686c708ea1fa43d98e3682d71cec13983171472115477780631106442c39792df1356271c10585a320f61f8c1e585d92209028e25783b8814302b403682770e7628e41d9827308aa0be40df83930a1243648638ef11dde0004031800b095e133435486b70d5a443415190b508be0f740488581062e0f344d489ab135a249499a8981041603cc83d821d041a085c001800d014602841e5930f07de105482c841702d60e2c2ed86ce879b1adc1e6910c87bb1adc886806d0e7628e413982f900c609041e689ab266a082c079907b013a027c8008041012606bc01688e515050f3603192df0e5e4cfa151c06d0e7609cc17c806306520a8c49389a91356495c99a80f3013a000c04f9001008204dc724908284ef09dc0df910284ef06fc000827701590ee60368a3a854742d4513910684ef12bc03690c7147629420fbc5fb095906fe0df8115001506fe056806d07260004257800b037e1224286873b04e628e412084cd0d66082c0fb862120e6077c15180910b021f4c3dc8ac704ed0a8e2c087d30f722a5c13bc759273907de0fb908500c61bec10581df20e507de03181f721a2077c1dc906303c64c3a0fbc0630df6070c0ef81d5079906fe1c980ad0002002c0df8063099a1acc0fb85092182077c37d90e30c4223d20fbc00b0d66018c86481df0df6445431090fa837f000400584af015a0e4c26687490a1a011c240811500c61c9496f89ab138e06fc3f388f8837f1c9403192df1356271c0df87d111f106fe03192df135a49d44d5933500da09040df827305f203cc04e809f005a07dc8408a2720fd07de03681bf147218840d7930f07ba07dc524929e83ef01b45138277200d06fe3a08745219a44740ef86b30c1a19120a5c60d0d66289208bc721054500061c98117037e052c0004169814e0af20a5c29b218d045e0b4800100161acc0a59077000205a400583930d66052c08b80ad21d601b42848948822f02b40b4800100160e4c359814b21d61cec0368a3904e6115428490d5022e07dc22f90c283ef0244266800b20ee070c77581e3079641542f0803d0c8e41d44f285290a7614e44a28ffd21da08e40fb860b01c9052e0058117015a01b41c9850309fa1d1c86d936104e611542ee853700824324266800b03be43ec77983cb261e06ec82d80230296178401e891720ea07dc294853901ce443c305c2db13151776056806d0e8e09cc9b083930a0613f486d8483011e002c08b84cd21f6070c22a806d0482078c0d7905b005a178401e82b90c8e41d44f28539138e443c2d185dd0fd2445a2eecef30796176644d841482d300043a4816906522dba0b4c00b00021f9c08b80ad00da0e4c26684fd02d21acc2d189c524ae0a6c860894f079b4144105930f20e505a6056806d0e8e0e4c27e8483001600043f3811704820244047936104e605a435983cd0f261f043d985771886311c62586c725564c6c34b8893089a230c336867d187e22cc61e85d914a614ac4c343cd88aa0ca419182b9053600b40d790b282d30a6c86040018726002c00081bf022a05a20dfd0e90a06440a0b4c393000206fc056800b079a01b426690b5144e09dc883816920010f361c98001037e02b403683cd147642c21e6c393012202b403684cd00161d1c85a8273144e290488383cd221a498c35b8c49115e082c885879b20f50f360368a27220e0be43e887210dfa1d3c5068a0b24ae288451a879f20021d8488282e7101a23941b8400180160454000426583fa0f32000c00b072602b403684cd000242c428184fd20fa0994987907e84cb41f40f1907e8003002c1c980ad00da000413b82650d6614dc8758509129241da29bc06d099a140c27e900321b6027c01c853b123e07e482d930f21f50996056806d04ee289c2c0800b072602b40368a270d66133427e874704e60be413282d98e421f442d182a39386271c5108a0f0f3e1b343a74265a1be43fc80341698fa2002651a853b05b10006056806d0016289c00086b30b020e4c04881c3015a01b45138261099a01fc005850309fa3bd486d8a41188243ec34b82a303c618844a8905b222a178401e860b20ea14dc29589a2800302b40368a270b02002c1c980ad00da289c13287dd0d66024426684fd0e8e09cc52085a31882311c4e289c9138e0d6c1ab9257124a49d45078c2717d6106c34b80010386191c2e480090dfa28d495885dd0e9e14e4295872105aa3bec4d189568013002400081c311ea430410a81e307d205a482949f5929e490c3a747dd801602b40368a2704ca1acc2c08393011e02b40368a2704821334005848309fa1d1c9b0827305f2168c4e189c726ba283c079809d005a06bc84088f50e4228ca132c393099a002c3e890ef09fa437c84081e313ea417a056c265205e02b4818828120651b2e42785fc8af3418432085290fb90996365806300163fd40568393099a045413290950af24284284909f21321acc50a85a313864b04087860f20de01ac031909f261e41341ee83b8942b002c84f86b3095e1fa48558883212e42a40ef860d0fa633122bcc063099a1c943f392df1356271c2d186b3213d099600580ad0d963fd41c984cd142a142481c80630e6623ec4d8857905f6099414090b2a103082c8405039a16a42bc359907f00c601ac987904f03aa0ee250ac393099a1b2c47d89b10af2) (q (ReplayFast.packedGroup 6 0x481c26891e326c228040db90932362017c1c784b8806f47f4903800f099a01848a8806d09de138c90691d525121cec3878a4d0795003e030915124c2483c03680a52096003c8f18063124e26ac99a89c7017e409c04f803723fa043407982f9251248343e88239240d00de903806122a201b409e831923aa105c83680bf204e00dc052904b24c2483c00791e3124e26a492b85e11182125c90686f90e760f3e28583b9902a1d7218cc0470a0e025205fc0a5209601848a89261241e003c8f189271352495c036841720da010409b8095017e142c283920d240e253c8ea423d8e3a096a11cc11511f102fe00780a500c20ee48a8400f80c24544930920f00da105c836800f204e010409b809509fa140c28091d5240e48348fe87210fa21bf44fa400f80c245449b083b300da105c83680a52096027c01b80bf027a14045008095013618240238045038606dc8ea9119212611e411d805f029a003c0d640bfa3fa02fc3599206817f105c83681f9014a412c8fe810d00c2454401b809f015e01b448f85290a76475402384fd094e28044ce932d1a510186052904b00c2082c8494061814a412c11e8319020a04f48fe8137204e481c20b906d03aa07e4359803700c2478c03583cf017e247493a91b105121914906860913fd02fe20b906d063204dc8138037014a412c04f81f9027a47f408284ab017e475429483d31c06446413f920c80c3027c03088fb135226ac8628919266a25143e280bd01e608e415f82f908ba0da218cd207047a105c83685d9241a0c6403583cb23aa00f42f085610a16140c8fe91e311f626a492b849709261be4383853b2232409c02282df04b5158618c806b012a01142b091b086330c6484945d9851246c22cec2d90c1e15e647f89ac8acf011412b456184f6446211ec56123fa04f42669207047a483426e84e923c647540378047012908f6903856123fa04f426680a52096105c8368815047a475426885e123c601bc39c80950eba0114020870d2232409c9088603072a0eb40848c06897300f423c814d142632b211ec56123fa205409e84cd014a412c030823d082e41b4023870f079602ac3ae806f00d6409c38f91e32126027c01b847b029a183c48289b10971158626680a50b12481c27784d709c648348f191d500de27fc3878e030c261a849ba4417a40e010c18c909300d6078c04980a52096010c18c909303c6105c8f1806300d6041409e813723fa409c35984d7013e4cec2b0915124c2483c49389ab266a271c07985a305f21f44944920c8ac3135c0f1806b008623ec83089ad0a7649d48ea8509241a4c3c304827f22321c742bc45378d42189220bc06b0126041409e813723fa409c3598097079f47f426684fd0a06475487f920c86330294105904a85ef01bc16ec50301290296034813105ee475402383cb012a024c90684cd0a0e13f418c920723fa478c052906d03c6424c3078ffb05b102960ac806902620bdc8ea83cb241a02948138047012a141c8fe92072362105c09086b303f2446438e825b05ba080497a8bd885ef46c429b84cd026201a47bb8417223201142b0920d014a0c64144902722a20bdc18886dd0e8e09bc12d825d23c60dec16e82d7082a0f3c227909306de01942d892df185e47f22b0c069026201140498537099a1224281850b0e22481c8f191fd04b6097416f8387204e099429d856120da078c849862b0242183c61c45618072070c2f0814b079b0f344d04537826201a404a8045223246c420bc29504f648342f99150879b49640fc81708797011c284809486331c7c39382f722a102960528041026201a418c809322320b7c98f80e301be0e4e0bf842f06371a2c90c431980d204c413f915106224c1a13ac979078909962b0865b0acd052e01e8274822f1d1c07e8272815b0c6c4fb400180160e4c26680ad00da0004752814b020a0c6481b850309fa1d1c81d903d206a1bf41e5902d079a4d8413982f9148604a43598a27061a410439087d103d21d3c08b859d142214a429c9275207e3fcc173861101ca099482143cd80da0414049804114850f2e27e90350a0640f481d84cd079a1acc1e543cd8a0640f481984fd206a1bf4036903b020a1334049879b005e010402190431fe2435c81587230a76495c2f081d9141a41d42cd874e8633052c056800b095e1604930812885b3019441541cf90761bda0a5c00105b240dc1e6902d2076183c1c980ad029640cc0e78581206601b43a0926104e640c418c829b207a1d6c9c98cc687bb20949a3886313da26821e6c14b00020b6481b80ad0726002c81d862120861cbc03684cd0c1a0f3481e873b0a1228e481a90330766077c3039078879b1884821860d0d661cbc1e690410fa242f4961414b800240ec000814b205a0e4c04882d9206e002c359860f1449052e000839301220b6481b80ad0016188481d814b20850b66056806d0e8e0e4c13982f90002140c81e84cd05b20f369309031053640ca16cc00b20761acc16c90408797070c81d81e325ba40aa18bc41502d30b6c3b4816884ef00e429d8276854725744c242778b4227144e19257258230b2106c063124e0bfc9bd41bf8e8a09ca0b5c2bb0ded028e32f86650b05028633186690afd00060058115037e000400584af015a01b41c984cd04ee1cec86382730142028c85a845f0b02) (ReplayFast.packedGroup 6 0x1e40f65089819e422284cc3e9069a119a849c79511654226062802ca10b03dc93b507d82b20e72821c715270540be821907d042a088c10f900314a240bc920507da08641f2841d2f9116141f683e900391c6400a840c1870c0141fe34f88d30d8541f621a8a511c321a344e48221183d24f64bd893ca0e719fc83950798e8209c283bc69d0b6a1b022e7c73d0331055e2e78156a0eb09f4894507391ce3bc2837c8e70b861b1a528ca511a32088c6944b4b9696088c5b8506381a6418a836c3c104160c0a831c20105e60bb40be905f8e2e097282cc8eb08e941562298470a0a71a047f4504b88a6109c46a904108e5410e2139007207e0d7c4729041140f281c110821717a5281e5038c30a083490434682e7115140fe4728474941f109c1a98a0ea07b172c313503981a6490281bce05042e342a81ac4c30ded0f0e13183c2a05f34a40698c30a05b0d84815c8ef08e9409e2db9324a00f23c4801c67f1fd1349e69390018cfe28527fdc3751ff53ff60c383aa9ff71a642268795066e098c4598a5514ae25ec4b48ff58782082c1854ff38f2a293a7f8c8f11fd31a743614efb91e23bd634e85b70cfe1b12617c681185d3bc63c388a89c930cdc8444cad88a6236c2394c4391e222a2527ca4f116530e634e868111e21b0a617c8f3264d30b610f821b17792dbe95d821504223272528c217042a3862526c37504c62614524c9690609284e449885d06ea284a521c44f148310ac2384a3b88562842519c0af048e0bb20c6c18d243128964c48a58942b1a6c3614a13931a22d2508c359141f11442394a0d8d021612505c85d1161280e20f8675017627de0b381fa93eb277452c49ed8e3609624e4c0d30459270e300898b8bfa01447764951889e486a4a4c04f04ad25163888258923f1a04926491d84b2095c36e801104e5245e340822c91ff113c23848f983b2178401e9247092d23d6388804504b5230644d8503036e025a44dc503246d1e8e38787a290c701240cb81f103fe19aa430c9a3139e17ba416c30912d2261225ac5950969052e3fe875c80bf1794914400f8296017c00780ad80e602b2367c98312ae0b420a5c14b001f454400786cf1fd120ae01984eb06311f76025825a896b12d424a47d3882a1c9e41683848e3b012443046d78e3a014c01b4607809e1c6c1d2825c857b013425341cb8e3a014c256414b829646348d8800f05323fa20d2c2bd0829052e02f904b001e3fa40a587ff0e4d052e02f83130e8209cc03b807b0022003c7f4872723c611ec849800f1fd2015c0a591b10526072c88c8607204e00c404f81070106244c48892c125be043c36b81a48297003c7f484cd09aa052c3ae465586221952055c4f901551f46387850501551e6e0288a0281570134055474f8a8e26f44da45758e1e1cba103c575040d1c8e40a86d18a0a1d72290c5210ed91b3639c875c8d5b0dec1ec4655826a0daa2eecfff1221052e38791d480bf483c0078fe900be1b3490685dd0296409c02586548c1704ec40a83708bbb182c8c686ad0bba4752356c70f0da1177600785dd1fd1182e0078fe9051e446402991d50bbb13ac903414b801e3fa40a5918d053246c20a5c6cd241a00bc008800f1fd2182c8a8827d2232014c02791d520da1ab430591510296478c396800f1fd2016c90381d70bb91ab600781191fd1052e0078fe90296047408391fd0ade412a0a5c6ad001e3fa402d814b01051ab6007874f1fd1052e489891124ae4d74356904b0ade47f429d814b240d1ab60078fe900b6191604f830101e5182e0078fe90be64a2482582f900ae027c083860b01064d8c488460b801e3fa48d881e1240d017e907800f1fd2182c81386ad0e4e191488c84cd001e3fa47bb91b105320a1c8c6915100be188c03d87228da31b449034723902a478c26d91fc8da313340078fe909be13c48f191fd0e720ee2322c00f0c8a3fa2356c00f1fd21ab4366920d0caa003c7f48f770e46424c368807700bd1d3e0eb92068e47003c7f481cb23611b3600787231fd11ab60078fe900621ab48f186cd2096015c08380831226244448c935d0e4e003c7f48107013e015c3a7911904fa454403d89d125111d3e39c800f1fd200c47bb871104b60afc06085290e5e475429d91fd09fe1d7440a918d0506454403d805e8e5f13ec25446cd801e3fa439786cd24191cbe03a800f1fd20a2c14e9151231a0c4437dc74704e51ab60078fe90d5a412c37d8727a41a1c8e14f91b08df7003c7f486cd8d9a46342f986d1a2a21b3e14391b08d9b003c7f48f7705060a3c8a8911900e6017a356c031020e17ea354c72b00ba00c408e85dd8bba4b7a2fdc0570bf5182e0078fe90c16195688c8645852646c2305d1b10c0f003c7f48299053e463490682df096d17ee49385dda5a2020a2edc9d30ca9176638d825c84730dec22a83d880c3195c314400f801e463411c80608ac3061c910423b8362055a11ccf770476446425c9151001e08e48c644b9808a01b402f44b78e22096a030c0612419124e2e593048477003c11d918c882f07e45e443198bc2125a11dc28d236108e614091b0817f0e041ec40a58c1e135c25b4061853646c202fc73b0e2200de51c827304ba1b4412d400f814a412c20b906d00c24544036800f099a00dc09e8319012a026c8ea804500824464813823b013e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a84262858692c3164433886930d7218c492743fd9c32386c2c880850ce21a4c2a389b71382258492e89a307fa0d0c168525d8b92493e5f18e16a48f1164192c86f0d4622f2190c32508160c82922c6a1036218a24cec181133932d62178cb4a48703f43d9835d064548de46b922590de4c8a703c86f0c3936c61958cab85560b42619c19b01d6083a609c1810bfd2fd6075814097c706d40f64bd381aa490250ac4372431281e05789ee8b7b10dc2de924091e70cfc4f745bd8aae4a6a2dac0d5040509d6817827517a6281c2de85b5085228522dec5bd205e09d45e988f3142b281c69588f104261b1c2db8c3291e740bc13a8bd3140e16d647985b48b7b40bc13a8bd3140e1a0490c817302fa247c82c88f11b3e285465586c711fe11441b585bd01c6006c04a81c103d9281e503842917c5281e503847511de48925f1d03f17ea35dc6ba836504422f8a5fad0ef17ea1a3490c4bf582b205f40bf8257246e08847038bf5083e0aac6094bf597ea30cc1ac8db097eb0d941ad8bf49c0f37641b28c0298270ca412482cb12b625c4609924306ea381a921c39707c2381e7048e0698270ca41b28c12a46f0ca47258dd706b623bc20f82491b5e23fc1558e0524530dd413183e11dcf3b9c4c24c1388521a3492088e9243202bc47f8ddb02b205fc609876f13de300a503ca0706ca489672582171a55487e3a28270a4230cac4f7520f8ede376a5e9d02f17a6401c50384290f8a23948fecffb21cf11d481bc45106d53fee47284709c13239447f4e01883e0d0c520c24905a9237e46f8a409bb710ac4544c438cfe10ac6214d9f91e211c26c7c249072d291e34c844d10ba291a6bcc42508e13586039826e9a9f0aac13183049a5b4d842c04d2780aa28041eb4d0b8f2a33ae22686991165336622988d508e12f4e13a902f1df623945e94caf8a4e49da5e9cbd31483114c5204bd388ea0d645e98caf1b5e085c3468cea996b05fc1004caf97a61a346574cb38b22293a657c44908ea0ca46598cb511261a643ca82ab085623fc2389037081232bc10b842319b2212445283ab0752060c67ec71704b532be3ca8d2904c62314912830497a711d41ac8329195e2f4c6598cb5085623fc81b8d0b083e108c8708cfc9a170aac44987950892229c4248cd9042e293467e4cd9949a375a65acd75042e3362659cd2d042e39325e9c4490852446490c88ff02fe32d47028e091ac2380434988c517a632ca65ad21902b208b465a8d751af235641f088c51ff532d60578bd313de11246eb8ddb1ba21a4c4628cb38b223192657cd4f1b5e085c6758429045a486447f80af17a605640bf8d9f13de363a655d05911e204ec36346ed8dce1bb2648c681076131de15586ce98cb0cc47f94c35a5f222d2523c1ab116a487c107427591ca09d22a5c98312ae0b321e3c849075109d68178a47078e09d410c821d186a10a42a5832906560d0c23984511b6130d66ba8abb17c5152e13a821d04320f1c523854b1866392c55dc681204d152e13a821d04320f1c21488ff0d1a152c60990271c09152e214822d17a602bc1f3819d0a962aec50890271b5d2aee9a08bf48a971114155826315760c143c9879518ca152c8138c3498cb3934352929c957725944b3925312f643fc1f883c084eb0f1c21488ff148e40bc6328cb31922111413a8cb104421a4c5de868d0852284463b8331045a2f4c06a8cab0b2211c42298cb5118a3fca4f7c41f13dd09d621488ff19221114340891f142a48640578caf02b206ac6328cb317a6285465788ff19220d0c13a49ef86ea0f84124839721ea0b5213acabb157227bc4538cb5106a212442e8c8506ea0f8420f90e704e92f4e3b788a8878f291c8178bd311e20f1c23a4c578e2e09621e3cbd311e20f1a5e9cbd318ae085c6584bd38422087469443c788562f4c1ac832911fe11c4685843908a647f4108821d033a0f9c6948cd919d634ac69682ab04c61e54182896712f60f1c42e8d26a3fb319463b8c57196632d41558263042e1a643ca8cb1060a25a452b88b510ba40046574bd3a3fa08641088bd2a3fb315c1098bbc9a1732441088d0aa0db098c4c2c4451309291e4778a47044208749068bbc930b0ffc4c2897b12d241b2523c8ef23fa291c618920d86ca11d2523c8ef148e0d945de821123aa2f4a903c94112d547f64778219042632c48ea8c568607098c18151e3885223fa8eac681264d46c62a3864f0d710e661a18249059a0fe41cc518d885211c28a8c95f121a07ea88ec95d21fd446606a9264a22b11441ad8472a21f43d41ce510b908e229a884c42b220f239450850ff85560cc416850fd84920e6287dc437115143e647186c2a0ef1a0483b50f78a3e15721fac41b21ce264c23383f707ea0b441cd90f592e2256a873d25312de439a878c437040943be0579240a1db16e43d980fd0b0543ae0ac85e8898f03ec3d584c70b01439e16883f90735438e47190e19092229a86fc71326b542162939084a1b7099c98850d7888222c286ac3e9258923b647685b58b6a1b1a7f4c68111c63fa2862c35f207d430e227846ca17b14cc2f750b393ea185a854c8e52147109c8208474a0c7109c47290408d3f10cc069820102e605f44e4865b010a00b49749063026249da2e7c67f086a1a7c4698457115222f445f877f0b9d41ce21a9072a137) (ReplayFast.packedGroup 6 0x27c46a88d7f143a0bf419a927b17ca12543688e6b09ce16e478346d184e61cec2dc881a8b8739c41418f0304e61cec14e8f4685f7101c20982f325a61b44203841305e607cc206865d03ea4ac496f9299160e0bec191831f048200b42408aff25a2170c74f87cd16322c0474d88111151170e0f88ad1016a14fc53793050b86085c58a4affa53207c456884811d3a3bdc7a480b50a7629bc7b08133140b0a3c73d42fba5322c1c0f981f515fe4b8417d8f7305fa3c34187c241061d0bee57f8b070cd207cc33181f50a7a14fc17d92f51ec615f417e8483140a3c1a17dc66903e6198c0fa82fb048200b42418586a5eb07cc0fa81030b7216cc982802d0dc62c5c25492f4a60b120458c92f58f9a3d2a970caff03e607d474e8e9f0f9a0bf417f8e8d1d0a0904081802d09022c642dc92d0a5334b8494c8e9ca5bf4ac4368840708260bcc33481f3081a19740fa85630aca12040168241063e4a7c17d8aff25c24b7c74e52e185860b1c77b42fba5c20bfc17d8f0ea5c319a4331865d0cce3aa417e8eb6a53f07d494f52b18da2101c20982f30cd207cc206865d03ea3c747478f1f1dc24b8416485630aca12040168241063e3bfc57f83011d564a7e2d681028da3101c20982f30cd207cc32e81f5253e3c7474792b11dc24b842b18565090200b41208eff0dd61b8c13f8f1b0ffa1b42970cee1059207cc0fa8b070a7a14fc78b8f13090200b412086e31dfe12a428392dd84fa39b2958c40708260bcc969529f880e104c179840d253e4ac4970831d25b94b7e7468e851d120bec1628afea5bb4a7c33481f30cba07d496f82c715fe0cdc96992c325ea00b458b87fd0ac64b7297ac6690cc6120c58c87fd0afd4b4e0f981f525a54b86958840708260bcc94f86690cba15cc2b192dd25bf3a3413c82851d1212dc74d52dd83e607d41638b0725a214f49408f0704f2002a969c25b047e1b840164b0783e607d45838b0900594b46968853d0a723a4a968ce970a7e3d02964d2c904f20a3c73552c99dba0a0c73452c3a5860a441428edca5873bcc13c8f0aa563101c20982f3253e07cc0fa8f0d256200b411f92c2a563101c20982f3253e3c3495892c384f23bda958c6e104b54aa60998102a53f19a40f9865d03ea090401684810dc2159494f8e9d2552096c77b52a989023d24370874105862c2429d8f6105223dbc3fe828f0eba142c73d529f8cba19a42408565253e0b1458492b125524aee1488e9aa553197433484810aca0b1458492b11d2614e474b84070ffa2c643f092a91d454ac61628481080e197429f853d1e820a447a387fd16321f847a792a9910a22aa94fc6e109024a7c1638b090a7e096c7744b01880e104c1798e8f03e607d45808241005a0a44370929f84b63a22580ce8f050a3a3257fc1f303ea2c0457f802ca5330b1474447838d0a10c495445798c1a15e49a7477b8ef61e0c37b5293890e120c31352918e2a1c4c2fe527991c210dc34689cd115220ec817476b8ed619aa92ec24304820c728e9d2410092285288ec22f046a2ec287dc5cb0bfd0e961d28b4aa0670ae4191502f8f021de437b48439086214c37b44c18ea613042864fdf8e321e6c9c180db04110b5633286610c510b3e16a83f3059d3b3e2d593749b5f0884658c21717a130c68e18fdf09aa476a616c7f726b529461118ac29483139c2728fe689e7471c7e984f323a50ff607d865f0cca160c2c3813b00f60c8213ac3fd14a209d45204b6f81f613142c04abb815e03ac0a24a5194a20ff4616827516de1da455d85a294a309d41fe87690b462dbc3408c9d0432307c813827507fa29063b488e30b45273621b88a690bf172431a85ea8ed308741118c9c8b47386410d8cb087fb09d481781c3200629441fe8223043e35d4618841b148220d43b487c50b8e375c92080af019a2d2c19f83e9049242b41ae813b026e04b46d7800b1f1a40cc15580f10596168c4ad89cd12e2245442f839c9c971dbc702c68d21f528563468a148ed3490405780d50ed2171c6eb47699aea392c71f8773068e20d420d81f1070e1a3421b8a1502b205cc1f483f51186231c4548e4d0e2620ec3c887650ed24a3c702838506ea10541cd845912e644746d74a4187fa088c10f8c31087e29444b08a412481385e43884570d4a22f2520cd751c960d1c20d80af01aa38fc3b9868d086e48b44538dd711860fa4233899324a629026fac6570cb643b2655c41b065a32aa4b0c68d086e238445343fd94a238641108c1f07fa2f4c70943fd94a235a44b083fd0ede1dcc70d8db18d1a10dc47088a896971c6c12f4961883e371c2e3c68d24590ff670c8221183e2d246b48a5116961a3421b9241142a48b410280c3019a05640b98e15005a0ff41108c1f010a371c05786710d2635a42dc80fb028e0ca41ae8da3263e36c412489ef12b625740058df513a61acc0d9861d12c226d42e385c91c2e3a9e35084c50c4d2586767820b1d4d1876328852b0bd10ff670c8221183e2d245a58a512482030c066868d142a05cc0168085086e081470a8159015e19c40f88e1b07fa146432880fb0c3a368c87f895b12be274c4df896111861ad4453882f906a17aa30ece1524ba3874352861d0f8219ac41789c10ba94976349844d118a25844fc921d19d622c43c988571382385c42e8df5249f06cc13383da9383)) (q (ReplayFast.packedGroup 6 0x39b478c84eb0e02201c39488f70dca1cd439d87390e6e1e4477f831f1e2a3c8c176805b093a0f4402789b11d7a24540eb808291ef39b47898f1909d6201c385875d09fe3c5402e8825904a0774415c1190105209627589131222495c960935307a23c844408f228e53201c38587290ebf169c3ae47298826103439a873b0e723c7c77f831f1e2a016c24e929f1d56027c1808a3c8e030bec78984b11cda3c64275802f002e0064127870b1d1e3c5c95e853b0d521c043b286f7104620ec790870513e51c063808f191e2611e4385865d0822199c78f875b105622144418f210bfa20cc79187050bbe4d1c41286f70e522dd44cd875f11ed20ae78b8f190cc6197479286bf0d621f5472947019e2e3c6438586630cba1d744028f250d7e1ac471f46a98cd2198c39a87390af912c617d824f1e323c4c02280431d7a101c20982ed1d1e07c432e86670bc217fc2588f17257a14ec27189071a5e38f4059808d186d12c638586630cce201c285875d0e721cdc78a8f230c4a13443068e4285f7093c7478413080e014c17682fa893b07d4082810702063aaa17dc0511d7a011c7368f1903ae0bec0238e6d0e16133424e850509f63c5c78a86a909623c7a17dc0471cda014432e866705f6154c91f87a085f73c6478b84f104e9093e17d824f0e023c4c0238e6d00a6287a380c24f1d1e3c7417d802f0cd207c432e866709121c0429f856514420b247708045009e39b475e8f190bfe13ac0eb882b0bc2269469789150166020c61b805d00b6015c78a8eff022e3aaa510c65d0cd212242b2824f1d1e3c7429f82fb080e104c1798a21009e3af4244865d0cce2c1478c4a218cba19a42448565049e3a3c78e853f05f6101c20982f3120e39b450fcee105263c42483c1f119b6010c0fc8ebc8fc3048c29d8be48b8713447b4424f849e0bec2e18e7b008a3bdc1468f328b87093c14c8f32849f0bec203841305e619a432e824f0b861f841638907008e159450f808d144226bc57f8f4125a2048c5f24aff8a160a447a34a21858e14fc5f28335069e35443d98d7e943f197402380430cd215943f082c7143e14fc6b98ad11d8a35742718ec10ada3b0a50fc047143d241e203841305e60bec12785c30fc22c1c483853f135e39c45108c66920f170c12782fb080e104c17987e1120e2c1c2b68e731cee0b1c57f8d5d8cd2197424484d10aca35ca583c2fb049e170c203841305e61f8448386690cba3574244853f0aca2c1a6aec9af1ce21414633c2911cf12c1e17d824f0b86101c20982f30fc2241c16385731cc6042c09f8be4920f0b1c203841305e619a432e85631cea14f40918b068fc319a432e8e61008e0114021856525323a241488e9b120e1f849688e871d2619743338e99160b17fc2f08d7a8fc33a1c749865d0cce142c3fe856d1d2a22147518e990bfe1f8426885e11c8d241e7438e891d26101c32e84110cce3a841d78605120d170e2e186d185323a422e1c24f05f6170c5828c670da20a742b98eb28da30a743688f4700a60a3c77946d1823613543684c678ada0a747a94b058cd219742b185c302360b1c03f840708260bcc5828b0782922f92582c53d053a3d7a2e1c28f0b85288629487a1080e4a822e1c5c3142f0a641418f008b870a64127873502360bec203841305e607cc0fa80ad04e63b9494085c30f4e188c2668ead1e4e1b4629f8f928b8700642038411009e1c444a2894d107e0eaa127c24f05323a4479a865d0cd20bec3318667242e104c20685c3063e093c147829d053228842b28323005e005c00c840705e6046c50b8b050a7e1b42582c2c701fa2f9250bca171e8e1c044f8853f09aa2c0650e927b0929285e395847b058e1d8439d8ee51e4e1c4438089f10a7e1bdc50b8b05104623da510c0531dc9093e17d824f1442122457fc9af14df0a347374a21849e3984163840708260bcc17d840d0b860c8c53787cd0ec20be4334865d0aca39c44f8853f142e288407e8be526ce2bfa127c413081a170c19180fd05f6011c203841305e629bc1278a1f935e0a34793424f882610342e182fb008a4a6432e8669008e159402187cd0ec20be4017840705e6198c333824f1d1227c429f8a1717ca2884091879f00161cac9399100849f1f34146824f0a7e3a42483c5e5072a3572127c7010ec207c466d8775143a287c93d89070932093c0b38ebe94df19a40f8865d1d3e39f41638047008615947a58ecb0a7e29ba57fc413081a3984739812324e639d24d7c9af00a6011c73449af9ce20114774481b935e28a2368cf3d0ade4b422e1c5c30da2206c73492c9053a09cc39d8ef290371b442e192c9051e0a44139873b1cf11b462e186d11d120a4413c8e9b25123a32381c1f525511b4632e866905f6011c2b2840708260bcc2e1881b2532011c3e687031dd214fc6a88d7f05fa0cd476e86d117c91c0e023829104f21c0c29f8f4725123c0a381c2790e06010c3e68761005e07c46a88cdb0eea35fc19a8a1f17ca241c04586d1049e319c0af8eba90373be4148827910352b460f88a6e8b870bec203841305e619a40f981f10cba07d4940804f0aca170c7a58e9f1d9614fc1638a6f83f2336a40dcf0f25123dc22e1c65d0cd207d40f992810aca0bec022802f080e104c17985c31cc20a0c74682730e760a7474d45c38f9a0b1c2e1853f0e02) (q (ReplayFast.packedGroup 6 0xbec4f98111022e2c1c33481f30cc619740fa87d91cc239cc0918a6f1cd24a042af8e710072133c58284b3057e15fc00387e91d06225c73f8705092a266c96088fb015a39aa003c4cf0072168413b89c5000e24640604a6f85f629bc3ecc11105f6045c14182990fb11ac67a586b11d5d1f6633486630afa15fc0568f008d6302b47814461896615f208bc2fb13e6045c58342fd9076229a08bc2fd049e045c1eec70b09061d944a684110cce4d844358143907620ca08bc3dd022e04440a18e751ce2138c73b414382863d142738f5a828713ac2788f40822f09d43ad82fb0222045c334865d07ba157c2038663081a050c23786bf08c20a647968f351e4e3ce4797853b0fb21ac472944618cba198c35f8e971d3e3a4474c8ea30fb211843588e368287045c17d86d1022e044417d814305323cb20a1c2fb0222045c334865d07ba157c0a182991e4d050e17d8a910a760bec0a187d905323cd20a1c2fb0cba199c44285fd053239442ef8f36822f09d433481110cba0f742af82fd05f6398473a8e7d1ce2048c3ec853b0eb630f408b8142942f21dc1ec43dd89f609d417d8111049e0bf4203841303ea07cc94082ed07ba07d40f99281142e0a3c0054a1789e207d40f99281051e3bba1eec6630cd213ec2c18a0103ea07cc2418241005a12243a38e611cea39f44d7812305861bec9b087a301fa201491b88771d062fbc4578e8085fb0bf47358b7505f50bf650b82fa841b0a64780411193e62e7408882fb049e104c203870b100e30b41768c671cc20bf46bd8e731cfa1cac0fa81f3250239c401c8413080e10343ae84cd041a39dc7318d2f063e28e41d983dd1d02188444188771cce3a0c2378e6f0c1e1f5c2308e3287bb1d74266860d07ba39fc3038e6f13d2399217ece7d03ea07cc9408413081a1cec39c8737093a39ac18f804f05fa39947408e731ce2198c32e86671cee18942ff85e10c1a36da633cc67022219a43318e3d0e72161a71ecc670222093c403870b19b635ee27f875c98cf07d40f98407082630b417692810ade319c2b781f503e6101c2098c2d05da4a0471e811105f6103413a8d2f063e38fc6bd805d05323caa6bdcd7b12224b047218f4b1e7a3d14395934f05b23d343108ed69c8735ec48892c11226495c54893531eb24d4c9a78f791efa1cac31082d91db538fe39d8a3903e6198c20684110cce220430383d90c4a07bc0dd4e3d806200d47494d7b824a020c14c81dd1e5d35ce2f085789abb35bc6a8c21719ad336e33486630b0d2ff65fe8bed17c20cc46144bed865a0cec5f64bfd97be2ff41a38bf2985b336c17d8c2d1a730a3c14c8ee49a5f07d42d9810299b70bec616875e97cb101c208894517ca4b4a616c40708222514969884917cb013c1d5475f94de39a2088c24f0fee04445f2870b0ebe30b2633cc6709be13547a24c679e7a13ac7a8475f8e6a1d7a5f2c9f3173b0bec583c3ef1cf10e9602783a487df0a647984111849e27cc209840705da04443fb8717160e07d40f992810ada144c13a411187de044417d8a9185323cba311c09f26f9044639a83ef049e1d94203841305da1c5c11f865d173a0444453883b10921bdc00c825c822315b433386630c4a1cd40fa81f3080e104c1769281049e1c5c11f87f70eca0bec32e8411110a17f441986f7119e2f942b98623022216cc2d78a97151b2a443188a8c97cb104c20687c30ae60c725cec4070cba26064418881114d0fbe17d89f3049e1d943fb840708260bb438b8b0703ea07cc940823f0cba199c7388e790e6a15b473b83ef005a1bdc02782511cca17fc2f0898116f32dd473549819cee39cc0f886630cce28e4056886b1cc63a0431280630c1a15e46f1815f1a710fbe73b856d1ce61cd40fa81f3250239c438b87f7080e103432e866700322dd47358a3904ba02b41c38e631cde018c1f7888311023a0c23785fd1cfe11842ef8b5487df39bc1d98e771ce607cc331840d0822199c740862507b218349a781bb173a26b40e1834d13020fba5bac2811cdd2c1e0fa81f3250213342b68b75160e39e25bac4cd16ea13545838f5296eb13347a38b078e6a1d72088c11102363a12582c6690cc615f2106c09f0216083257fc06326f928f61488e6893e70bec14e89f2944307cc0f8804f032127ce14d8e6e904b1d944a642fb85f63c6c788882505f63c6c78889f3047e2bfa4f9c2fb1e363c6474789f31e22101c206846d147927ce17d8f1b1e32093c13a84e913e6288251ec1df03e607d451e8aeb005a011457fc2951dc12bae0f88aa9042a2ada51ec1f303e2197433381f5011e00b424086e11e260a54770825d147a3af42ff81f90bc22baa51ec4831e2a1204789866303c6181c0c38ed325263c8430785df1711288626684e909de3c4c78b8a1f8e2a1ca24f9c0471e25241e209840d24e523de12882ec904b0a7c73647298aa612a2258cee104fe3bfa17dce8f049e19a40f9865d03ea0bec258802d09023c4c3948f170abe14ec78c84811e2619743338825112e3c842fe85df16f1209678b86630cba3c9435f86b117011ca674781f503e60bec258802d093a093c38588070eba120c78a850b1cda01742408f131e32134401c88248e0308545ae44b184823bfc11f8ee104f63c4224ec1f303ea4da217dc24f0e163a3c2098407081a00bc17d8f130962) (ReplayFast.packedGroup 6 0x1b8c5b5861309ca3dba483c06f008e27cc27e86e30951227e4058e7b01d6162433480af0cc601b412792610b05202e07585890cd202bc331880b113e4acc003489f901603ac2c486690cc6160c07585890cd2198c18986cb0afd202e78687e9850e3cca3f3cf0d05163dba090c12107b91f860fa80691246093a311c6690cc61b2c2be43dd83e2188c0f883dc8e8308445ec472989da13d47a2470383e607d413a808d012200b40f886d18da22b74552823515dd1b46368821115651b461138a508d9701ec37d46a992ba2652311c21504462f622b9c0070ae6398c0398e6b16ea39b22b9ce6d000e15cc03b8b788ae7082c73344ab8eca1034208870b129a21ac1ec41118e161d72004c86f0c49001e12780070012045c088441783e229a410a8a8287bb36bc61342fb84ea0b0e17d82c309a613a47a842fb9e7a3d1c26e8f4485870b0c7a9411f8dc21b8c01641178e2a011c28387288223044417d83dd000e12ac0218045022e044400482fb05223a2475c8573080e104c003804505da0bec08f81f904ea023420b4573a5861aa448386fa882f002417d824f080e07c420684171792202c19f847317a112ae08882fb03e607c40fa802d0dc212ac311834b0ae6084c57046b18c1e2e22311c1f114d21b8410a8573150512ae08b82fb03ea07cc01684830012001c1278413080e103409986b10956170404882ed0c4611b41088aea8d630a6c13a8f2b09a63c9a354c291113e134c7754573893a101c206921b2186097451c92c289571bbc37085c10b761e4208bc007095627cc08b44ab82220bec1eec23f04824b0a08bc1111d36002400382fb049e045c3fb857307ba12ac311c41303e607c420681f50e2e011412e849d005a2be419b834d15ae2b8418e8951147112ae779828d1e61105e00382fb082607cc20381f103ea2f6c5348343005a2f2402282ec87bb15cc759810b0fee07cc203840d03ea07e47638043005a120c7a983dd153a0d342368a8287bb010c7a381f303e2197433383dd03221b2c0c743dd812209d4161c4d11ecd045e08882fb022e0b0c209840d06460f72161c1111d36002400382fb03e607c40fa8133058600b404a85a70b6216bc20b8a69042e2a5a20bc34f15f202d45c142c3800e002409981111d360bec2098407008a010c1768ef31d8e0b0c08f81f1082d0f7600480070cd2198c38186fb0b0d045e78582811e6104460048007049e19a42098663081a1c2c403850b0eba1cd439d8739063e1c0c2c3406391ca11ca004c24f022e0444004806307ba3d7a031c00905f60a6c7964009800e045c12089f30da212ac00484d909ca3cf2004c4ab0da2045c088874104e60be417d86a902461e4c003824113e609840048f3d0d621c940318622801307d40f981170482002401682fb022202b435481230cd2197400389f30abe14ec0a28a8880130bec36887e7049e045c003824113e604441ee86a9024600243f044ab85f61b441278117000e09044f9811107ba02b435481f303ea120c016804500861f8451a899f12360a4475284ab1d711f86022889e8da3093c08b86690cba001c12089f30abe04441ee80ad05f61aa420981f3080e07d47a3853b0142120c016804500860bb47798ec705862b421eec0ad0cd2198c1ee46a9822e044412786690cc602b43548e9b07bb0f742bf46a985f6045c08880ad000e090433481f30cc607d43548045005a120c2bf46a985223a22088c6a9000e045c12082fb03e607d40888f5f160a120c01680450522002a088c007022e090433481f30cc607d408880450da1044617d8007022e1aa408886690cba09044f9855f0826101c20682ed160a1bec19187e9113e03f43f0489f9e8e0a4477446d1805a120c2be4111857e125408886d0892b01149694111848227cc24a811109ca3a6c1618ef2822309044f9849503e607d40888a6f090600b401787e902460b0c29d8ef320ae227a3f4d2bb1d111aa63348007022e104c331840d0e7609cc51c83230d5215f2368ce970586002a24ac4951d251aa620684111136140c9678461836e285a08bc00705f6093c209840703e2103432e811708c20bb436887e9063e2c14961870b0d52226c281875d265620142398a91067e08546684a918cd2197458d8da31b5227cc2c5855f1b491fa617d84610fd129be33486630cba199c74a82c322011b4623082fb25861b4412782fb000e1184203841305da4b0c354870b03e2103432e8b051136140c199832b0eba4cac40284731ab927ce0f981f50902011c01649c5919e229a3f4d2c30da3093c203841308c20bb4003870b0d5212cc3fa92bd0a121d7224ac2c31dd1118608b81f503e64a04334865d0abe08fc0038045005a118417d84950da23a323eccac704222bca368c2811d2112560fa81f3047e01140169281092a3c0c1408f26892b048c0f8853b099e2a245738b6d0122084455f44618906101c0f8840d1d2a3cf429d8ae7042a11b45a74277847e011401641179e0e0bec1408f2c822312bc58240078222001c73a811705f619a4331857d0afe0a0c0568f06800f093c17d89f30222045c5838669082607cc203866303ea001c29482770afa15fc25982ed250202b4368853b05063c0a13bc0070a520bec4f98111022e2c1c1278669082607cc203866303ea398429d8e7125020bb42304007849e)))) (q (q (ReplayFast.packedGroup 6 0x87c570470d84420f7237ec55725d91b360f88a930d63084c577460d812a09d402382c28c0b04ac0988006892b0ba424a45c38cd2198c098857e8af319a4331809b027a160a283d2610cd2198c37d8a01062214042c144b1813e042457f43d1808a017a13bd2ef04ed0ebe404870b0f210b66404870b0d9909de95c8bb0849f07c436492e683c721241d7411f83e607d408f40ada58612c478d405f85c233f2007c0ad1ec209dc0078ef700be39ec2858f6f052a3cca02fc00f1dee0a4c799400f8a0e3d2413b84cd015a3d840f18011005e012c022804f049e39ec764800f1eaa13fc7b48f6f03ae253c02f89a5122a0a2c0418f0d00ae1bec1888eb4801f003c7b4405f83c6011473d80110096093c74e8105020e170c75a400f83c6011473d805d009e3b240258e9d005e09dc26681d71056078c13b8045095e141c2898f49009e3b242f08e7b03ae017401784cd1226495c02f800f1ee9078e16c860704ee13340f18f6f015a3d847b484ff1eaa142c73d805d05b23b240eb85071e921784007c8810af2003a16cc1e31ede1c4420384110e7209dc0568f611ed213fc7aa850b1cf613342838f491eea4d4c4cd92c107a23ddc4d092750bbe199c32e85fd14423ccc0e182870c863c34307870c83c708fc2838f4904ee02b47b081f30cc6197433381f50c0a39ec2808f691eaa18347ba85fd0bbe0b64510808903c600b476c92930d610b660568f6104ee181473d8f690c1a141c7a485011eaa1c9437e823f099a07cc203841103ea3b2401e831913364b0416c8ed900d600b4370873987560972306c277015a3d843028e7b0a023d547b485071e921bf42668f330c0e3b2447c82890c1a183c7868f770e1b188476c46058e9218147aa8483113e1f9a302c50700fe1d2413b84af0a25141e0568f6104ee141c73d85051ede0a7c799427784ee09d43868eb500ea01a4302470d84ea09dc1058ed900d601e4302ce7b1eaa137c7b442dd8e220ee213bc2771ede0b747a4827509d23da22e1c1f502060c44786828b04fe39ec0228ef685bb09dc7b781f503e64a0477b848105ba00b4120827f1e190b760fa81f325023bdc13b8f6f008e0a5c73d4277815a3d8413b82dd021a39ea16ec27705ba3c34141827d1e3a3bdc02582df25a50b760568f6104ee1f447a48413080e103432e84110cce1cec13982dd090649cc44f88150276012c024875d1dee3b243868f75075e18141ca85e51ba6020460342dd815a3d8413b87d11e921f847aa42778b863d540568f610ade120c13b8e7b0e72093c40a87a31e9209d42758f6884ef093c40a8413080e103409e827705ba0bd42e28d9f06e1170e13a824f095e202c78680ad1ec2093c3f48e7b027a0f2c2e18f488fd307cc0fa84d50fd23d22405c6690cc617cc9a685868fd34a0413e8ef68fc3135413a42dd902a19a420981f3080e103432e81f50aca4a04387872305ea1cd439d832706d5043609c922a815b19a433185890fc215fc0868e9d05ba013424080ad1dee227c78687e904f23c723f4c80b05ba043474e804d0fd213f40fa81f3090201bc01686e30b121f8433186690b06184c7b784ef1ed1202e16e87e909fa09d23f4ce7b0fd21f84405489f83e607d4120807b00590b763f082dd1017198c33485890afd0b7605685890cba19a42ae810d1d3a0b7440587e91cf5202e209840703e207d4020813705de039a3f4c7e1015a3bdc2c486690cc60a3c13e8f1d1e1a01ec3f442dd8b121974334855d0fc202b477b810d1d3a104c203866305ba4bb41778011008239ec13e8f0d0fd3289c2c147e1815a3bdc0868e9d0b1219a432e81f50fd23c7409687e100ea202c081855d06224bb47868041113d1f860868e9d0fd23c7409680ad1dee162448380691cf601cc3f049078cd2198c0fa8103062a15f2405c10d1d3a01342c487e91e3a04b416e80ad1dee07d403a8103093a0c441ab8f0d0f46202a3f4c0ad1dee043474e85890826101c19482ef05ba04ac50242dd8cd207c432e81f501ca037c026855c815b043474e85890cd207cc0f8865d03ea012c0568f0d05ba4a042ae92ed01ce0b7c78e890702561fa2483c10d1d3a07d402585890cd207cc16e823f005a120c96d42dd85ba162433486630afe043474e804b03e207d44838f1d025a0b7c06f490780d239ec05682831e191fa61418e7a85bb01bc73d80ad1e1a043474e858905ba0b7c1418f1c815b16243348663256a02b216ec04b0cd207c432e81f501ce08f42ae40ad821a3a74025823f0b1219a40f9866303ea00b4241857f021a3a740fa804b0b1219a40f9823f005a120c33180ad0af904362c480af021a3ad416e8f0d00e6188c12742dd85ba1fa473d4623862201cc5138622913f09f473d47e184fa3c3216ec10d1d6a1624334865d015e158c33180690fc2093c18a831102623c342be8483120e3d2429d82771dee09fc7b78f6909c60b747b489071e92197433380431d92227c2ff926a913f140c405c27f1edd09de0f981f504ed043644f85890cd219740578563101639ec33180eb0afe241c7a4853b021a13342818f6f1ed249bc51a489f8b1219a432e80af0ac6202c73d866301d615fc4838f490a7601bc12784830b06227c78681f3080e104433381f5123600b402180451d923bdc13f8f6f0c261c347ba83af0c0a0e542f28ddc9237) (ReplayFast.packedGroup 6 0x103420886671066225c45e405f89f2287a017c00f005e02f402f808d0ae639b473c8093147902f602f80bd053e0a7478840bd87de3c6a02fc4070cba260408a808d00be024c2b9800700ee02f208ac11500be024c04685730e7602f203ec4bf00f90456385805f0126001c008825d004202342b9823f08261034208866707b202f4039827106461d9437b883f106502f605e820d1dfd02f614182871e2102b625f850e8127012c056405f811a017c3af8e6c80bf017c69c8ee080bf0a4c1478f1080af4b2477f92dd1dc100be007808d005e015c127805700be013c090870b05c2212412c40578cd2198c0498115037202f40fc8056817b06e40ec80bd1102071c02f82e100222f9202bc1d9037202f402b81c683731cec5138313004201dc255827080af045426680930cd2198c32e866700be013c0dc8011269a3adc7b58f571ef63b2c7a58f3500ae07846b941d98cc61e4c08a80930cd207640fcc4ff0b05076604986690cc61e4c2c341c79df20a4c79a40bd817a045404680930cce071c73380770c424cbc9a6880b0cd2198c9418582838f02f439d80930cd2198c0e3936104e20c4c2c341c78336101c206865d082226041ec40bd811a39dc206865d0822199c73580bd1cce076473281c71cde093c1ea81eb04f60ed402f81b9135e17fc2f08c9483b302340ec40bd811a02f40ecc24f0377013c02f40bd811a02f412781b980a6017a05ec08d1cca39dc73880bd0242093c02f8011110239bc73581f3081a10441eb8e8103820edc398860913d1048604684070822093c1d582e1128902f60468e77099a134416c8e72805f00bc00740938c4601cc09a8120805f023401780bd012607e205ece6f017a39e2017c08d0372091c38b805f05c2013c0258011005e014c12c8a27070e06ec4078655062226bc7378e651cc239e473b81d9129e17841e64311811a06e418883d100ae0f747b38f311d363d1c27581e1013e041c04185fb12223d4c9ae89d10d950f7602b8729053e3afc7488f271e5e075c4a7810710c906ee0dc8011144e06ea0dcc1b91cf239ac1448e6e87a33cd414f8f7086233acc14f8eac849f093c7348e6b04f639ba0ddc6630cd2188c2c141b9837206ea127c24f05260a1c76e424f9e0209f477241f99e620a5c7724093853e024a0ddcf3105163c020dcc29f050e3c2a05ec295053e39a2049ce7905263bca046c093017a023413a8115048201b44f992610586120c37d93610a0e227c18880430af2047e0db81e8822b202439d8110817b023413a80bd01260f4439c87a305b204547828f0909ae134478381171e050456331809307a202f439c87a3011a0b6413a83290cd21974333827b22021f9c26b84d10016045c774408d817a024c1e881f30cc619740fa808d0e721e8c28585030d82170c08f827b1dde002c35981df0d9a093c044808f120e00b408a8ea4823f197433186c11e123c1c35981df1e0e07cc0fa86cd049e02240478907005a3aa408ac115152d023605e86630cba047c2418501113e1b04021808d011e093c0ef81d31d89047e049926100da13340dd81b90cc6197409e811e8377024c930806d07ba06e666d812183ea0c4408140bd812619a433181b924c206ec0fc8275017a04842be81bb03f209d405e81211e56498479a8f310e4204f4407836f06e20be418882e71d5a12c474841218cc619742418501113e1b047968041011a048474841f99e6201b412089f31e4e13a479740bd80da09044f98f270cc6197405e84830a0e140444f86c11e5e3cb4021808f0d663afc87d92ae817b0f74266840d080e11c440692610cd2198c79580bd0622161a05ec3d11dca01b412089f31e4e00fc9308f3503ea09cc081836b093a3ab415f82e70086249c7488ebf1352027c08481f9123202f21eec06d080e441c046849d04e506ee93086690cc61c2c404873b0be61d7428585828373024c1e886690cc607d439c8f3103723ab4034860502060c541e58f270376142c281857c83770b64795827509a23cba0dcc09307a21ce47988f01082607cc0f8840d03ea03ac0dd806b07ba105c1738e91021206e41938f35060229d45e58a7103f200b40218ebe83731c2c309850b0371105e4048407081a3fec1b843dd827a03ac33486630b0606e638586690cc606e430941bb84163b520dcc5030afd024e0dc809300d206ec76a820b1d5906ee04981b900da01a43f0820b1d520a0475540ad8e2e0ba412d4093881a101c23686630cba001c02080ad012e024c2668139023f1b040f882fb0e0502b60038041023e127424a840d080e11b433481f30cc607d40dd802d04820f7405641bb800e1034203846d0cd2198c24181bb082e181409c857e85f70bec306c21504462bca17dcae1042e2d820ddc1f10e4906e60f981f500d6001c0208495037202b4120862113e600b424181bb05f6183437e850c8377120c03581f30cc6199c31281ba85f7024417d470d843a086c5b041b980d6001c020866903e6198c38681b9012e024c460850b0c0a15fa386c06b000e010408f849d081a101c23686690cc60f761ee80950eba043430287f50b050f760f981f10cc619740fa850b01221b041ee870d0d9a1c9401647e79e320f4477747e19da20a0413d8ed307a23b323d1cef304f63c2a39cc739052a0a2476e47399dca09fc78047258426)) (q (ReplayFast.packedGroup 6 0xe3c1c582a305953a5620f8e949d3b10f42258e3898cb31946d084471b7d3a6e3b787732536377a74cc2ab1b413a5e22187950d2a284a74ac92f126a260c4ae83f907120b2a0b1c44710ba4bec32a415b82b6058c482430b8e2e0c2a749c38108290fde025830d8e22097204cc30d01310c2e022825c860f0c2c1fb83069d2321dc0db93950d9618aa747c835111534be1248d2e9097212c4484e8d852e46b2744ce891b860fa46fd4e8987c20f946e64e8785e60bbc02585d89d0b0dec4248e769d0710c48704e8190921a2473b45c388a20d6c2e14e7f88623fea73ec4510e611ede20d82cc8f4f1edc3d34e7b8b0e12ec2e24e7988360b4273bc4311a7222aa73ace3d1b6d39ce1d5804f075139c600d801101c539be69c88a48ea710c442a868511550fb62d88753097a14421f3c3ed1bf60f9c6524e6d8d4248ca609c6570cb6304c1934e6b85123eaa734c4bb14a31a8452847bd8f7a35bc1a48e369a5b34b41904e678936499a732c0770641398e15c8cae9cc3090c120831e9b6f240c6db4e4392161faa49ec93d078138fe42e88b49c7b1ee43df86f69c071a0c24d85fc9b6f0c8481982670059301e60383229b5f1a244e2c431109227126d2c6890f0a12526d1c849119e1c0a6cfc76f11492df62e9866a8fbb160c2c0852520691c6e5be8b8100590e9e38d87dd074d1c6e1d3871b075535ee42487029ae7056450a4d3987521c5c4904d2f816633f615582ca99b71d6c4484c9588960c263ca830898cf1b2c2c04c658886112c7084c55852a44a2502c5b1140930f67d08f89052a3e9a616c48b1c310d3e1a5834f1c6d304e9b0858697432e8485b90751f6d2e865d0828b052e4252603c7bf14720c725f6c1b321b52f967dd912f04fa42fa5d0cf8b04fe3e7a5cec4ad039601341764853885a214c3c688a496f310b4424855905c20ea25bacd470f2a33ca5b6c0c924ed2dae14c829d050644da5a7c4bd0b0120fe3a8888e86ff1744434883f06fd2c1e2698fd4960b3eac7dd82851fcd2bfe24591c095d7487432a4ae78cae196c2c3457d89761a842be4a35946a3eaa570c2631c1d041e0839012893b1a942a7849d117d2b5e89e8fab052642aa569c06d14712b462ef919a957f1dbc3f94a91891217a251ec63524611e5e83c8a3c85630ac43cb830494df1a2c1714a51990e189a2aad21f0aaa09bc03b862a947b15546b08580946b3e7413f8fe687db0fb41f28c96945321244b04a278862230c8704a21886223844e6441d883a106c6704a1f8f0e23842ac4a178d4201ea0c3c84f030e0eb2083c1071f91282e4679262940b1d6c28a4a01919e21c499088a693ff0aec96a49f38976143a4f4d233033123064608745063d27463d78980939b1e1494d49cb897616020b8c48b0a8905b60b8800502d927269318d88936b0f945a1484d856e1052129c42d04a621341d449af80d202524cec6332461260635288be92a3172c99449038202240a128c25103060eb20c4c179031200b23f0c6830fc1253e1319120929b103c202841302d5248e37186e1081e101415c83ab0752013c0ba802c8aa714542a9851286ff0dfc419492187520eac027825a92372c4458a86f6920f2e845d286f691f30f948b348c1863e2304191416ba47605ac20a44b7809612da460c0731471227e116921900924c0a44ac48109061432432c9cb145120f615b86f69017013425647f584c644ba3f4c06d04dd1f9e46192628fc3126c2ae47bd86a20d146c347a78f7a1bda3d2c8d724c51e8e0cd81e8831b10bc0c6479d830e180a3bdc86b0c951d8e43588750ded1d7e3d287ab0ded1cee35085828d3f12ec315464b8f4e1eb437b45fb8896319225ac599096915e62fd869e87bb231c2bc403b80760f72106c50b0419168e3b485a28c3b192c30e46058e321812383c44b2125157e28f855e8aff1a3c2bf43118e0e0c420f0c21903c10ce619c8bec8e73174c922473188563fea397c5cb18251c8e11b911c863310d482040a58e1e1c8a032c065014900f601e83188e5322543b1451d88fa1472331c6990cc5195622386548ab310c42ac454f8d4a153a283c67d0a0d0f3603783cc8e4f10ac66c472589d64d4a390c43313910636343818c8e3b1f3439582ff0ec21e7a1e8c42904090ba638b82e887430e841e841f78e3207da383c483113d08f6029823c8e071a344e646fd8a12380a03dc07b14011bee02989208d9b07c421b88ab0f161df433585d10ded1b0611691d301c5198e22688b08cab1a54505462390d621d43bd4605894a1a2c7ef455fa4aa157a2fdc0d31969178606a899c8b8723a492d457f8c6248c22bcc4410f2a0cec5274573909e42022acc8491149153e3dd886d1171141e28f85a90ac51406437888a89f321bc45c4417882e160a258c68b045912ae3c7929a893b1ed437b44958b560b8a20bd30700ea15f2206c86d0f390ba602582e904bd0fee2a785590cd50fbe1fd89b487bb178c1ca816e87b301240fe935f0e390f460a88726879b140408641f780a207da1dbc89b0d42140c387862d1c061a0c2e5883c862700fc383849686231c3c27d872f00f64e0c4ff824f8d06147c249420d8e7629142df875c83f301b43a286d683c3084410e8bd883b3169c98e41c7842a388a0dccb21042e2b4a090c02125c504562828a1e817b085c62a408d8cc6) (q (ReplayFast.packedGroup 6 0xf841ba826308563b6c77340b18092290c194835f06b2319444980b11a2633846798b75083e3b4a058c04914860ca41af8359130a02c46d08d5307c20dd4124842b1db62c84592842121a63ab46dc816720a20e5c4ba890d140604646da80af0b5a1a240e7800b114e4ab43f2879b0eaa4322058c04914860ca41af835918ca26143ca842b1db602c46b283e106ea098c3f48d851aca0dd42108ead1b0215540b3913b061225b41cd8835114e2294448868909650c264b189771fe902c621586990f2a10844498c6504920aac5268b4716822d145a18ead073a38340b38677054602bc05d80b10172382c2d686892536073c00588a7255a1dbc38f883509120b342a5895712b60de41bb921d12c6274c45983090bde1f9407886510e12240439489da873b2d0c5a3842121a643347568e0d02ce0e745018e0b0b5a073c00587350fca43221cec935126625744b882cd1b3e0e724c2ce5f1a8e2b846c38dbd1c1e224c21082ab07c20dd44c2462f847a315c303d31f04c9176600081408a0749a40f744b58cba483c017436f84920d0c85f434f842231aa152c4c30c5d01260708c0b00920f8460c824d889e1cc2024c0e1181601241268c1906ea0a94228925a854b038460c8c4718922fec19b879504c61fa462085552241093676b8049948639f40708bd904222f0c0708c4918322fec6058375188e1e543f48c4104c60dac2aa913b009244e43bf87c310e63b62125c2111a91038675980e1054a171c97840e19d6603844f484571d12041422c836f08020d3c152854f04e23a5477587031c0a28543039121215a176413e824d049645747d681110a12140c285915522ae12d48ac4f0786ea3b024f4c2a5086e27a277fc2491b993be612490709dd7087c6e649e981c20a940f8923b0d4a22fc4f488bc9dd34c7c4a482009d9343d41cb4eb381c2114c152842903e248ec35288bd253a27a63da87bb03e21a344f44e9d8952180a397c6870e5d3a66214905482433ae409086f684bf1c5c12f4e95843e38da73ac21f16c12de674c8d6495c32b846de49f781b205f41004107820e4122152cf03054a0384229842708e1176613f828b215a3eb402285d904ba1c5c45244c9a4664b2a090c121004e040a1fac78d07b7211445242a5854a3c0a16dc401114d0a9607081050856114c239926306d5038607083db054a428c07082db07b7087c71c42f584920e7216dc0e11b120a9472f8349043233342e38df1248202bc50a81591c0a1dbc21b88ff13de3842152c0e104263522070c21f01c104261f483f481c304241528e0524821c0c50a83db01c237ec0648b5d16c2474c17a8173005a1dfc38983190d1a0bf437b82db04d627dc5bc8eb3036a13225bccb5d16c203ac76449f78f26040419042db81c204241528e050e06490416d81f1086a28541ed89678742116c20a44c98992254e439862a8fd3111c42e8e3f25f20f0a1edc109054a490406480e116ba2d848e98a1505ea05cc0168e050efe1c0c389868d03660bf43b186f704db09b41ed47bd88420462084c0e11c6e35bc15284370212490405787bd142a05643f48dfb05ea171c431c9ef1b991fa61529241015e28540708e371ade10dc08491d305ea171c0b98dcd083e1fa422a8e050e061c4c5ae8b61020a20ec1b88e748fd335bc3de8e371b523a7415590ff12ae258c076830885eb038497842a581c23c0a08cc67713ed04263b787732536388a070c42b1e123a5447f8ee9141e31948518a0f1dee0cf43ca842b11fe3bfc082873108ea10245bc8ef904c60f841ba804901c20b9c17a811902120c1c4b3895312f60a941e1874910ae223a17ad00b20f24042070d1af20f244e2024c731081211d45bc840b08563ab450784ab11fe1dbc6ed88a50cb2195c32d804905ea44f43ef87db01c10bd613787e900ee0792070d133226e171428581ee8093181c17a886300920382774ce7d020a0dac23a4e958856224c23a8471065210e422784511dd21b2474a87031c0a0c64920876f260202bc78388491dd53c262158893020a4bfc47f8e0f088e3c22786c6850bf93c2e7028a1524821dbc503c159140d3c2621588ff1c1e11d4238832908a24b1c6de8e05063249042e3876f1b0e02bc6f78f0785563c1620f83750d9d3b2e345817d1d953c0e10f82131a41265e4cb86549e03488c1834eff8426344a77cc2131a053bde1098cf29d2f0aac74b4ef38356058a775c21919113ba610c8c7c9d2b086464b42a39d2a0a8c0fd4ee5851644ba770c4471c7d3b761248d869db727b462b88a49b3f20d46cf4ed98e6a223a76bc42b21853b563ca8ed385562932768c42b1d593b3620c839a9d97036c1014ec99c7a0c82763c8690ba21892762c7432595217e0b0885e9d8711142268e109d830aac20f88fc9cf71a8473d873a9d7f28548e98194871b494c47e838d059912ae21a84aa85fb10d417e4ebd886a105275dc8cf1d593ae6012801f020528ce51983969d6f0f8c1e248319062174c1c24eb58f0e3a1c4524eb3948e38c22fbc6570bed30d62238c350791038601180e0882310449754e3f8d2a38fa757c877111d3ab6342910a9d5706840b14ea9908e4882752c40d1d3f1a2474f4ea3908e222a750c8d1139a10044e84e9f8f16211445141cf8d124a6c453877d0f16073a1c7c84711210e2e42388a28547) (ReplayFast.packedGroup 6 0x22044418d2a876b478402a936121220ed48a64ad195a246da695ce050ab20e2c1fa88a51d3e228c33f8d2b1c6e38946e78d711c3638b424582490c764362695cd7f1a5637647238d771c820fa40b38249017641441ec8ff89aff35fc1f483e51bde379c6e28de10c7621c48e888c91be535fe6bf8d831ece3b7431d8de69b07433c86990c10bbe1ad472c4d7fa32a431c6f082491b06122c6bf4de19bce122c6f04edd9dba37ba7b3c2491dba18ec6c14f639f7a177c7e34f618e16220444185029ebf451426891409eb709ec7d14f599f7a13447df4f579f1e13447c84f5589aa43627a4cf4924253d4e2c5800a893349ec24c4f51801648041c891a69e9b04f423a407ba72201ea511c5df14453d2e886829323553d2690485df23ad3d1e87984d121c9140e21588a48027004c008808f0a053aae1ba8eaa9e8b16bc9554f4186f63ff279ec8e51bb53b7e4248ede9e6f0d1c233439d919e0e725eaced117a93cd621588e913993cce1ef84669da323947684f3188b222ea797c62f1e5b09240054f2b8f0a3c9e470838a90a31e2c42888aa931b224c155898d0e0d3c56226820e9e1f3c542c04e639e1e13b427091688563112c15843f5886a0fd24c2c445130927fe07f8e628f731ee44ff4413882600bc3b7840705e51b3634686cc949b110c5264a13888e284a1ccc41f0731349e03c8d269e473c8c70a863d19393c8e31f863b194136762238d9c9553085c10e8aa896eb088c5ba4f218a3e157278fc6a705f532c61118cb09e3b006c00880e6971318dc31d8b88847705d411d4f1b9f6609f48924f198e3212b278bc6a10c4d2b8632f8ae09e2b1cec265480b8ab6202a789c6210c493c467de84d31f7d3c3e8b784d522f53c2e8cb84d523410a6e14d91851f6a0a7c8ad4f099326119a74acfcf1d2a3f8a775cfb71f5e134c7d84ee38cca196c3004edf886222aa76bc40908020ea276ad33d0b0d3b4e011801501c53b0e13c828f1f453a9611f8ea49d671a344554b6b884a4b920f0c6a703c106260c492188c372dac30d4e4b9c96472426a91de9d4b090c1774e9b9c963f3c74ac4d31fad392e27084ed2375390e338866f1c3d36ce338866f1b6538fe8ad8fb5052642d261bc76f005d08ee2e9823a913319c43378c36894b0f4c25288990e320eb214dce3f05320a6c7f14e3f9f860a748d44e0d8d1a227a6dec44721060f226dccdb9194218e47144db98c7a18c465141e18d92078410b8bb0978f08745e34d9f8862210c4554b6b96d6367c142829b1f41367e5b58fa705023f122aec6890ab935863c087850959353e6a78fa504f23e526a7c28f0506427a1bec0d1005908ee1be823a90cb21942d04103802600440814cb1842e2b72632c175038130f604580e702892f7e11182171a3502f6111821d0179202e38a880a97772eec1448bdf04fe0a5c61e428997760a7c1448c3c97bf3e34145909697772eec5ef827b052630f25efd13704fa3f125ddd0c921420a1c7cb4b7996f22eec13f82971f492eee7ca828b213d2de68818fe304fa452a391c6a70e4608945e882291775186e30d912122520a7c7cf461b8c363edc1448fac8c370a2c143915c840f01d43a180070996186c10349e98442088c658433593d20cd46a6834117e527a61a589e8896303542584b75843a2aca5a3d187201a0b2485a43c388860f0a5a0c6a725e208741118bba95c319942c34a07801647ac13f914693d30ccc19f8bde866b0cd41958be0803b00740088196930b1a5c0d5820e8fcb147c06b85ad25091ca62c1866b0b9a38f2384d0ff12b21c1a244c6850d4a11dc45188a9108210043dd88be87171a141c54389887a1a641c4439d8a9e1a941ce877d08ed0ef686688af21a10e264638893068e1064155870714a6296c9298ec1121e1edc1c48466873b073c752840111790126393804881630cac1ce404981c2012421480b11be2302c88c8a11089a23fc81c8d971b86098c6f783371be21e540708c0b16622cd46af83bd12d2295c71f8deb0d421c0c70292410e2620ec3c886e50eca09c4895813b025a1f7208cce4314ad02c6024842901c202c472f8c49223239545088dbf0892478c08c8dbf1c22098c1ba83371b123ba4124841f05561dcc2a58ee31dbe49049b090791ac204ec2c040b18092428c24480b1009210a43848a1118ca11d42148ee91422446419487e50f2a1ca41f08b791aca382c124841f0ee60b344ab8963060a38149208287051204dc7cc84b31f2d1ca63ca872906ea1c7c13187e91b0a155489d89778e06437c70248fd8e261e423f2cda11aa636d43b98a15140e4902394cb791aca382c124841f0ee60b344ad89710e06285441a907c8e131224058804901c21c2460c471f888e0d0c20f88931da91c260708beb06863c2a244d1e3009102c64498049085203846238a11089a36f48f18e0f06ea02c408cc0d306be080492f840b05da0bcc027905e81633b746c3841f06560aac725854a809301240588def1be2340c5218dc31d86046423a43bd86861e546a7439d85560c1208cc69911262cc459a832906be0d646af8d9708461e5413182ab060a10ac4b2896b12d23a6c92988fd1282295c1688e3f116a02ec6f58857077a377c10785ad0a3e073c44780eb0e6a1cea058c47514860124194835f06b202c46a48d891b7e384421082490556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x434a02ec27d21a60a0c01e916680b7220c00687d1024e469a019c883235600d484681cd00fe003479c83d911021cdc27d805b270615d4019803b0fa2469c089904900ea093c265403b80fe404c083811d0ade469a019c883001a220403f8035235642340e684fb00b60c4489e85750a5201641ec87370066469c055805f0ade404c8d990490062027c04189131232030416482c721a60b748b3403391061cdc44083d9001a00d427d807f235642340e6805b0aea1624019852927063ce401d855b0aa246cc2fc861f099601d42bb9049236a1cb43e58761060221943cf403b801a0f6427d8883110201fc01a91ab211a073402d93830e6e15d401985f50d06016479c901305c600c41fd80830c3e2444265935d00ea15dc8248645236900ce03f91ab211a073402d93830d0646dc01f805909023ce40f5906912523b8c9108ab9177a00cc0a6865f0996020c76280751226028c492876502de00ec3f283870df6434a02dd1b700a2014c1d681eb20d2434c1ca8c84807f175c2f1938300a241a201ac00d110600d48d184fb00a900d60068881110646dc8d583d90c4244f401a85d70bc641a402884ad270614a428291a72356049c3599060806b220c310913d006a3ffc4f040359106188489e800d110646ac2ee805d006900f616f823c806b077432386b3234e1f44809803110550036441803d1f9200348b38125110600348b3919b235622048db803d1f921c944d28915006a042c141913d007e0164049403f8272020a006c883233646ac44091b7007a3f2439289a5122a00d40858065234e003484681cd00b2020c089811d2092404c2f9913d04fa434c16f84b6801b220c03291a7233646ac44091b7007a3f2439289a5122a266c960803502160f6439b8857033600fc287875b095e120c03c8621227a016c00691b50af64124089808304fa075c8699069047e013c0a7825b005a0b7c16b8cae801b016c8d3919b235646dc39289a5122a268451b927524b2266c01a870515a23cec79c879304fa434c11f81c9070e20e436c8823104e1bdc00690690376013c1d1839f25aa096c205884c801b075c59d816d02de191c0418673001a1a3c2c9851d0daa18620e4d1a723562b448cd830d128a0fdc02782e12026099430191b30a761f2c728403f80aa00fc8d1406587b21cdc40a875d1106466c8d58881236e00f47e48725134249d44cd92c102162b4427f91a300ca048c321913d02730734049c621211901967e4872513364b04307908d007f188447d913c807b042c441888123562b448cd91b707b21cdc0329167007a0f3c8d3403d8e0a024c304889b2346183c8468621227a04e44d4925709224d1c01e8539007e41a48d981bb21a504e644d88fb2345024e04986b30c81024e38289e324ae12449a385390a7600fc8d990130126434a032c883235604e48d386b300c9048e39992d880cb220c44091ab15a246dc8cd8705021604e48d38065202614ec248899f138e048c2cf4065910604e48d3810b1102466c8d5804100ca46cc8db809321a600fc13c913d0c42423435981c9144501964418139234e042c44091b723361c148d58ad10fc614e4248899f1342286451b83b90eea1b6441c838700ca0c348694065910622048d58ad1236e466c382810b0272469c29c8491133e28643f183b90eea1b4c4cd92c10e6e09e489e862115a6423443b80651aed0ee615f82c511ea434a09cc10b1102220c8db919b0e0a0f6439b850b0eba201c3fe91b3236a15b48098139077115b629f8039160227c21dcc041079a26bc8d19049124e206c38e410b9106466c8d583d90e6e133427584e309a23f248d391a3113621dc2b691b50ade41241dc916705fe1d741e68ad30b72201c2d59013064246cc29f810b17ed1d668d184d123351c468ce84d123251be68e384d123b9182e27590ae892f467c8c884eb1f7d0f661ec8d2b1ec21c3c38587570e221d6444088831c0a15641c583f51d3e228c33f8497069a1be43bb88370c160fa46c1460b9a06377c05d858d09161dcc80c91c50c1645c241bc34d0b2e232c31d8f4923e646248868f4b0592182c2e2813d1f011dde1a6877719fe37746f280bb0b1a1dcc465902923fe182c8c7477787d2092486590d30ee6232c72746f98df233741178d808df31be46be8d5b119618ec1f491aa8df30d3424586f907d2357c465863b23a11be624591952336455431d88c713920da224bc4971aae35b46b78d6b0c76122c8e791950722436224bc4971b9638ac70f82490ee6441435a911a892f0d0c24b87731b92388c124863b221a42d4462836924c6389a24bc4970916372471182490c76441224bd1cb21ba18ec77f43d99a563d8438587110eb2220444184971c0a15641c583f5114a3a7c68c8dc71c2a35a47098167049202ec3b9905d07b2401224bc88311021d6438887570e161c3c6958d590df20fa424b87771afe09241fa88a30cfe35d23bbc88311021be43ac87110eae1c2c3878d2b1ab2125c1c588a30cfe391224bc3e9069a1a9c46591ab236e466c8d990d322ce2b4401f8249092e267c4d08a19146e20dc36c87770a52164429f8f51202604ec2e24d83849235fa6accd59119615648898dd69aff433c86085df218d35662ac838b07ea3a7c6e98d591ba21dcc7a44d779136468a695cf610e1e1c2c3ab87110eb2) (ReplayFast.packedGroup 6 0x10c9454003899a0f64440873711061d7400280190022005c0038051008e000c03d8273147200d43b188070ffa0aec290876d1dc61e82001c88300060014003804700a600c201ac0350072478426d91f28073137c27891dc806b3f947f084d71fb500c656b828700a9001e002801700320f6439b84cd0eba000c4408883000e01640218045001a226c03d886910ee187c3af87dd0dee00c409888090f72040a018c3ad0c0600d4018805f099a138c905906b221a0ed41c885e51b8100c68c1828d0015003601a91dd237e138c8f04007800a0f6439b84cd0eba000c4418815000e0114006807b00620a3401f400d800a001c02083d90e6e13343ae8815100e011417880170032000c4418039001a00c201fd18922fa13448ba403987b21cdc3ae87fd102a201c0018883113615bc43483210b7215a437b876d081610142378335225e09ec85f400787b21cdc266875d102a000c441800700b500161ec8737099a1d744418005007e016440a8881000600e402dc05b00ba01ec02f84eb229a0a0c8c4405fa2820a048ba405da37e13ac8f0405b87b21cdc3ae88150006220c7ed8fbb050201ec7d5405980b23f4c7f284e31fc1016602c84f109d6471a02cd1d109ce47ca01fc8830e6e22041ec8003000a00e401f8fe523c20c44143914c807f13341ec88830e6e22040018005007200fc278805907b212a439b875d0006220c2d582992305016639b8003110602948ee8311050e452201fc3d9270612a434187370006220c7ed83111f5600fc05282d905c600f402ac27b1f3900fe44183111f56000c1408fba807313343ae87c5000e12049c184a90bae14a401c84d709be3fbc7f087d1022a02943fe8f831fd63eec7f682c70dfe1d843ba8a1b146e0a347ce823f061a096c1c3842d10720bcc411883c80733f9426d85ab23e5001e0038fe509aa4742003c4d109be3f4a002c3d90e6e000c4418005000e00d41e7803f09a23d3c8ba828d0502439425c9140806b00d48e884cf23e500d625784d70df100c67a3910c801b09ec1468f5f224d001e00283d90e6e13343ae80031102220c003800d090601bc44d805505ee0f3404b886910ee21bc30f813720de07a423a80310ebe01643818cb0806304dc23a8ad3025620747678f0f06421f7433480a908b648ec0fe82eb1879003626691bf23c2138c37c83cf021a45f403682812289001e00283d90e6e13343ae88811106001c8df91e123d2407438284e30bbe00e437c83cf100e1ff48be91e523ce27c429f84991439001e17b83d90e6e13343ae806f0b72226c437887710d2120c4408883001a001c01880fd0af611d422d881d006a40ba02cc9b516b900d610388a1247500c60068737099a1d742dc8144801b1cdc266875d0b720b6430981310bee228a002c3d90e6e13343ae800311064e0c2548683000a00c400685bf00b623d401a82e310120a3402c405b8f121f92006c3d909524e0c39b875d0006220c17b8a450136451400688f504f600d2006c00311061a0c39b878904f60a0401a917d061a02940064031899a00140184059a2fa3c941db40318fa20f6425484810e6e1d740018883006204dc06b805911ea00d4146803b84f644ba01acefd076e43ca018c2f7148a451413d828121e600f48be4005899a0f6439b875d0006220c00287d10062135c7b28035001607e401e803b229100d63e880348063000c4418031221a016c09b803e80b72914019c27b229900c67b681f9007a00c2002c4cd07b212a49c186830e6e1d740018883000a00cc02d880905c5016e4418003000a00fe01f918880b309040368ad3037e21ac311864b103900fe7b68281051a453425c910c80670f3c1068031a3120a048a64005899a135c002888307b23d9439b875d000600d400581f9229200c4019803b8502460a01ac27b051a45248c1806d148a0d740df4033895e04c4917403187b212a49c186830e6e1d74001888301360a0413d918300162024186800d8ac619942b9400587b212a439b85ab0eb9000e1ec88810e6e220c8d58f39001a000c266875d000a12a40188fc9076e468c26b91a7079e045c10687fd0b7e459c8d9913d236a0f2c4d7806b2092252c84640318e6e13c426f91a7234602941889167050644f2002c4cd236e46ac0288053009a011c83483ad21a63f240eb839509e2137c8d391a300aa00ec2dc81eb176d000e0068881110646dc8d583d90e6e000c7e48509007e0014018908d00d61bf42948509008e1d741e580970f8a16fc0e191a70d66191c2d289c713c900c60028883001a3ce40018fc9076e468c1ec91ab110246dc284803f0dfa14a402384810e6e183c3ae87c5006201b489e8733024616744d581c3138e026c2df85a1234d00c604b81c30b3a1ccc395913d236a0904569877b037d0016441800d1e72000c7e483b723460f648d58881236e142401f8047020a291489e8733000a42342ce81c301350016082800d1106000c7e4806b0795000e006888323561cdc01a908d039a0164001901300620014041811d0236469c0529166800b220c8d58035211a00cc8d1860f00b20712001c883235600d484680332346183c02c81cd001a016c02f9049021e26ac4d689b1266a4cc448a80830006001407981ad00ba0be41d9921f2279017e441800d1e721cdc02e913d0be601cc36b9167051e)) (q (ReplayFast.packedGroup 6 0x1f0c2289107080a301a001c00d090612142408487014a19fc34e809716b2189436188c300060b0c3354097801a00dc3198096814b003401b80a516c1043608d84cd0042006404a40a58c76025e0b68b54810700dc2418083014a134427484e323b5020e00680370236133437486e10042006404a80970eba070c83781ad007f0d94815400d801a00dc0b784d7007e020c052848109061334388810d08be45aa041c11b099a008400c8095006e05bc26e803f001a046c26686e90dc2120409e8083024e117c8b74083801a00dc26686e90dc2049c041416f807e046c266848300420064240816f012a46442418481027a117c8b4416f890200fc24184cd001a00dc052810d22d2117c8c8403f807e00dc27184e909a2003408d84cd0906120408682c323b604e409e88170b8a00dc0b686891cda06fa086c6e90dc227aa01fc00d006e134427484e3099a1ba43708483007e043422f812722f5043622f9176807f00dc27184d10906467401b800d09d2134426686e90dc2120c09391a0801b00dc08d84cd0906008400c8481001a025409e803f021a1344231816e807f00dc08d80190042133404a803f03910436231810c807f003408d8483090204f422f803e8393120c2408758838b085410f8a6882df11948ab410d88ca4552041c4810106134426e91968107120c24091a109d24642006c0370106120c26884e309020034231919c8107120c240800d006e118c04140a58906120405291bd09de46e2052c4dd09ae470a041c48309021c4426b919080b72aa43ec4037899a1ba4370801900b6097412d8037143e1d7201bc08300b6006401086e90dc2120c24082c3006e02948e48285227d029600c80210902029402d86e10dd2120c16180370106134c8a582812351029600c805b00421b84374848109060b0c01b808323be0a148a1408380320084266811b012a120c2408083021a46ec8bc91df027a13948ec408380321b8402d825b0042046c26680950dd2120c240875d06c645e42dc80a480b7006401084cd0236025437486e10906120402d91bb0106477c3ae816f22f2204c09e81371012478483791d92036099435b853b170105be241805b21d2120c146919e8107120c02d90e9090246ec00c80210236133404a84e523b204f4148917880b7006401084cd02360254240805b010604360e2813d230a134c8b6408380b6006401084cd0236025437486e1090a12043ae81c902de133437086e90eba0064010811b012a1204086813d010616fc178900d22da07f48c341c9899a1b84374875d00b60064010811b012a0724086813d01062d1a0e4c11b099a1ba40108485090205be05281310ffe3c3a052d17f099e45b202dc4cd0dd21b8402d80a501060722052c48103f2440c14691a880b70ca4010811b099a121424080a5038a0434178805b03f2472490190250a7e492c584405b890612040b784d300b60b1c8e5416fa2060b1490140a582de133437080a5039312040e4416f890205bc0e4c1c9099e002c14691a483934364146919482df13340e48019004205bc08d41fd8a7e2c220e4c48103f20ca408d84cd0dd21b84010875d038a072408682f083f3134c14890d88393440c9019205058a1f3458c41c5838a470426991ea838b136426791c882df16e404a411b899a1ba437084830902046c0b781c50eba20540fc81fd051e07220fec11b0902120c0b781c5099a1b84374875d1022020c00c855904b907260e4816f090612047aa90e883f307240b78483090245b426a917883af05b40df41c98902120c0b781c5099a1b84374875d0902120c0b784df09d6046c0e2881522d20a6424b41c59c96137c27a84eb237905be08d81c5039220440b781d683d71a8c33541c9838a046c37080190392075c40388150ab23ed412e8f95051a3f0a0e4c4830902071408d86e1003205bc40388150ab209747ab8f59039213441468fae83930a347d8416f890612040b784d109ba3f420b6c8470391046e08d816c83af120c2408e94838b071424084831d363f8c26686e10dd21d720e6cb91171a23145ca41c98902121c78641c58dc21ba42668483038a1344274875d1fb107162408483099a1ba43708fcb1f9e13743ae8fd0837f2e245cc8633171906ee24184870a6d00263518008835b12045b08ab70c6e18ec5ac8b550e5e3c7a0b7cfcb09d23f620b6c483090205b47e78fd7099e3f720b6c483090205b426d84e7237505b62418481238213548ec414d890612043ad80910a2504e624284870d761af4335411b8236120c2408138829713b4583413982723f2c26b8fcc8273138c2688fd4823713ac08d412790221d72004c483090e0022092c0910a1d048e2d38a88823b26f42a0411b8906120427884df2371045e10e821718bd045636e86e50f21044e2149114821f398c775410b901607dc104410790aa3d02081c58b17bd03ce19b8ff281831d6c44a40ab915e1f245d740a58e6a052a04fc6c903c21d045e1409b96824bc45e1821b184d024e11287231786309c1138bd88107201c3ae407b825a4c0a036c9e91e06309c10a8bd880cb02f4504805f84360844690405d90e6189202dc05b09a6137480b405ba02a13a480d405991de445202ac4290401011639a87fb0eb9010e213836108e500e6218867f21c500d622992a4800f147c93f400580d6) (q (ReplayFast.packedGroup 6 0xc8e00185788623000c974430f800621020ccc00303310bee00186f6805b000c016407b85ce01ea164c6a309f10b161ae83208577011c03784fd099618b412784a8853300641a78ce0852f1ecc40e4295896a1052146c0a51aba085467041c784920b3a0dfc003018e0df2066c003019a292a093cdb9024d05be00187171049049e7158e310c6a3292091c5b30a2d04865ef81c71a65043667087731a8d029610b822319ad006610b821d1899003620c909880070034052801902de000c17d40dda1d62852041c9d3137500ae15983550645009e3b78db08033000c00683950149000e00c90c50005006600680a5073e0064001848509021a2c06e878f0ac9006601381bf153a000c00680a502461bbc37486e109061214379810d151219c4093831124da0064146812114ea161c73d86a5154623143ca8082804f003411080a480431a44383401980061f1c01580210032009c187428d88a20d4c518425b86c211d20dfd02d0005016e46a929c800706fc001805a844f23942ac41bf8dde1b840df868d0576003400180a522320c420e6ca3504fa0a5c8a741c5853e0a547ce414d947e0534146829104f244da0a6c14d04f6315208dc8ef0eb6223a001c1c50236000c00c802724821a3407185571e79071608d8127801a049a092c44b1319046e001903f027604f4370842b24821cc420481ef044e0a62055c0fd0641025e1a187f28007120c2408003012e049405580c18e6223948734097801a02941888097001a029488c8aa881573cd404bc0030dc200641fb809704b6002a04bc0970dde1b84060879107ee048c00c802711ca381408d80e7015647ec8fa90210f9e2e0c58c80bb15f102ae47286ef0dc203043c88e0507ee046c2408483012e144400680a501561f6c0e240ab824647dc05587c9163102ae00c802705920b1480f9181026e038a04bc00d014a0fdc06080970902120c28788f500161bbc37087910246121c4728ed11e7a1564281811b0cae22040e68625077218c48f691ef015647c208dc0190902009c70291ff01ce046c1e7902287f71dcc2fd43f78902120c287800d014a048c2c0933907ee030408643f78246120c97e84810a1e00340528091249a2aa21e7c2c916110ede0058ec31e35048e091800d014905b684b90ad05063e320a6d12104fe4572091c3b7024605345544123829a048c015816d079b28a475f414d8246053400143b9965e092458743b782460e7c0df82fa876b065410443a3a17e445c14290aa866b02440a34315948213ca093c39f0149048e1d181230ae2049a041c691044233ac546808285f7088c17d41238dde1ba419a87c30746000c0918529001a029424184810a1e0edc11182fb0906009c228842908da1f1c18a892b0d81048e00680a509061204091850f076a0ede04883950852441a1dac00d014a088c1108e7d1505048e2d9822102450ece2148e0887470034052800307460e7a086c10d153a164c5c14003800609d21d1c481090616cc287809100b7003402d439f842e08845344335801a025c052410d8b22043204bc097066a0e5610e8223156d0cd604b88db08a64634554431184420874531409782de088c04b82c305f70884541416f800609d4241848102dd0b0e22982c2838b085c57c4097915a1a9c0e282fb11b6025a186c8cf1c2d0b5e2708fcc8587236c8c640978442085c04b8a82841b1e1470241bf91d238143c38f350d1a10dc013920d0d8102960528b61037e2bcc1618a9705ae03841069240858702945b081bf15e6239423a836505850b5e05288e516c108c642488e50e050896427879c821312c481c8224814b029459a845d05f6171c08441338e9a1fca084c70d158d0296306838708ba029473a8a9705ae0064015802700421834920845d1cea2a5c06a871b20722c5405784370d1a04cc37786e1174a1e441a387731c0a22ac46188350211029692084370dde1b840158ac71d7e08c475692a1152e238481c80a485f31e1c6d842eb8f0a36c2163c68d086e38144e682c685bf10d43c388a485bb10d477842d984920cfc85642d7800605345b842c78f0e1b020ebc1d71e163f12161c0e11c0a2a5c37786e1223240e43c842bb8f223cf214cc02b003212042438197108e3c32140c8d5009109ce474825d8f0e376a0dfc8e504ba06fc024425da07e0ca412e8b25037e2cd4210813306ca0d8479a8a97162a2e0469780b30cf2454212ec8e508ea0d641ad80e1152d06fe47284250dc235e40df847508120d7c113c849124108963c88e04841b00640138f3511d2038c3c38e04840f1a2c2da4201937a15120fec84903f310c41d541d79e2213842769190839342ec85382831f3506fe1098a968377239407041ad8b5a15720b7c0910b66143a099cd7315e605640998b8d02ce2cd421888490756102439882fa827302440f741338902121c34285fe824f07c434692328237471c29f9022821b166c54440a581aa1e4204bca691d322a8a041d2950d710036001800d04e900de33e85a92555003633f8f4480130d4c92440038012000c041811b0dd21b8400683cf20b1003600180090106046c2418481058604e47a6810c801300dc0eb80030106046c2668021003200244778f4d012900260418019023613340048003004206ec3508877012a1bbc37484830042121409e81330b0e) (ReplayFast.packedGroup 6 0x82285c67b0a1513ee46884fa8c1b1a1475445f9889e279a083c431020d17d634488508bc71a6478a446d881611b22eec1ff1a290c262248308871b107c1c642a388460a8a2e7c41f1d2d121e73084868b6b1a545094189885e06222d7c2211e05093e2d6824f014207d40f984c5037e00b425192bc8af3147c2d6873a80b710ac229805a89cf211c4a8405b91aa139c02d457791a22732112c45311b60c920c3c187047a08921e3c24504820f5a1a5c329069615d421a8579078d15d621a8574878f090c12281091d790d2e194903f16060d2c1a68a6b162e41bc1118b1087470dd47794109880206e42bb810920061b4437586e3096a0a44756875d021211a4122823f01220f1c0e8c01700520742148c24107460a44897827f23150a4613c8291229d16ae80186d08b4b06e42d0d00303b515de0dc8469048208fc0a6888520060a540ed456f848208fc0b68279051e3e8214ac68d207215da0dcc8e50856090c12282950ade11a451d84530856042425a81b915f6085c77a8ba683731bc437584530f86090411f900303721e5488f915304f646d22b7c42b02122bd423486f10dd61b8c37a82170b5512d646185a1096a15bc5b1842b0212085c57a456f896a1a9c2b787270b4a10dc0ed45a5918612d435387270b4915be25a88c5118615bc2158109042e2bea25ac5a1118611a437886eb048209142d7900316ba10ac51d88ff16422d0c19b84b504c648ec2298ba70f861e54895835f1622132c38f8b308b5f230c23486f10dd61b8c37a85ab9dea241a2d0c8c30b4211742d5850503b516ae22e84010b4b04240ed41d1832e0742084c4690de21b8c08445a191863bd4234450394ca08bc2814469811e11a45329003042e2a4a234c08f153216842348503a0062a4a234c08f0b4a16ac047850508a229c42298a9f118a008452987950d32224c2818a7b08721a342e38a7706ea3b045358937150a164423445ab865240fa2d2c21d14bd16868018582811f023c80181050b05167e1ef83751d9915d63c38ea48a7709041218574811f400c0828025011e167c12ec8e91e6a10ac346825d0d81023e80185a10a0a088404744698a76293a047c10508a23ae437886eb08a61f0c37186f51642023c4838ba701da11a419e8795208d1686801859f84421ac22cecb510c762d222b7c59d0ade2d8a2cec8cb118a2d9a28ec51d16520f94593434b86960d0458144d1897613422c9c7f7101e0c822c1c5830446088453f458396ba087c5494119823233aa2bac4590ae915e661b8ea48aef1bc43718703086e238445584b10f2115d63d8831e8ae71a44459456f91922eaa101c68d040515b6122823f078d00ee120823f217e00ec8b3456b848208fc1958263049242522b4c98312da43f22b0c3750249157634c81248aa3090c122842b082a1974017853b8ede3cf20efc1df1f1507567ce8283215507260e481d5225a09f47dc44e1848208fc827904d050a416a1d1c241047e0e8a18dc88307ad077e143909483bb3eb413e912083a307bc80181dd03a22a920eec1d10635076e658870115dd058e463816283ab0a3c13c8fa883a719f427041d183a207540ee81df1f0907460e88fc303a63e1a0e8c1db03a2419a29cc56b1da90ec683786eb0dc6090400b823f076202443ae814d027a4c2c5b18b490e9a1a7401b931b169a12a45a8858d0916470a1d8c1ef0762005c014867b0d02065a29bc6eb0dc6090411f814d215a44843ae827d01223eb2290c85d09fd14761f083e9166d144e0db93948a23238c800450b8d3a16bc35f431b842e2b0a06fc017004a037c18d80e28a0b091412181f1086e1052281c1f1089e10a491d44ff86ea3ada27ec86d10ce0e5479344fb8ef213ec45f86570cc222a4202876c89f7100420588a90cb61db227cc8550ac1076635084bb03b10f4e11283d3030d13d62a186510bd113c62d682e283ff3fa470781ff044637f2277c32d258913ae33a848b0a9113a634d90f8874f16cc4f941ff91ca11d418c924109d210a42388409074e07fc74144e9885247f488c8d6708e2114423a84e91b8a3ba412490d31c0a490408a813704e200c2274c8c3085211c42748e0f20b21144461831906d6230c2748ef51c1d13a646187030d1a28549208221183640e46b383a51d063714124847502761adc00544e7833222f2270c69d0b521b1226fc87b10f20bea26dc4bb1e2d05be437883b09aa136a015c2b300560d5418e923902de0bb207fc2b3019203fc65744dd8916150226dc6a3117113663468e050e0612e447e44d58f761ed417d408f81c22a4a044c08f011200b2269c8a70cae197445e923b08191346643932e899f21dc0db862a899710c44248e6e897310d417e83f511521dfc17d41998e7a22a43b28198896f1d9439f82fa895f3ab4793840308024a5c45d87a90729018e2158062893b06bc0d981be89331a9429287b50b05004e026880b095a1c6445540038006004a0c4c0030311125e0018d9e873b000c1ce449180061ca2244c0030911073e00181ce890f000c6db4485800638f2241c0030f4d1206001875e88e7000c24e446f8006240a0b5c00302d511b6001894c881b000c206445f80061b321fbc0030c950f3e00187628773000c934439f800649e21cac003205d0df600188428317000c0c54353800642221a7c0030b9d)))) (q (q (ReplayFast.packedGroup 6 0x6fa001c00500050626002818883b7001424b41d5800a13220e9c005073907460028490839f001424441c9800a073a0dcc005090906460028482831f0014240418b800a11ca0b6c00508dd057e002840c829b001422f4149800a0fda095c005079d037e00283b8811f00141cf4067800a0e5202bc00506f90116002818a807700141a9402d800a0d3a014c00506450096002830e803f001417d4017805a00160a48029000a10c40224005802e00a42038401000a00940e881d3048208fc0a686eb0dc6090c122816d0a6e448404888110ff6456418f888322b60f5c00f84e309ae455415d9156803f2c741318b38802f001401281d103a6090411f814d002e007c01d8885008a05b4856912122c60bdc1e5809509e64554266915b00ce177c189899b25824d3c4419164808b00a4200802508ba074c120823f029a001412280de807700a4012842d007500a6002802911c211a2014c00511c2001401281d103a6090411f814d048a14dc801888507d20ea41118b30804b074c81f815f004a023c0e98241047e053400286eb0dc6090c00f8b29076222145ae8029012201143ae8b49100a20441778b030492002c2c58b4d0a3e3c3c095825c8053074c120823f00ae05b40e4923b0a3a0e4422a802903bd057e012856c82131d6c9c140258802074c2a8808f048208fc0a68005048a220c1eb81d3048208fc0a680050dd61b8c470875d0122009206fc31b0a39023e24a84ec805307440148b1a8077037c254402986560d2a002c1d3005200140e8803a800b001425a40298052001408484e4805300140dc8005011e29fc25a800503a61bac3718241047e0a443ae809103aa2f92012c1d302da183c28e4005804a074c2ba903f03b6400c5ae800500521674581824509962ca41248241047e42d484e909e80531b8c00b88471e563a72012c005011e074c2ba903f03b629fc581802501221d6c0c88ab316520924270816102be2d442098adc800b023c0e9903f03b629fc0128017005200140488191031e104c0ca4005a006074c2ba903f03b62d7458180250482091411f800509962ca4124822f06562c6c988851d0a061ad4863422f83a608fc01d86b52169076e80181d30aea1bc437586e30dea08fc0e8803b08c642b48ad86b5052a092448d41d1867e0d2a0c8c0170052091411f8a2903210096012814983a640fc80183c6804b074c2ba903f200600945818b11050608bc56640258482074c11f827917ca15d481f808f048a009453f8a9311922a7c29d81db099629c453d856b14ed009611f824103a609e45d08575048a132c1418025100e3c9c0e8402583a60a0c0128148850708fc12081d304f22e845f2903f1c0a201c0b683b70d6e118c5ae4025802e08fc12081d304f22e843ad86e30a0e4e0c2ba802501ce1a243c285bf21ed09e6801834b067e14140e98575207e0904122823f16ba132c5948249051e0a0c14282791f2d0a3e120823f1f120a7485082798eb616746a741d58482075413c828f1f550756120823f03a914160e985750f061414878834b1e56074c81f8241047e0cfc594858304923dfc1418ff68a0f074c2ba8017004a3cac20980e68a0b074c2ba8017004a43c479580e68a07090411f90d304f244f2279c1d3048208fc858912304f6455a0f1c44b25e504260e981090a09064621887830322078a276c08f14fd13960e9903f0b5512a6047850283b7115c0ed449583a640fa217c813101238121e3c4e516ea086c56143af885e12c214ac60f166107761558c9483b721c41e341d389da005c1d781d31ac20a5446186e30f0a12a428581dd06ca104c0ed43af83ba0ebc2d284ed06ca19021d7c4ed03a61b8c00b8f270959074e0ee84ed0b72074c79082951186074c27681dd1c0a0d8c00b802501ce190a0e9c29503ba074c2dc84b483a707742d081dd092a0ebc276836503a513b625a829483a7077406a82951186074a1d7c1dd026e1bc4120823f075e2eea24ac49503ba1bc437185070f210c56279831523f213b47f04641806e076a2d2c5ad01aa29ba272cb7516b9125634492ac852b12540dc864111c6077414a813709c90a5624a8641048208fc5dd81dd110a0a542d245a186be40e42d04031806244f4869827d1f91190624a81dd0c8204f409b86c703721392320c241047e190432290ab050e434a322c641048209f4149913c8c8308fc1208fab1f3a09ec7e4449583ba23843208643026e12547024643a482190632088e103ba0d940e9c1d303b5190601281dd06c6005c07385068b072c0c56e80bb1699141e1b288ed09cb49040ed4495848208fc4068809039b073451a90ab0516445a12ec507092a1a2c0ed40df885e05fc06f8cb483bb400c2c18469011e009412e8a65042e23b4549416d848208fc0b684e503b9188e1878622809f08f402786028c5b172c35084c300b9188e343818b244118869b08f128c3f239421581ce8c331a2445544f7a0f2487c45c40818e9a020427b456f9da63afa27ec685108e238479387810ef2229c44384030ea24bac17d40078b9a001a1ecc3d91095104e4238960863b10dc759402b88aa0d5492e845505660c74133843500560d4c0f98e92805710d422a82b308264a1c01544af919e13f442384ae890f115424344e5865215ba0a5c4e50295184e1f18eaa8c1f10c42b64021918a) (ReplayFast.packedGroup 6 0x44646b9845e895f400c24e8ac50d320f444498a1502b2117c79a81ba893b400c24e821b16bd127650a81591126400c34c8219152a4464768845fa00611e423f847d17160f5c22f423791c2023c439883e8107400c5c5868d08f211fc23e8721162628549208bd302b202bc5bf83d70bd21dcc041411d90160c7206ec07500b6037408e88cf072a08dc5c2411d81ba400c08e8ba9170a08dc5b4911904422a8211bd003175208dc5e98aa0823b400c08e849d096d047606e87031c0a1c4c0b79003023a2e5a24ec703095e381208ecb5716f644641108a8e81bb10dc801847908fe11f4294849d01ba0e5470287031d5a1dbc41a83d7096a12bc5cb8b87023a2e6a1cac8e5119e2da206ec49d200612e44678ba9175a2e7c2c880dd1726172c4239329046a2b2a06ec67108f211f41ca847908fe26ec4e980dc8973127421b90031c0a1c0c756876f106a12d425784b784462e5a25ac52907ae400c23c847f08fa2ea45c98bad023b179c2c8811d13a912be389816e893b14a4801847908fe11f46d8841312c2023c470876f00260f5c41a84b50bce27544de8541095e2e5c24e8ba8896b2e1c24e8b92895f16242c584af0a9e2e7a257c49d09822dca24ec7a9059101d68018af100ea07de1118ade80eb400c578807503ed093e07e824e879f1e4c07e857883ef12bc56f900315e207dc348889308fe11f4398845115aa262452c82210042299c01f8af683ef016c5768afd095e089456f405b80b6127456f81f7096a2bf41e781ab049a2b6a25ac05b093a1c9c56f449da006016c24e41f780b607dc56f84afa00612761118af083ef016c0fb44899da22b7a0fbd00315e201d63378ed115d1016e02d900303ee01d42578a95091243c41eb4489a0062dfc1c8868d200611e423e83d10b0a49345c58159096a02bc4ea8489137a16542a48ba30ede127225ad00308f211fc0ac81810bd22e2a257c05b03ee01d41108a87095e28540ac8181151643bc24444af886e1a342c88a9b04462a042c28273245a493447485c302b229b453c80af1c0a23fc539876f242229f203ac05b21e201d2248c9a3136e1522241c1af036603321ebd003092e2e2c33a8b7e80eb016c0fb848307ae125c23c847f248228540098159063e17a403a89ce890712440fb805b07ae125c0e1847908fa120c9208a15002602bc18f8075136e150c2a485910ede0e7c24ec8e91c0901d634b847f08f611f44eb89a300ea1852248c1f700b60f5c24884978cde19c45bb449180b607dc1eb81c30922273c23c847f142a05642f483c784460f1a248c69708fe11ec23e89d7134618549208a15063e004c03ac47908f601d21ebc697200611e423f847b08fa2e2c5bf9241142a004c33a831f02b217a44e789d71346185403acf3f041601d475841f797a6016c80181f71186083424b868f07ae12441108a808923230c10684370392232c464854f17590f5e461820d1c0a11e41e88a15248216f40ac855b07ae12a45c788c505862e4a1ebc6b71e8507de02d81f71e6a0f441eb868f093a224c50a8159092212a623c847f08fa19bc22f449d9e6a0f5c1108727154112461108a8a87af400c0dd8a9483ef400c0fb8a950723087c5af41f780b6070c1118a81078e19bc0fb8b6907220bac5b243918d1e166c35c849113f107de337868f086e11e423f857716ca166c35c89fb119e24b41eb870280b7400c0fb8ac5154e016c337867115822af47688ab517a612a202dc49d1596400c562868d0d4a016c1c8449da0062b143478893093a23941c844a9846e298224ec43708f211fc23e87031d5a20d456085db0bcd0e461118ab483ef08741c890031716400c10d8ed116bd020e0418548802710dc3468013040601440fb84ad0e2a0c7224ac15904050e5687785428723086c34b839513b224b424a8390892f038454a4391a00611e410e8ba915e22d7c50a88d502b21c0c41a8390892b067c80183cf043a086433a8af1152a2f4c5bf448988f211fc23e8488892311fc23e88930d2a268a1e7c8930d2a0f3a244c675090b150c04185e889072ddc1e88abc879f11fc23d83ce8903236446985bc88e7147c24985cb03ea07cc23981b5098a40f2239c0df002e128c2ff4149903a20ec0a4446f91ba4752234c6991345117e2ed85e8881b490476983cc82a705bc147866b0baa054c50a43f7912611fc23e8695144a19521ebc8350bcd0f3e1a589d90c290f2e42b8278878f2ad45a990f115bd0ee625d93770af90ede437932e87632b947018ae8873f2e3c0c08af6873b02440a0439588fe11ec0cf8614872317b432485f086fb10c44248a0086af46b47f38287229d07e61bd81f886a70acc1ab8e86869f1e1c4688e04800b18b4350868703e2172c31284c5092614942938004869711f423f898686471fc45168cea863f05cc0664103820609d218dc41b1e6d0c4e21b8e0c861f1dbc4618e0485f71e1c40e42f785ee3f0c13e90c685ef09ec1438f9485df427c14991348577102491e429da0722f4c08a8e04852b2afc18e42918eaa09d2147c713050b1d9c00f4005800a188a141c0050c3d09e600284fc84bb0014257405b800a016a127c005049d02260028088848b001424e4243800a12da120c00509a908fe00284de833300140cc422f800a12e20efc00509b105be002816e819b001406641bf800a)) (q (ReplayFast.packedGroup 6 0x8bc17e84b5832221b47984395919e0e52257c4371b463aec0ca44a98f1a1dfc00f449d9196232472e44978e8a21f224ac8ef2319124641a85ee891310cc4fb447f918611f63ca81e288f310a402c446988d211e214fcd1107c234020adc29f1cd501560be80d900a9000e001815a88f7000c48244798006276a239c0030db511a600189008873149c5b643c788360bd2108c211184a088c8018c4084230f1c10890071882085c8318bd6842308445f443f78ede27ba108c42b04220f1c19488e50e6223fc393843908a2305c6228bf9200e224c1558c41042e2f5c2e392411c0a3024057876f1e090f66340907e84230f1c5e0821b042208746128bd71882247c5068429015e0564475831917d2310c3b788eb078e0ca401c88ff181227bc60b43d78f26121a1e3d003188240fc1118c24876f1a34139418b8d4a062a1d8c8cf07ea062e45e886703150e562a7822e809f095c4f6804e8707092485f411d848e1eda001c003042e04720a1c38302850e461bf85591092019c1a5c87311150b9e424888a85b727142ac84311092196432b87810ef2134c0af8409106622e43d48066850b09e43c08779046b21cc434801e846716b49ba418182b2183208ed003030204745af41f7815e36920c0c003200606041098a95007e079e47280488303400c001842504262a54398903f1092089c204835f1a71047610a800281bb234416d89d080b71e3445540278d0611ca001c00320062bc401382eb17a62a5407088e50721009e801800300b62e2c578847908fe11ec23e8b7f07ae004c0c08b970d2e009c5d48da3119e0b0c59987031c0a03745af883b108a268c79f8243251e2d141ef8f28804f400c001805b1716009c0c08b970c6a2b1434b83d716fe2bc423f847d112604744c480dd14b2230c47088e519d6198c32a8ba316be1e5442b8b45043e2c8c9208a15152a493c18f418180b60f5c001900315e21a340f8847f08fa060446188e1119e23945d18ba916be224c34c89890696296449d86a11a1633ac3318b230f26215c0f380eb03ee14e42c0821b043e13149208a15158a0c7c54a41f78d42400c0018af10c5218ac16a85d3098a033473d41e78d42400c0018af10bc6086c10f819b248228545628a950c520ff418f405d8d42130c02e862b18662b820c0c05b07ae000c8018b7f17162bc406e811d02a62ea208ec47f08fa224c23440dd9c0a1dbc381883508f211fc23e89b7139e15242f780af0929016e80180031da22d7c02d821b1589016e001900321e22bc201ac5a70fc1000e01386ab0005002691a859e8007009c35a822101ba000c57e86a5004e088c56f8453044a236c01a92a715da062c31883d915d1000e06e8a6700b60374013800915da18dc57180910c622ba43488893023a2bdc23f847d089a0fdc4c3822315b6294c56f81ed11661c1c00181af0f262b541ac848680131a4444980dd023a2bdc23c847f08fa11344c389a314a626dc459870715aa0f3c57285910a86150411180af0ede1dcc56f8009159d047606e822114ce00fc0fb405b81ba009c553863f0c7a18e45718ae915da172c02d83b715f9016e06e8aa703020374533811d0d22224c013863d15d218e457685cb0c7e2b8c23f847d0d4212ec2d9932f207a215c43b819b15b6111c02d8a5314aa25ec27f8ad9109e0ec43388986830303741198aa6823b0374013863d15d2232424440dd84420e54142802701ba0b9c08e81e70d22224c23f847d248240e45e980af092e08d455e8aab0302238456487730b221d3a173ca8b0c7a29820f3cb530c7a2ad208ed039248202bc50a8159086e1a3479e823111ca1dbc50888ff023a18f45958b3d1616484458f411d955a2abc55892111555037614280270446285492082e703ce037418f88e5010a426c08e42e7844610dc3469241078e2a0479e903f046e239417391fc878f490450a831f010a2f8a1cac285004e0f1c5c9863b0c622dcc5cf84bb023a088c1ca43c7850a054a0efc8cf0592381439f8437119e0b240e4808f0eca077a08ece0508f211ec920880b078d014621b80510c0a047410143c78d6a46fa1dcc1b524820e7e06580db002d03360669240833322dc0cc41538d4a1a340f888cf0e0638142a7883b108a054a142c5d71da208741e34005886e4a8434381f10b9600143168493252221a4142404d809a4bda0f3ca8f0c622a2a06ecb570c622d4a041c17f047632d406681b500eb02140f3405b916222cc42b87930771009e02d80dd004e01d40418691112628540ac821d09523b445604181a48202bc23c847f08fa38143b784908107009c111808280a301443cd90430639020e02d8027043a2ad202dc075142a01d402d80830302230c06e8027118a127406e8893004e1a440ac8075118a08dc254839e893b2d5c5cd868d086e285492085c71bb611d447f82f902b202bc596876f06522cfc4f78b0c8303020c06e80270d22224c03a805b03022854878815909522e1a0c0ca1503020564348889308fe11f4226822109522a2c5a991192482125c18f898714a627ec45986b90f26117e2c48b6e8107088c013c0dd00ea400c24e8ac508be2d7c013821f1529009e801847908fe11f450a924121e2020c5e98159015e2e2c5d18b7f07ae17a44ea89bd004e152222fd00300ea037424e8ac511260f4434c84af152a) (q (ReplayFast.packedGroup 6 0x23843d6875104d20c8440f812f045915be07a80f9002d15ae1ae808f11c214e63d687510b72207a268c5b309a1143607e854889c30aa49214399a212011a1c2c5b91a5908e64b7925306860e341cc402b81fa00aa020c145028e010407340478472089402343658ee60ade2c8829912be43fa058c44304c602c2023c239043a011c10b8384808f08e4023821d042e0adc62743118d4e4bfc27042998ce226fc4c791b0808f011c15b8238808f011c11c821d0aae0a644628116853308742ab81e108561a9c10b8c5f0b22342c3ca8a57121614e414c835f11ca23fc6298555066e1fd2023c239008e0c4447482a48623087410b8c4e85f716e400540478d4e011c1e083b1013d011e11c88ef0a1a011c17d82750b16087415b836511de10ac76d86a705320cac18886b50ad615b610b8c508ad7092485a455b84422eca188c32b0621155e10b8c608aa30cc44f745218b72063c40e4385856e316217dc3650b720b7c1fa838505f51436424837f044e40ac033880910e6222227cc44b11263c1a260c5b31cd10d463c98548862316e48c142f3881234e2178c83b003d0ade47282a484ab00ec25482f305e20adc1888255003d011e2d8804681930c4406440818b32020219cc351020a0ce2121c6ed0485012e02584c088b3233c22c416b8f4a05aa1c8c8e10721077619881dc877306c41dc43fb888e0fea24fc6811e890d4e50f835287b723441ed42db919e0b6a0a1c86b028512362128cd881e7112c07943fb834214821e6c413079905be467816e8473088c1fd404789761d6c286848d047212b438a8047140a23844518821134e13e21fdc0bd0a4a0fec10e848f993e1644653448d8b961a8425d85b10eb64cbc763850d093e08d40c7921482df21140b74469891e123423442fb91c20bea2a4c5b31395150e46782c88a830cb463645398ee614e2142c2851e4d0fee11183fa8a4b238415244ef883613ba1fdc21d017a2d0464f8c750d26149481c82a518c6233c4708ca907f6329a292c8c3054b1a84002868d142a474c70287031d06065498487131076174c16b8525051e08d4152453b9d063b4c0ca40a1814221cc268453986621fba213ce25118a389a1a8c3511b560d246a64351867a0cbc6b8433986a20ce41a28d5484874c3412143618ade4902021c04308160d842138eb48a0b3a442aa40a18976028425d86a1139613e464385048a0f07147f343b58c56189499985cb0769124e3428492804f1a8401344f9897624aa279c04711210bde45284f31115011e28680470a2909f617b8fc104fa44ca17bc2931eb50bbe28382f705dd0d5e33384f8808f011c78c415b86ae056c7e4828b227909ee8d2827b228d14de0da8a508a3b07cc4a3450ba0864ab2283c2f71f4914163b587c280e34c1c03884ec8193005c064927688730ad421c44f98ba220c4426801e89c721242ac885309c6222a1d5c68509f108e628680470a2903a61bd887708aa08e435683ab1ce603a2281c4a90ab1076e34481da85cb172c3428435108e183495082e5131513fe339866f1a39136634285250a4e009406f860085af07cc5be405b886a211402d42098866005c064817d041108be346887309b208ba0bcc179090d018632c806082b7056c1ab414b9862052c16b91b889fb11042258d9c876b19642e983b489f7130c4a944d990d221fc26c44f390d212a2271c77f04691366254831c89a72b8478b4239836e08e206cc1b509c5032606480d889930e0475e43c18d4e134c036822107820894353806d042e2f74462902d17b50f0635384d300da089435384d300da1f1c269821704421a9c03683c1179a0b8673f8849044e40fc1708ed68783085c269822117962f74353809f00da40b45ed8d0b25f2085c5e58bdd089a3a442648bcf04160f841ba82630781134e26c84d30f8e2d0226cc4d30f8e10cc102893704420be424482231852308c6108591142a490400981730192137c35384d904e913b6262862a89b3171426c44e58b164a8a271c1b1002d138610e8bc489a742a426944d98c762bfa269cb4109b2088c17c8b4104421224219820509a6307c50a924102e6032426fc01701122f8a26cc489142a49040b980c9002e06d40efc86f03be18aa26ac1b51d4d134e5f98c2b1852308c34888c50042165c94a92a289932f2c5e78bdd17b6098c19b87951e020082174c68d05fa1324926922d09a6376c174842b11fe474c81f87310632114426a8f35011e203c3fc8809062639c41378b4f09af02545dd44d585fa134c81f8319085647f2269c8e505f9132634682fd09923cd413983b089930bf41188ed11d7e1a3479e924d09923b4c2ab88e50422088499280e0899342a417e416b8d1a05aa0d2ccc90c7a395a0a8c02302a20692260cb4b05d20c7217ed00305f912e647382c6896f0e2c751877d025512d62de86c6893b10d4756449189220c721a9c8e1086a1e1c1a982de87b71ebc4e893230a9e13ec200886702be019c1ed445987ea057a206c1590b3d0ec6209840c870b20ec0c742fd84220bf410f8e3081b3036400b42fd8442084214ac49d1c66231471a42038e92221414a41918d4a0ec20b5c2fd08b210dc0f88da3119e12d43818e051076211408a819102d64a3c1d083851da6080a25ac437119e1c0c74f81c9107612d20a9c4371d76054a17ec8cf07ea) (ReplayFast.packedGroup 6 0xda41a688c70d320854033841d19e60a34086879507ba0aac38485891576078a033c699118e11049208a150b8e05cc06680af02b205440428419072a3a24033833b06ea26444c9921d12de342c1cb82491aa5119610a8d131a0635041ba83df1de5118e0db81ec82a3357c0a88d9680cf35946d080671b850bde1bf843509f609542548ea70cb23b7a0c0c1811c550bc621a82f683fb27fc06c84fa83170ad406c400385e2000c0c88e38800738e45058e39061a37ec23188c31b5238dc6b7877316b6054c69083830cf2108c87f895712be24e448681fb02b205bc4668e3114ba261407880ef00063734424855903fa0eb420487170315118e1868dfb1ade38dc6d483310d4a0da413188cf09ee44ba22cc43f042a003468144578276002a1f3c3e51a250cee18d84670676354a178c2f1032240e41a5c2151a910bde1a582f6878f024491343bb82b207f20c8c8cf03210ec62d9854485e30bc472f8153073b08546a342f185e2012c10a8a0b1a9236243469241142a48b41a38773015e056418f8df1010a27bc7088395890607b2178c21500960bc46a48dbf1b12490450a90f100261dcc057831f1cb632ac042895f131e05c472683898b6602b20b8c58d02e10bc61868153051a33cc68983470d4a0bc4461846306d213dc4a741cf839e3aec1c7840109662602178c28d068e233c1b488f883071dbc41a8cab21ea167a0bac1750306005a164c5b307390ad615a908482df0c9443782c902de100444384b3114906461fa84350a9e06441ca8409071211dc17888a4871319643bf84a9113a116441943839ade02ec69042819b9a0aa413fc4310af9012e025900702f109de0d58c5280df17dc49590a51e3a01bc0a0417982f2012a0e3c6ed0ba905e65158fe904ed05463b9841b0e1101de03b8541194d01de19d833118c5019e3b983888097012c033809f0b4201da033c04b007e01da025c077009605e417c809280973294025846508c6230c635807700ca490450a8e050e0602bc0ac876f14523224033897312ba071a033cc89106a0f1c635404b80ee012c1d880928097012c033807706ba14e4032406791c201da025cca518d631f4196807711c2019c0258f2504fe019422d84371c0a28541e6877902a109fe63585bd00ca322421b8ee90705012e03b804b00c9019e033806480ef01dc1408077218a01dc13f828183762f0a13fc077221231ac6658c7d06620aac65d877300ee09fc62e8423017643fc4ab921d12c611241408ccd11261e5434c8d0b0d9e0c1445a88c304c2215c1dd80490bf2325a13fcc6b18fa01dc1408ccd0d3201dc13f88c30462012213fd241015e112c665879506620aac65d87730e0e294c52b925312d2242c167830504fe1faa140c48d050101de257807702f340e403240779996115c28e8ccd194a32ec635877325e22f0c07e80650882231c21b924123a61a3450a80af02b205e464b861f09d606241f3831b1322487467586550f26331419083fd0d42131403b862689d749040578a150d1a474c34c8ca50ee611044638c8907be0dd418d8ef31322264c662921d13721a8400290d7197e3afc984885705ae1a7c28c84eb0b45187e64b80af194a1104463834702760f9c4f7831b191226440c4921d19d619543c98b6f198905e634c81f10882231c311861f12ae494c90e899319d600343c981791911188e22088c70c3e255c929921d1326435c0068857191202642be461f868e39e470082a90afa322228eca0b08ad12be9788bc288af31f46528c6b0836332c65d877300ca115c66688c70c3d115e6358ca5199632ec3b98c7d0836368c21b924123a628544678e050e06322405784af02b205a441a90ff0a3a256c22b89710b3e325a30fc69921de1c2230ac47b10b62164239460f9bea3a0a302c43511561d4c74344c98566115426441cd8caa06840e64601982a02cc6b145ff8ab221242188a1f05e639fa2f8cbdd118a2f6a2f6c429142117a66a288c51a85177e1958cfc8bb7494451e45c587d641422dec43110921564113c37b1a710376179822680cf10dc34688d10f5e03742dc88a9264620a403387370e86207c2c0812d825a490219cc33917f916c698f800a8b570ae42be4189a482030c0c4446da5420454948846c8b4f4c2405f819483f321240fc45a1876e0ec20e6c85d216501ee2c988011c09012e2dc88e1011e28a46d8924123a6012c3a887ab00f604dc63381cc8b3b16e4470808f0ea21eac40f459b8ff2200c702454581f6166a1b0c7810ef204aa023c04706c208741118c9e8a77106c20c8d5a8a4b165c70944c191ca3a0a247c59918510e661cc88cb118a32a21cccccf1192329a023c21d008e088c29283991186123c65388c5248e32a2247c8c3008e283c51d853b03c10e660238e070a4a088c10e804706c22d0405e848f1952329c81c868d23a628549208c63015e030c3b980fd000a004c65085451e4613042d984bb2612143c043818886c3011c228839907820d840f045458d2619c435c829913f629644dc8ceb0a8a1e4c245850d04e9149602385c30a4a02f22cdc087028d08b63c9822c8a7710dc346924123a62854756853a8b3323244658c4a8b072f844648bee86c33b4473f83608afb115496b4575979e02dc66a45398a72023a1c2c7b3045b0d7407e8384825f10dc346835d011e))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc3e787d701fa34b419085b326c23864573848b114e45bc440917280771274715844d0d3200ac6fd8355056640e4690843500ce38c4271810f14a622d442b80fd0246033c06280d90e72033c01d819700e9048e1aa82b324720bb4185813e80cf1a640d58ee1148e2954075890900cd03c634c802b1bf60d54078879301fa34b419085b30246386471881ab10ba19540778a5507a624244ce8e2a81e300ac1aa82b32072348421a8ceb14a603c47188165021e38ac342860d0c0a0b940bb818520be0bb406284de82cb0d5421a884906fe08ec1288165247207f42544165818a00ec06c815d810a07b2087c96f126237ec6e68e8908420dd43de8167146503c66758a55121237ec34c81ab148e03ac0338e2b01de0f1c1e940ef9bf63734066ce890745019e42e85c90c2e18cc0838e18807b38dc6d483370f2a00bc81c8d21007a230c24e8e2b00ce37ec13180cd1c62138c6e68e8908420dd40b380ef073620d417840ef861225b2066c699089606ac42e8ee1186a295c1fc8a4880cf127471586991b521e5422590391a4219e421a88931d2238c42e480f1019a019c3b78559114a373441a842101de07ec49789331346274c29885ee81df19e429f853510c1033624e8e2b01e219e421a889310ae21d443588b50a0612a45298dcd114a24c449689870f7a20d485e4067a072348424e8e2b01e21a6419b8795112603bc0338931019a1ef411c4067927628bc03387ec81e305640b381f91b9903be3a4888e819b19e449689870a663a3c2f7403d8d3238dc6d483370f2a112c01790391a4219e421a8b5b1a16294c52b893112d203346fd826305620c1c18280eb01e203bc1f983f9007a1dbc3b892a11c56043c0fd820b02ca057430a8dbc821f0cdc3ca80af0a7a0b24191874d1c3100f671b8da9066e1e542258d0b14ae25a46fd8263060a0fe418380eb0d3222b407981190b1216343a487971c32024416481470142145c01e8e3105121fa2066cda91a1629644a08699066e1e5421a806701e60c8c3b787490e9a4a8470c80910b66145428b86cb03962eea033c5890b1a386404881ed033606cc0d785e300762fd2017c0cd1c6e35bc1a18773089a1a6408788c3040634841c18679005e37ec0338a5312f2094c3c988af01fa06042658e830812103c60941819bf63734744837503020f140d58e3080cf108c1a1806684a722d477088571c62060411cc2e71b9906064f78167030100be21186791c6e1dcc017895f121a07ec0ac81f91b9a280c71588471d460e3c1c5860303de21d42848110840705441018dfa821f38dc6b783430ee6043c6fd82031a420e0c33c842304721e4c1298e310caa294c033c93124a607ec70082cf02b23734123806684a719e42868e190b1a1d343f98a2f126226e40fd8171030108e621186790d3211341a1877319d6293c529858d126238640fd809102b207ba101d241142a171c057815910c5043e6b7877302a234841c18679084600bc4ab895f243a243433181fb10ae05640fc8dcd140638ac42381ef0c061bf4446402f805e0d0c700828105a103364568d6f06d238dc6d487950556112c1a1877311261a6406688c3021e34841c18679084643fc367895712be0dcc90e890d099622d40fd8dcd10ae059c7518e2a821f0da471b8d6f068649042e38e05053a4c7c6e69313049242e2066c2ab0f2a0d0c3b980f303c616242c680eb066a3862006c0030096003481c839d001a03340879039042a00ac1f3410fa072085401588c7069a344c0868d4106aa03f408781338f26048c190410d9de60fc40864123a6c22b84350862109a5043e1a68355118e10d42208ceb14b6243c23383f108b23bcc6a0916104760dfc3df82f7036a0952083c5b3066903360069039019a0d3446388930d32085467983e507d21e546858d131a06294c52b8e911092041c1bd890b1a82094469d8253095a19d42e48987021e1d243a682750122048a087c3230a5a1faa066d039069a231c22088930d32085467987951a16294c52b8a5b125a25a4485890f08b2119c42483f304a20c141318d131d2207e4083837b1a82056469d82530cea17242568987019a14d42968531201e464c09d9154819b1e5407987eb0b1a1874145827501223d8a006c441001a03341ce410d8882265a066cd87067e106c9208a150b8e02bc0ac8def1dba05441f48e0f13de0dd43b783971c0a25bc4618f0880cf21241d6400d80ce003410a810d005e03341f483e51a06344c218884906f615f44908bed1245033610a841d069a231c220889308ce26444c98995243a25544858ceb0cc61e4c42b80991a2619546a0850d1a5216340994099a4a6338406682a9081e101404c823922ce457c68188971a71033622a80fd005e0c9c13080cd04fe340a066c2491c020a84057874d059234a2006c067118e11049208a1521e2171c0098173019a02bc04280f902a23a2419d847701f2051c2c4834d0762231c220810f1b02357c6ba800d0e9a122c4ca917522de242c101410f8d32231c22087730636293c4ca879312160c843f9936104ea1d240874477815e0ca409d88c708ee357c1ba8ef31b0a131429b4477918e11043b9831b1322264c90e925319d61954167879316de09246f5433b9aca0cec354831a867735946e187731c01054650a8173019a02141ca924080cf) (ReplayFast.packedGroup 6 0x24c4496894114ae1ef42f188b5015e184454892ac822b070c00185ad01d6045412284f1255a050408e8252822b082c6b78dcd03da022c1b482571df1021e00281c304a9015e6b783830d9d001604c8ca51ade017c3468437248212c47118773040638e434c80571bf600140c681891dbe38ac00981151d06230c0b48195118602bc0ce879319d6294c4dc81711c32021c1d3419d898a1a8407c83fd16de189c09d8e64832b38e434c87731b524c4c22f85fa82d338ac6528e31024e17240e64005994a37ec0ce8e390d3210dc2588dcd02d238c40028ca5086e37340b48e311c460f8c50a91d31c56004c0ca93090ba61a8431384bb185a422a0b4c85d07f6184c4be88c313ba3ab451e8e2a82870cc463b40578132329402f843709621a340f8816908aa050c1bd8edf26ae04543c880570e2e0ea20a1c16908aa0264652805f028621dc8e98a15000a169a0a1c099194a017c0fe8dcd02d2080c71c8d6f086e12c471187732482030c05791d3142a1a34718819f048e011475688c31c02255c90e8ceb0f2603f4133845507fa0c9c0a1846c848f37349848127049241ea0b4c099040638e434c8d6f194a017c21b84b11c461dcc92080af0d1a07c46d482811b9a0dec76f8169082a0cc44248e831dae230c1238d0b12b20b3a140ce390ee6490405784370d1a329420f90ff0e12256c46189d31d5a229c1528e2b106a38c433a885e840702641018ca484ff36fc1318e1084d7212404c80031b5234843448423138a3a0c73b8e3911860dcc2ae4265838608cc0014251a2ba2514856424f8d121302116c24f1c61026604c822d1ca62f4c1ce40998132094422e828c804b16b4012423d8cd617440dc40998132094411e42538116410a121c6fb18ae159208ec0910b760502086c51f048503a613285630946148c00b409988ba000c1a38251083a10fc135811d042a01946a488c70d3202640868a5b121e119c22c84310756212407483e6821b231c1e788b28133094410a8d49118e1a241a38d4101323a1468983e5021902664638465042a340c34c88c711261174032843f0d120d1c2d6845907d209244c88993132a48744aa88b311621e4c42b80990ede1f2c2d882e284870b5c11fc6a10b5a15e498e8243098a094a08ec26b08ba000c344834704a2107410a8d4919e6231c34c82ab0e0e04945298a5b06e6494c487845908623b7c424876f023a0ea20f5ce9f096d023635186890a3e16b49ba931d05ae126426281bf0ac6157c120823f0ba202340f54199930a481c98c40258bea1a94344937509321eec0cc8241004a104400342338d4a03f4119426d82ee037c0df911084d7117412ac1d30005094e0df82e284a3086c21b845d0962000a0edc78b03b508ce3e08232847b117402f42398b1a1372116c45d0a52086c001420382a6017a0fec4371dd101ee47083f505be20ec290403b8006012c01d807b042a060c470860f1a0501ee10a804b000600ec0c1807b19c1060e346843724324904047831f0f5a03e40fe407b842a0e1c03d803b00063a240258203070e0d740c18249067e08b4142823d01fa08e211ecd3b011602442b384a71a52122c8574239827e051c98f85c11f1642d469482bd0c1508b66898d4110ba06ac4cc897b14aa08b477042038f4a362470883df03060d2a0fec26b0589060e1c3835d086e3ba416c407b800600ec1ae804b00f6238401e8067042a060a0fdc5b9052d060e6708d3b1a06092419f83e9215a252411e89ed20ca45542f2916280f70d7434684372432490418f808501f2099c0a3807b058900ee001804b0076060c08741e59406059c49989711b1d043e6d0810f03af354c3468437243249042e38db102b202bc6cb876f11e5060e025802f021f0854679403b8096000c01d810f042a075c1ed81830246340c21888e110920e441318ead19b6350469d8d29094a217424583e52332487c89841d79a26171c6e141839be2171c1a5410f8096000c0878123051906061ba8893149a0ffc457897b0785043e01d804b00060f6c10a810e81e310641c3868d086e4864920896102b202bc41a8e8901e20bd2087c10f070e116c0b281f10d1a10dc90c92411b6225840b981690fa5059644982ab065a1064689837507be41b2091c5b90d1a10dc90c9241011e131c18f410f88323524708868d086e486492083df02b202bc078859f106a2582078c2ab065a25cc4b7895d13260b4418784ee8077085401d407591c200f201dc04b00060f6c01d804b005e340c033c8e10b7900ee01d802f19c100ee0178e9111c200f41f4803a807b3c9c1b08ea280770e1c1968d4911c23504124869911260aac20c843d1a7619d42e480670b72002c01d82cb1ff2255c4d1852d0a56432c40590c0807700ec01e4067929208f42b38edb13da25140f284030802336c69381d71a5100f6005853d219500ee3b78c57059a152c005895d0a5e0fba017c68d086e4864920831f0906238470287810ef2023c095826c8007000c7118e53009610fc0178e55118e048450a90390b8e05646be8ddf0a760d1c0a88e0b07be0dd4233899312de363a017c1911416000c6be8e23009636d41868e0b119e04849208a150b8e381438180af02b2060c6ef400d81f6005a001c0030096003471b802f086a00f41598355005603c4461849d07ea38ac5ce803b0f26)) (q (ReplayFast.packedGroup 6 0x27e490e86551c12362a014c19f044636341108bf1007e067c1118d8d04422fc410b8ce7033a0374069802900aa062c0f640dd833e067410b8ce7044636341108bf108520f444728e09207e07f406e419f833a067c0d3c2e1010d068e7688cee83430a44446419b8336136a0cfc223042e171c674419d833a0874638419d833a087410b8231189d067610e822318e9065e1d78064832b10c44e64189843a322a0bcc8c51a0d056e018894502b505de19b874d0fe105c62258d2319ae346c0b3c8c502930cc40a441658c6218dc70a407798c6112c65380770291057e32a8c8e82af18e43188cc282931a443ca8773196504fe10e8398823316441ee410f90ba19544fa857e82130afc8c78c5706dd03c62e0851681af170428a40d1848a04640df40bf8b7e18ba03dc251215a1d242b3891d0c3501e685f89450ace24748c58ee51609017e0d5893d130900560d780be801b16b4842800d0281004600a80110381001646b849902be4c8a001c00500060d7c23a88e5000500be2d980a08007000c017805e80070014001806f86c61e1c03d4003800a00ec00290c5000500ee06b878f00f100be81c8005800a00bc510802f000a23842ff803b038600140178a2900c900ee002802f11c248345148121000a00bc51480d100ce238490680f1088e212466d83911d0610c4756803b1c6238ac70c8699035621742e486330c2e277c4a185b9041e03ac03740f19bf600ec70540d1800a00bc06882db1452092a068c02f000a0b6c72a88e1241a00ec71c40ab8b82051a04cc3a1062d00f61ae87b3015500be002803f005e00f4175828c807b0264002803f005e35bc0e1803b1af900be002802f00ae00f205cd2230161015e3c288e10d12228c41d8f2b1d3e16fc6d290f7031e03440848818807b0264002803f1b9a070c01d8dde805f00bc002809904f23c9c3b78f2b04ba05244708ead080a100401e828521e200fc0788e231c6237ec1ba80571b520d7474480b90f26230202bc375089a224c20f82ab09f216d402b893b05fe2612078c09902e20012017c41f000a238401f8167112600bc34482eb0f0a03e4451883501e213f4744810f1bf636a41ba82ab0ad1043e10a816519e503c60178689000a23843c288a31076273420282eb01f23a7c2df8167112600fc09f810f1c5634846d48677089a0aac124832b01e207dc151410f8b7e04fc12483e901e3434c0c792d502560ef2017c41f000a00fc01780f11c56388c6fd8375021e348474481e4821f0264002803f1bf6060c0ab810e81e300bc04c8005007e070c01d8e0b02420264002803f030603c40eb402f883e00144708099007e00bc0bb8e2b1c4634841c18a03126a257412485df1b520d7422a81790ede07ea0bcc41f09c20b4a0bbc099000a00bc0b8c03f038600ec0904167800a00fc0b382eb1d420d2c71c4167800a0f6c0a44157800a36c450a92410ede0564057921082930264002803f038638e401d8e54827f1bec3034119870205dc0ab410f800a043c6d44099813200fc00241158d2a0fec42e81a10bb5026603280050ad6026207cc8e106ba1a243c285bf1d3e05244514099813235bc6e682491b520cac65283eb0556001420f8db112c2104c3b788351c560b340b0910e8133019400282eb043605e2002c0f9000a02640438e3681f3001404c81e71c6d03be98f8567027d03a628f81ac81bb2f4c50a924100261c0c14e831f027604dc422827117761d7484d850e80f31a24278400580f20014043c42b1cfe212406e407f8686293a03cc1e7000b021c03f80050386000c34480991dbe289c03c879301fa16b42c088491d0a39dc9b082ba80f31e2c3be876f046638e434c844d0d1235bc1a18119149e1d243a685891c32024428a88491d0a22340f681ef046a01e46324087813200140e1800317a601fc1358d6e80ff021c04c8dcd000a070c00186891ade045471c80e900fe1e4c07e851f0b5a15e471880ef04921f542d8817080ff37346fd837517a634846b78e8900fe38ac11680b9889a06ac42e92fb1dc101fe124834306ea1a64226889308462d6c0b3839712da25cc4ba8939243a260c4aa890b121a22d415782ad0f7a216c42c80af01720b0403f80eb041e069c0d183bf08f60a843a5847280ff047470c874d054e1fb403f8589028103a66e686891ade0924074879301fa147c2d6857902e2091498f800103d903a66b783431c721a642268689031207ac4618ceb14b2250407480eb01ea03e410780df0f4503a66758a571216065412281b3035e047470c874d06461fac2c4876f01d106560f481ed02ee06140428017057209b20c4c45517a60624718846108c6047c1c0808b032d06265e98d211c5638e46e686891ade182412480fd0a3e16b40b880af263e1ef4005892f126a48744ae8ceb0fbe38020b8c2430bb1045604382650009021e04c8d6f1b5237340438e39022a1c7c6fd4115810e00140e180030d12147c08a86a105ae08fc07b80fb002e022c2314115800a070c00185ad013236a40438e390f2a1a642248d6f05560cc45e98d2108461a24718811503d6230c68581e3024a295c075837312d20c14130817107aa07b40f4840b010a09b20b8c24502d30da40a241158386000c2d68da91c721e5434c84491ade0cc46e68d211c56059c33b85c9022a07744b2896b12d2) (q (ReplayFast.packedGroup 6 0x9241664025842e348c2c886710ee6282c34986b913fa242c4fc921d042e348c10b8d250cc6215c423888d0e92025a003c223042e000401a807d1a4a1a942d69375004a101c003824109421e2c074407d8d4e0a34111821719d20aac2248d230662007c0ba841f0d2600043ca8021024a047452b83750b12165c4b48d0902d209d4182824501a20244130807c806b088c10b8d23003e0004063868302ea1a9c14685ad0a3e061c31782490b2e09d4048849b006a143c28b8eef0e16037c32f81d0823b007c3ca802114ae242c0bb81e281df0a644af8e00804f1acc00f8001034209d431b802681bf399c25f80de817f0b242d9931f1e59009e013810e80030474111801f0d4e0a340ba82171a3a0004359863b04ea1d6c04882268003088c05f821719d21a9c1468d1d0d2600045ef801f02ea107c08e85b90492040c4af89bf09ca09d4164931f11c2443205fc00101de0472000c01f02ea1a9c146811d044616fc0cf86b3017e09248868145042e33a419590b51006204c2bc858100021b2c5bc41458d6640ec2df835d028e051400081b124f9047610b81fb044611346918d1d0d22007c0ba86a7051a13fc08e8bdf0ee616440c6863b0c6209d4101810e831b348c2c887730d7227ec4fe925312160d0c70087f3015e1d341648274823b088c68e801f03d2088c6918d1d03f6007c0ba86a7051a16b40c685970c5e09d4124811d03b240ec087820b00ba41ec1228d0883f7007c0ba86a7051a088c27f8693042e34746918d25046a33a4224823d17be08fc31d863104ea07ec087423f8b220aac198841f06ca1ae405789fb059206d413a423d8446085c11cc1d31a4908d6111821714163492119c3e905b108b61ae86ca844f170407886fb1e5907ee43784d083d318ec35981e3834209d20ebc369028d06d63b9892d137206d2081c32b0556177c16680af0a7a05042b3800a81df007c0ba86a7051a0d740558103049203bc17d41b58472122c3288653071a179a055c091015506862dd8186833f16fc0c3418d803e061e0ba86a71e5e0a320bac223042e33ea087c2170446347a07ac5cb09b2124a073c41f056d019e69286551a1101566e086551bd1007e00f86730cde19c402a806701ce06341d7821d04422efa073c0550d4e01941c380bd084a441c0f04067843a31640c68cb680ab088c0c3801f0cda48b404384fe8023004478e927101cd014e672805d19a9007e00f8da3003e1c9c2188223042e1a4c42489c51d76233c6d782db06fa06fc32b8d1d0a022f7c6918d091a3e16440d586310d7227e44eb857f10ae222425988b8803f088c10e8087003e01542e3818d1952011c65081e301ba0174647401f810e088c10b86a700ca0a3469281871a3a007c02e8d0900ce1a9c043828d00ca088c10b8d25030e347400f805d1a120dec740805280bb06ac08740538446085c0438d230d4e01940c38d1d051a349400f86310d260e1c5ef81710b22067c35c81e913f22bac684401f8446085c68e844d109210c4349838700a6347c1bf83911a4603d40eb81a10c32165c951877d13f208d400f8939111a1cd402e40f58446085c69186a700ca347422689e90d262f7c3b9859103f618ec13a809103da07bc0da817501ea080e1a18351149d07ee11182171a462f7c2c88d1d089a27a434986b913f224e490e85730cc61e4c42b80fd0a9201744468275094a122c08891ca83ef1a8411e89c083d310c40f481f883430dfc424843103ae18643be801f046a06820faca1721d907ae40788171c0907160e285071f9107160e28e8d21a5071614981c5222d07a61bd8bed02ea07d42d541a599922324651415782ae06920f2c44d088a326a0f1c849063a10c411341db8a3e05b426186a10372161a063c2b901ea148c063927683af1b7436f81da806b147c01a41cd88623aea0dfc8cf0ab1057e0af8ca882ab1a340aa831c832f0d54159842d11ed02f601480bd032e062e472818a83674adc0878bb8832f08c40f040bd843a1a9c5a08197017a28a46d190390732088c03b41af9932231464d4077993e01dc65441ad843a085c62d41a791d217fa0cec1a700a5062e23a835f010d05160a38145010a06fa0a4c32f263102e622580b90ae5014e029810d0446085c5148d1e8233087465c410d8722014a07dc2ab06560c0a041c68b0b4a0354285405380a6020c46188490e06088c0504083919603ec14a8da3010503ee46288cb11862124086870301ef085c692405380a603dc1118e3281ef014c01480f704461a4c04188490b8e368c18e821d01ba33243b78119197103de029822300aa020e10b8d1e80a7014c11180f7008e03ec04180a081f7088461440f780aa028610b8d2280ab0ebc0c54053844600a40298217008e1a4c35388490756052402a810d0242347469285911a1629644df80a1254609d2050c4bb0b660284048850f01f603dc0e58175075905261e08449109204341108be11842052461540538d4e062c029819683172d041c989e880a708ec2d688490d12023407d80f702ea06fc00b83ad00a64ab2086c8cf0a01037610e8ca2811b1a84344808d0219034e2c8852480ab171c1d780468053067c11182211b1a2fc4014803f1b3100a60cf82231b1a067410b8ce707a2364c0148d950c6208845f891191b2236cc21486930b220b0c6cd88c50d72) (ReplayFast.packedGroup 6 0x487401580fd00020d540998572801b000429489370019017e222805e812f011c06e408b808e0462044c44301f5001621f80048107033c0cb407b83e61322029c0291b2d01461c380bc80830e1c0ce4015818a0ad2006c00100762f7a000c0011da2003400a804104422f9a020c001007e003400a821700f6337200ac053002a0004020807d00a1014e00a803f0001005600a807b00830034029804080ff088410b8bc880a7000439884510e4e10ac70488e5042e3354668805307c2098c66f85052279010600f821719a500763c985271cf500360068001003a010403ec8e91c0a3cd408d875b011e11d43a1880f09e501e61618c0e801b00340208051800223948e9924100a240fc702807905d610bc4078e71012a0c5413a40798002239421491fc8083007400680011e6a039421588ef003e00c47048edb0492434c80483e1008202ec30040418aea3432019c9490ace07ba018c221042e2f3200ec00d002b0304000400d800200fc03d8031003a00340008225002a10ac88382171a7e34f4687871f034500c600e80330c760004215801f002a23948838edb0aaa09d40488030803b0034000842b0066007c4728e091db6007412490d3042e09d431b829e801b01040008015044a007c21591070052003402ac2171a09003610b8cf9001a341a020c0010e4e000400f842b1c12010200ac463036e21dc28984cf089e047c048808b002a285c946403380aa0004215801f11ca441c76d91ab0a0a00cc8864055800200fc00f800100f201f492080af142a0564349868d0856015403f808280ab0b0c21580551bda379c6f98e0900ba07fa02aca1524820c7c05781590a52004c16186710ee6164414c86b914b227ec4dc85470ca201546f1806b00e6375202ac6b913f624b450a8159085623947048703105e0152041d03f1c123cf419483f703fd01fe92080af010501f6000842b00f2007c03e8e0900fe1c9c8838089042e350a044c2171a22351438f8cf080ff0004215801f207e239470487271db601fc04482171a79022610b85dd00ba352a03fc3290d2619c43b985910d7227f448587f30e923cb409e81c480fb10ac70487270083085c0204079800200fc03c807b80020ecc0008a1524820c7c042801f08522394883829d04e2056a00ec139012200740f6814f038101e6000803f00021c9c215801f11ca3b6c8838e09042e010403c8283253616b4796807b04ea165c6a58d3d1a8601742ee407b81221d5425e855280f334d46868d371a62173c67640419a0e33fc680805d19f100363ca80b880030104111822117c200346b5800121e22854920807b1ad9001e048875b000e035a013c2ab0656009a020c001011208dc000924100fa01e411182210d2602243468437001a1b0405483130d4e30a43b98591008230ac2268e7b0f2601fa044c00100f243c400f81fd04460bf41108c01184618c40448c2911c20924886408980024904057807d00f2088c878801f0442308c3188c0101071dcc2c880ee80f300049208a1523a6030c18f8085010601e40008a1524820c7c0ac800d21e2004c03e8223010a02bc039827500d60e546fc407980022854920831f010a02bc0ac800d21e2004c00f807d044601e46d8808f03061dbc3a880f104ea01ac6e592111b4d01e60008a1524820c7c0578159001a43c4009801f00fa088c03c8153011101e604b80791c51025e02e86551b9638b4529877324a63802044c0791c5d01f6111800d00fa0884610407d80022854920831f010a030c006822321e2474c0a88df700fa020e06c81ec80fb00341118e1f1c42088c006800100ba054c713407b80260564057831f00f301ac13a8073810a0e22035c6710b16122c31d806913f61ae4327864d090901a64dc892d09e901062a188cf12ed0026004843b1e65001e003822d16f100d621b8576804b1a7c3158051098a0e7c925400d801a0094111822117c1009601282eb00010096111800d044200d41b683390002490450a8173073e43c4611801f03fa30046148025049201a40398f8b212a0a1c03d4035800228540b9800d044608848788c23003e07f46008c291d9605b4012d241142a05cc1cf837106860924818820b20e20ee403582fd0c6238fa006c0010962101410381731d9603542f085ad210a00340448082800b11342248dac8003085c4f4822319ae000407e8ce9000a007c67d88e104920cac03c813102b617cc48e81c4800b00041118005004a346c691859119ae1dcc00f8cfb119e09241a18109026a47fc62b800a804b03f4012400580ae0012013c37507c241b2003c75b05350016111800119ae03ac34980fd19d2348c19882ab08fa08e2000c9e90002001c00280270446001c000801f0d4e0a340ba8bdf083e00d410b8ce91a4a16e4124810312ae48741e58662800b16e43d785f70146235c00287572522206201ec2491a0d00d6003835d004e02ac1ae85b9007a1ecc02085810036149c3a38f0e804f00047958006804b33a40b88d24801f02442d981d6800f1a9c1468223042e348c0128bdf0ee6001c3598001003e009c0078274804f05d435380bf0519003e34284cd0c6e043c42385cb0c5a18342fe81851dda003c26a80f4804b009c003c223042e348c00f81750d4e0a3420f86930002001c5ef86710ee6164435c89fb24a6009467483310556)))) (q (q (ReplayFast.packedGroup 6 0x3c02688c308ea28ec21588ff0aaa0d7c1c3803380661ad435b82ef027a09ec005404d9186001c007802f007e1adc126818b147611d41af804d042e17a2026c29d2482019c138813b026e09f201fc03f001d00be393800f8446003c02b813f00ae003c017821700e62314692402f801e015c01788c303e21a343818e0523a6490450a829d108a20ec1478173063e02141ca804d0ade07da02bc02f11860c94200886f0a86015c76c81c880af00bc461819102dd00be0078007052a054c087400f805e03e4461800f008e0e147578513036e133c43b875b05aa07d2017c02f001e015c023402f844601bc46183db001e3a440268007008205d4461800f1d220f6c026805f1186003c74883db009a354446183db001e3a44026802f00d6085c684406b883e0aac07b832b07c20602026c1f1086e1c0c7029241142a116c04c4027883e009a007c3db000e08740d28123021d001e461800f1476001c46588c5009a01ac07b4007809a001c035821700e7352c4648d2280d71f9c0074011802205e4682403d8326318469f803d02c21712027c21d18c10046114806a801f003c4618a430022013c462800f009a01cc0c582171a0d01ce00788c308ea0d7c1948011009e2314026838708563b6c039821719ed01ce4628217070e339401e8d17083e01561559228809f230c0078a43001e001c026804f03160152027c00f118611d41af8329000e01341c3842b1db6013c10b8cf4809f085c2ee8ce306ea098c1f082ab083e092477340118e4e003e0278223009a230c0078011118a385c07b405f842e33a2008c007009a0282007c6b70d5e1ad4003804d1186085c69188c51a4a064410b8d090d4e02940e98121002233ec0df81cd109210c4007879305e62602007cce91a460cc402f80eb001e347468c84a50916224425991cc80bf11240cc401183a6073c10b8d0906ea33a422486a50356347400887931172215c2bf89df128625fc4c2830107910046052841f1a120dd46748d2306620aac304805f0b663d74847882d002203ac0b4405f9a3a1a9c0908331055634640da89650161001e01f82170b72013446180070f06017c4648d1d032a346c4248cdb1a32122c2c584a50c62470202fc04d07b6088c69240078446001c027c6a7009a0192003c8c3000e1a1416e807500be17043ad80910a2a013c9b086b516f1017e00388c30d0a0b7430483db00ea09e47958f27108e270c2e68497009e1de432f87811d5a101c33281d50ea21ad435b85b9140d001e02b805f0b821d6c048851703961ad4003405f842e1adc02688c30b7201bc68c805f00161bec98f8567128a315c0a0814b0af6206202fccd7049233ea026c8c3012e1a34702876f0146017c1619039249a161410e80af02b20134028824d035e01cc4628c81191a1544637407380a20624636921118fd01364618e050e06028c02f911920721a342c283a5249a10dc026829d012e23fc18f827108ea021409d80ad02222eea02fc0a300be054c09f405f8146230c702876f0e0620d421b8bd321e2490450a804d015e056418f815300e6088c21380831c86017c0b2808a814700fc11188c30d1a0b7404b812300a207f4106821d1c0a1c0c3898c8318c6327c047883b0b7216740c7812d169e09247a98c9c812f230c93182230ad6230c702876f0e0620d421b868d043a17b41cc8bd3040a490450a84270216390c0578159063e01cc02f81650106022e2e485eb04ea27542458200810738b44628e2e807b00f4672407797a60112035c0510ad901160228727008a44240358045001a011c10e807701062394768808b012e32f4649805d196d025e05181e500a2025c9208e05015e1dbc0558c8d199e31bc0ab80e681571a4c055859101e502ae64c805d1981028e6408c7300ba31e204bc217022e00646308167189d022e0068047037a085c0358045043a40e41af8117189e09dc7244083801a087403b81e500d6011c63d808b035a3324663903902ce31a203bc24d008901ae01f8045801a1a9c03281530446003410e8c9f00ee329c2c886a700ca011c81c9241003e318c0578c830ee601ac022812701dd01ae64190390106318a022c6a7001a019421b817b2482030c50a80450446087464f8077194e40e46318773195202bc8e9859100d6025c1d885a30c6e0a6452c815f07ae33aa03bc06b001a08741118ca9001a088c04b86a700ca087421b812f11c23ab4647805d194101ae006821d04461a9c0328c75207201dc0068223043a327c3538065086e490450a80af02b22384756859d011e3284009813700d60fb43b440838492019e92081fd08ad017e0698e250b16386a006c217001900be27e8dad088637fa015c4190666435200ac37507c2017a006c00d00de0002006c001218a000481c800d03220002006c001044600345ef8d23002a3494349802b1a3e019c6748021086a29644df8941070e113404185b3012212ec01789f308c61454075845b0eaa1c3c10783570335019e000835501fa041c22680670002020e13a84e505ca3472033c001014627e200ac223001a2f7c69186930056347c000801519f60434041823b01b2057400b402b9a4a16443388001005633a40108a59137e1ae43188d1d086a4a843b780f280571644338800106aa03f401586b90c6e041c68c402b93f2487401580668147) (ReplayFast.packedGroup 6 0x54002801f03fa002c011c8e112c236c404788450ef21d44019400b8002001400f8d6f184e38dc1a480e11186113434a860903e228548e9924121e205cc0b68371090e09243c990310252293c105800b0ede41c42a6857102a900560028015000200140b5821f189100861b88232803f1a340204015800205ac71c40059fd2001400a85c700a50056002801f002a0b0c11880011816370c6f880ed130a291c49f879512d237bc81680891abd005600285c70029007e1268005002a05fc0fc4015800200366e680078002087c6054005800a41dc0034005800a087c0038005070e0be40fe800117d611741b38232800f00140038fe90002087c5fd40079fd2001400680010d2a087c62388c7000e1c1a006c0050002087c0a98c48800b001400a800c80330d044f74015885223a447f92411e6a0edc738826f24823cd41db8e71070e474c12b83d1207e01f421784d680272394008400d800a30e40028001070e079a002c0050d2a00341758937006e000419c8c271b5235bc0078e3701da0aac23f400d800a003487888ed000228540ac9241015e1a3434a889316b6388c6138da91c56113407685c90cea23843818e05058e0b7441a876f013a35bc20f832f05561b3c168837906ee255c4ad893912c6268c4e9820f0292146c2f781a90f3211a2006c0051fd2000434a88931c46309c6d4800f1c6e11348788a15001a230c19e85951c5605645298a591fe6172433a892d13121dbc2988490801b00040078e371186342a002c00500260b0c932868b0b0a05cc1e8860903e23cd400a800c80270004002868b0c1207c421b80131c7243c448b8a15019605cc25c80011c72005628f869d0b5219ac0e38416802700d424088cf001d00460008048801f00040708c26800b0014008800f085207c49208a1523a623a4071870311fe029c1d0841508a630bc0008c491b7e09fc70880ed0029003e000800f11da38e2007c46f001d00461db800120e60d3c71c4005800a1a341618ff1001b00040dd8c48800b001400090f11c560f647174005800a00042eb836d0672004c189800d185636b471c8e27093e03b470e848b208900361ec800e800b0014006800124da1a348258ff11cb5003693681531c5d001600690a9002228540ac9241015e1a5c007849f04ea18cc0a98dff1b5a00147138e3b035603b433a85950916083c034893a8023490450a80af02b2003c24f802d04ea389c71d858f091618cc33a806913660202007c00102a638e2006d0a90002309c1ec8c2a8003088c000400794b6243c0154001842e0884006800f000e004479a88e9043a01145d8825b00010046006801f001f001c0178023005e001c01e8b40801b00c4007802100524424018821d000e003495f824d007e001c00680510022011410e8c53189e195401d8a5309f20062014c1e1049a2f3c00380010782084402e8bd4804300c4007801f800e1a9c5e8800d00c9003e0108055005e0c440218211078209340078007003e0134014400f805e001c00f8691043a003c5db8bb51772107c2b0404380aa00bc3048007043a3b4412681b3177d00860178b41005e30a43488007000249b449b83c11846226461082e90c62164435c89f9243a008432a8bf300863042011c3b711d2000401140318442001c027803117ba30ac5e38055800e42a4000404f801a00c4017804e809b1a8428f84290d160a0c4728e9f05ae1b9c43984c303b6036c1da404791c2008a021c68d000e0004020c05b01fe1a34159843303e2115403d92871d7a08240dc826702020aea01fc007008a003462f8c5b004200ec0468a57189a03ac4b481dc807b0be4000403182a61c9c00386a700ca0034036402f800e01da014c007008e0f040004011843a15b2007c0070002156a003c221002200a400780070b3230a44628c2a805308841ed800f000e00a451489e88053003c017800718022324607400f8442001c01880290462003c10b85f0806308840188007005e00a460688c500f100a646185ff0052088401e40298442230c021802f0856001c02c80291da23cd460288c30062125423a8e05046e01f42278a152482203c1748c0317fe05cc73882630b1606ac13781c1210d00c60178007006100f60178007043a2eda017c011007a001c01788cb118a0884615402f844200f40178011000e123a01ec221085600bc00880071186085c23a84710be20c6481b402f844200f4047838723a60be44618e0504be001c1068313007e1adc008858300821eb411182491856002c2c982690e8a00bc1f083bc808300f4008803f000e023c3a89241142a230c16380a71c0a1de43818845086e07c4461803312cd00fe01e8007118600fc011c023058d00fe01e84291186044c1c38007040a23fc23a902d1dd20b1c8e9807d085e006c04a826f177500f600389e9007a0e1c00388c3008601fa01ec221083e0afc21585c3070e001c46188ff20563b6c1948249042e2f2c02a8bce8047008c1e640338256223a017c007183a23246084011801e001c0a989e8801f06444619263000e0f6c215836b1959001e00788c308ea003c0268033008e446401e803f005e001c1ac8041002100ce026800f000e230c23a835f06b201042828032807b003c461804d00ae011c1c384ab1d3e096488c8ed1007e00bc1c38117118a155c114803c80af)) (q (ReplayFast.packedGroup 5 0x6600c9007009100669668c2900722f1400c8387001d00e601c821b185100e601c821100323b4402488eb11be312c2158c3f022a23fc60d40398a22012200cc0190072012202cc8e311ca00f2015c02b11c6016466b802b1dea087c5e44059a00e00aa026c2130055005e109802b04920092008c01706b6013402c846b002101662288ffa809b23942129340803f108c8a882d0802f005400b88e5009a001400f804f046e0152026c04f0432013200bc017009d015e4728054809700ec028804b009e114492080af142a05643468f3d11ca018c3b78a0f065227bc017404ba48202bc50a81590d1a014401d837507c2012c01782730025012e20f82ab0656092476482ca806b24dc04940198032341410a8dcf006a084c77d8c0c80030004025405580020382029c00118d501460008c18809f00045fd404d800231f2024c001188d01160008c268087000461d40418002344a01fc001194900f60008e368077000460540378002322201ac0011bdd00ce0008c968063000462e402f80022faa016c0011af900ae0008ce08053000469940258002340a011c00117b100860008bc2803f00046dd401d8002312200cc0011bde1a0400e8ded0d361b0c4788018803b0074645801f000237bc340801d1916409c002401d800237bc3408219181a16dc99280011bde086c00e40199b9e006410d8c8a803f00046f788f1003100764788dce803300640038c0c803300046488dee802f000477b400380022024043803900060dc200ac0010005003e0008007000a0ba4005868d03fa13a4605800505d21a3427482370031001e00a8001000a0ba400382eb001e038200ac001043e0014174800b0d1a10dc00a831309d21b0471c823700021a642268e231ade038471b88c30b2a0d243b9801d149d00562a181df119e0ee49128976801f0ee4273868b0d42147c27d82d7029a21fc44b8024801b02a439d400b800a0ba4117800505d2002c24480ff0e720364276801680170014174822f000a0ba400580712481002e00282e9091210cc21c80d90c560b540309219098a05f40b980c88013106400440058b8e0012003c8e309690016002905311c6001600080050016001c23c800c800f00040058c0b01c2001c4728dcc8017002c73e80048017002c00a800f043e000460c801f035621744b08999106a25e450a896f0819007e0008c19188e0dd41ef81ab02c5003e005800f03fa008c10f8019800200845f5400f803e0012005c001184e00540058dfb005235bc01588c3001e3814106876f1c4602dc50a8159003100ae00080cd1bf500a6000800b1bf6309c00a800506a6038446180cc8017) (q (ReplayFast.packedGroup 4 0x54470800b011e1d4401580051d5e0bf2005c01500d90026025800380460024005806d00061f1412680208007010c006802f0176007433c80190ee6004c0018423089a224c15583310286007c1b983ba801b40b4170801280171c9c036400980da3cd412780128007013c0088b6a8003006400180210016000451080011e6a00fc0828009068a00d4029400980023cd401f803700661e140068031041a0c7446188351ae60022006c0011e6a08ac01f400b80420064014800d205a00640108029001a041400585ae801b01248158105002e00143468437000e493444f86c103d6166c00682e8802f00b408280e500360124474842b00223b6c02680171d16084c0208027004900b60d380388053008408280191e6a001c00c80211e6a16ba00dc1050035008600c802111d2096c0d38015005e3cd421588e900a200ec02580e500523b6c1f082491ff1008600a80030042006400a804511c201b46bd800e80570054023401b805600a401640038386006401e8055002a10ac10c809f222a0edc702870300960b1c50a801b074a11d49d0826f00062eea02ac0150386026a01ec8e10033015401e8015043e006202ac0150032015422e80588093041400385ae807304142e3806c805300a402180bb004500a605b80b3005100ae05a80b70055) (ReplayFast.packedGroup 2 0x3800100060012000c69d0001001e4718000800b1b0c00040038cfe0006002800100ae041400185af0006026c0828006800b0054001c00500061a34004922d013500260018231000b000c0028045001e026a002c24d0011000600287c511da0002002c8ed049a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35542 : (runProg 6 (evenMask 217) (s35542,get4 s35542 0) p35542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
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
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h79 h80 h92 h103 h108 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2874,(R Z6952 u108 108),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),Z3763,Z7816,(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),Z4827,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2185 u108 108),Z5663,(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨(R u20 Z160 20),(R u124 Z3080 124),Z7316,(R u20 Z160 20)⟩,⟨(R u20 Z994 20),Z4007,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4978,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2359 109),Z6022,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3325,Z7545,(R u103 Z345 103)⟩,⟨Z1167,Z4316,Z1167,Z1167⟩,⟨Z1851,Z5121,Z1851,Z1851⟩,⟨(R u49 Z2528 49),(R Z6406 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z498,Z3585,Z7661,Z498⟩,⟨(R u93 Z1292 93),Z4604,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2026 103),Z5489,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u126 Z2771 126),(R Z6724 u108 108),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2892,Z7011,(R u65 Z27 65)⟩,⟨(R u16 (R u15 Z786 15) 16),Z3818,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 Z1506 29),Z4850,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2233,Z5719,Z2233,Z2233⟩⟩,⟨⟨(R u1 Z206 1),(R u126 Z3204 126),Z7495,(R u1 Z206 1)⟩,⟨(R u20 Z1011 20),Z4047,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1755,Z5005,Z1755,Z1755⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6090,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u16 Z368 16),Z3382,(R Z7567 u92 92),(R u16 Z368 16)⟩,⟨Z1197,Z4402,Z1197,Z1197⟩,⟨(R u109 Z1905 109),Z5143,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),Z6482,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z522,Z3637,(R Z7699 u92 92),Z522⟩,⟨Z1343,Z4694,Z1343,Z1343⟩,⟨(R Z2053 u39 39),Z5527,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2812 u39 39),(R Z6807 u92 92),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z2978 126),Z7091,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3855,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z4889,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2263 u60 60),Z5757,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z270,(R Z3263 u125 125),(R Z7512 u92 92),Z270⟩,⟨Z1105,Z4095,Z1105,Z1105⟩,⟨Z1799,Z5038,Z1799,Z1799⟩,⟨(R (R Z2483 u80 80) u108 108),Z6198,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z401 u80 80),Z3465,Z7596,(R Z401 u80 80)⟩,⟨(R u20 Z1213 20),Z4493,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1945,Z5178,Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z6538,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z564 u79 79),Z3679,(R Z7741 u108 108),(R Z564 u79 79)⟩,⟨Z1381,Z4745,Z1381,Z1381⟩,⟨Z2075,Z5591,Z2075,Z2075⟩,⟨(R u103 Z2833 103),(R Z6831 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3022 u60 60),Z7212,(R u1 Z100 1)⟩,⟨Z936,Z3975,Z936,Z936⟩,⟨Z1624,Z4920,Z1624,Z1624⟩,⟨(R u109 Z2319 109),Z5954,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z295,(R u126 (R u124 Z3301 124) 126),Z7528,Z295⟩,⟨Z1134,Z4148,Z1134,Z1134⟩,⟨Z1828,Z5097,Z1828,Z1828⟩,⟨(R u113 Z2509 113),Z6354,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z475,Z3534,(R Z7639 u92 92),Z475⟩,⟨Z1242,Z4536,Z1242,Z1242⟩,⟨Z1973,Z5444,Z1973,Z1973⟩,⟨(R u49 Z2682 49),Z6610,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z585,Z3725,(R Z7781 u108 108),Z585⟩,⟨(R u20 Z1415 20),Z4802,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2151,Z5621,Z2151,Z2151⟩,⟨Z2855,Z6862,Z2855,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2879,Z6958,(R u1 Z9 1)⟩,⟨Z722,Z3778,(R Z7826 u108 108),Z722⟩,⟨(R u93 Z1489 93),Z4832,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2189,Z5671,Z2189,Z2189⟩⟩,⟨⟨Z176,(R u124 (R Z3100 u92 92) 124),Z7342,Z176⟩,⟨(R u20 Z998 20),Z4016,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1712,Z4986,Z1712,Z1712⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6046,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u16 Z355 16),Z3333,(R Z7549 u108 108),(R u16 Z355 16)⟩,⟨Z1172,Z4336,Z1172,Z1172⟩,⟨Z1860,Z5127,Z1860,Z1860⟩,⟨Z2548,(R Z6422 u108 108),Z2548,Z2548⟩⟩,⟨⟨Z502,Z3594,(R Z7672 u108 108),Z502⟩,⟨Z1309,Z4652,Z1309,Z1309⟩,⟨Z2030,Z5502,Z2030,Z2030⟩,⟨Z2776,Z6793,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 Z2921 113),Z7030,(R u65 Z31 65)⟩,⟨(R u16 Z790 16),Z3824,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1529 93),Z4855,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2238 u108 108),Z5732,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u65 Z227 65),(R u126 (R Z3208 u125 125) 126),Z7499,(R u65 Z227 65)⟩,⟨Z1042,Z4052,Z1042,Z1042⟩,⟨Z1761,Z5011,Z1761,Z1761⟩,⟨(R u16 Z2444 16),Z6118,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u16 Z373 16),Z3420,Z7572,(R u16 Z373 16)⟩,⟨Z1201,Z4426,Z1201,Z1201⟩,⟨Z1924,Z5152,Z1924,Z1924⟩,⟨(R u49 Z2586 49),(R Z6495 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u15 Z530 15),Z3644,(R (R Z7712 u92 92) u108 108),(R u15 Z530 15)⟩,⟨(R Z1355 u92 92),Z4707,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u103 Z2058 103),Z5537,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2818,Z6815,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 (R u124 Z2985 124) 126),(R Z7127 u92 92),(R u65 Z66 65)⟩,⟨(R u20 Z894 20),Z3866,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z4897,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2298 45),Z5774,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z281,Z3274,(R Z7516 u92 92),Z281⟩,⟨Z1114,Z4107,Z1114,Z1114⟩,⟨Z1811,Z5046,Z1811,Z1811⟩,⟨(R (R Z2487 u80 80) u108 108),Z6214,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z405 u80 80),Z3498,Z7611,(R Z405 u80 80)⟩,⟨Z1217,Z4514,Z1217,Z1217⟩,⟨Z1949,Z5186,Z1949,Z1949⟩,⟨Z2628,Z6550,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z572 16),Z3692,(R Z7748 u108 108),(R u16 Z572 16)⟩,⟨Z1386,Z4753,Z1386,Z1386⟩,⟨(R u45 Z2084 45),Z5599,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2842,(R Z6838 u92 92),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3028 124),(R Z7247 u92 92),(R u65 Z115 65)⟩,⟨Z980,Z3980,Z980,Z980⟩,⟨Z1641,Z4960,Z1641,Z1641⟩,⟨(R u109 Z2326 109),Z5974,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z299,(R u126 Z3305 126),(R Z7532 u108 108),Z299⟩,⟨Z1140,Z4163,Z1140,Z1140⟩,⟨Z1832,Z5104,Z1832,Z1832⟩,⟨(R u113 Z2513 113),Z6362,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z480,Z3540,Z7643,Z480⟩,⟨(R Z1249 u84 84),Z4551,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 Z2004 103),Z5454,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2714 113),(R Z6634 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z3730,Z7795,(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u20 Z1424 20),Z4807,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2158,Z5637,Z2158,Z2158⟩,⟨Z2860,Z6876,Z2860,Z2860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2883,(R Z6988 u92 92),(R u65 Z19 65)⟩,⟨(R u16 (R u15 Z778 15) 16),Z3797,Z7846,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1494 93),Z4838,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2199,Z5701,Z2199,Z2199⟩⟩,⟨⟨Z185,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7382 u108 108),Z185⟩,⟨(R u20 Z1002 20),Z4028,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1733,Z4992,Z1733,Z1733⟩,⟨(R u45 Z2385 45),(R Z6058 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z359,Z3351,Z7553,Z359⟩,⟨Z1180,Z4350,Z1180,Z1180⟩,⟨Z1867,Z5132,Z1867,Z1867⟩,⟨(R u113 Z2552 113),(R Z6450 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z507,Z3614,(R Z7688 u92 92),Z507⟩,⟨Z1322,Z4660,Z1322,Z1322⟩,⟨Z2044,Z5512,Z2044,Z2044⟩,⟨Z2783,Z6797,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2939 113),Z7083,(R u1 Z36 1)⟩,⟨(R u16 Z794 16),Z3829,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4863,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2243,Z5738,Z2243,Z2243⟩⟩,⟨⟨Z255,Z3234,Z7503,Z255⟩,⟨(R u29 Z1057 29),Z4075,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1786 u39 39),Z5016,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2452,Z6131,Z2452,Z2452⟩⟩,⟨⟨Z385,Z3452,(R Z7578 u92 92),Z385⟩,⟨Z1205,Z4450,Z1205,Z1205⟩,⟨Z1930,Z5159,Z1930,Z1930⟩,⟨(R u49 Z2590 49),(R Z6510 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z542,Z3651,(R Z7725 u92 92),Z542⟩,⟨(R Z1359 u92 92),Z4733,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u103 Z2062 103),Z5547,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2822,Z6820,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z2989 126),(R Z7204 u92 92),(R u65 Z70 65)⟩,⟨Z926,Z3881,Z926,Z926⟩,⟨(R u93 Z1581 93),Z4908,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2306 45),Z5798,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z286,(R u126 Z3292 126),(R Z7520 u92 92),Z286⟩,⟨Z1119,Z4132,Z1119,Z1119⟩,⟨Z1820,Z5088,Z1820,Z1820⟩,⟨(R u49 Z2493 49),Z6242,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3508,Z7625,(R u65 Z440 65)⟩,⟨Z1221,Z4526,Z1221,Z1221⟩,⟨Z1957,Z5422,Z1957,Z1957⟩,⟨(R u124 Z2659 124),(R Z6574 u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u16 Z576 16),Z3708,(R Z7753 u108 108),(R u16 Z576 16)⟩,⟨Z1404,Z4757,Z1404,Z1404⟩,⟨(R u109 Z2121 109),Z5608,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z6842,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3032 124),Z7308,(R u65 Z125 65)⟩,⟨(R Z984 u84 84),Z3994,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1655 u80 80) u92 92),Z4966,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u45 Z2331 45),Z5990,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u15 Z317 15),(R u124 Z3309 124),Z7536,(R u15 Z317 15)⟩,⟨Z1144,Z4171,Z1144,Z1144⟩,⟨Z1836,Z5109,Z1836,Z1836⟩,⟨(R u113 Z2517 113),(R Z6375 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z485,Z3566,Z7647,Z485⟩,⟨(R Z1253 u84 84),Z4572,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 Z2011 103),Z5460,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2746,Z6658,Z2746,Z2746⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3737,(R Z7801 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),Z4813,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2162,Z5646,Z2162,Z2162⟩,⟨Z2865,Z6887,Z2865,Z2865⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2887,Z6996,(R u65 Z23 65)⟩,⟨(R u16 (R u15 Z782 15) 16),Z3813,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1501 29),Z4844,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2215,Z5712,Z2215,Z2215⟩⟩,⟨⟨(R Z192 u84 84),(R u126 Z3197 126),Z7491,(R Z192 u84 84)⟩,⟨(R u20 Z1006 20),Z4034,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1737,Z4998,Z1737,Z1737⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6074 u108 108),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨(R u16 Z364 16),Z3373,Z7559,(R u16 Z364 16)⟩,⟨Z1192,Z4356,Z1192,Z1192⟩,⟨Z1871,Z5138,Z1871,Z1871⟩,⟨(R u113 Z2556 113),(R Z6466 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z511,Z3620,(R Z7695 u92 92),Z511⟩,⟨Z1329,Z4676,Z1329,Z1329⟩,⟨Z2049,Z5517,Z2049,Z2049⟩,⟨Z2805,Z6802,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2970 u60 60),Z7087,(R u1 Z42 1)⟩,⟨(R u16 Z803 16),Z3848,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1553,Z4870,Z1553,Z1553⟩,⟨Z2249,Z5746,Z2249,Z2249⟩⟩,⟨⟨Z264,(R Z3258 u125 125),Z7508,Z264⟩,⟨(R u93 Z1082 93),Z4082,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1791 u39 39),Z5023,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2456,Z6178,Z2456,Z2456⟩⟩,⟨⟨Z392,Z3460,(R Z7583 u92 92),Z392⟩,⟨Z1209,Z4474,Z1209,Z1209⟩,⟨Z1936,Z5172,Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R Z6530 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z559 u79 79),Z3672,Z7733,(R Z559 u79 79)⟩,⟨Z1370,Z4739,Z1370,Z1370⟩,⟨(R u103 Z2066 103),Z5567,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u103 Z2829 103),Z6826,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3012,(R Z7208 u108 108),(R u1 Z90 1)⟩,⟨(R Z931 u84 84),Z3885,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1594 93),Z4912,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2314 109),Z5843,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z290,(R u124 Z3296 124),(R Z7524 u108 108),Z290⟩,⟨Z1124,Z4139,Z1124,Z1124⟩,⟨Z1824,Z5092,Z1824,Z1824⟩,⟨(R u49 Z2499 49),Z6274,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z459,Z3528,(R Z7635 u92 92),Z459⟩,⟨Z1235,Z4532,Z1235,Z1235⟩,⟨Z1967,Z5433,Z1967,Z1967⟩,⟨(R u124 Z2668 124),Z6590,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z581,Z3718,(R Z7769 u108 108),Z581⟩,⟨(R Z1409 u92 92),Z4763,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2138,Z5613,Z2138,Z2138⟩,⟨Z2850,Z6850,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3037,Z7312,(R u65 Z129 65)⟩,⟨(R u20 Z990 20),Z3999,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4972,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2338 45),Z6006,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z332,Z3319,Z7541,Z332⟩,⟨Z1148,Z4176,Z1148,Z1148⟩,⟨Z1845,Z5115,Z1845,Z1845⟩,⟨Z2522,Z6386,Z2522,Z2522⟩⟩,⟨⟨Z491,Z3574,(R Z7653 u108 108),Z491⟩,⟨(R u29 Z1261 29),Z4596,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2021 103),Z5472,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u126 Z2762 126),Z6690,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u16 Z682 16),Z3758,Z7807,(R u16 Z682 16)⟩,⟨(R u29 Z1477 29),Z4820,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2180,Z5656,Z2180,Z2180⟩,⟨Z2870,(R Z6948 u92 92),Z2870,Z2870⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2875,Z6953,(R u1 Z4 1)⟩,⟨(R Z719 u80 80),Z3765,(R Z7818 u108 108),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),Z4828,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2186 u108 108),Z5666,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z163,(R u124 Z3083 124),Z7317,Z163⟩,⟨(R u20 Z995 20),Z4008,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4980,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2360 109),Z6026,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z347 u79 79),Z3326,(R Z7546 u108 108),(R Z347 u79 79)⟩,⟨Z1169,Z4326,Z1169,Z1169⟩,⟨Z1854,Z5122,Z1854,Z1854⟩,⟨(R u49 Z2529 49),Z6410,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z499,Z3589,Z7666,Z499⟩,⟨(R u93 Z1293 93),Z4608,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2027 103),Z5490,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2772,Z6730,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2893,Z7015,(R u65 Z28 65)⟩,⟨(R u16 (R u15 Z787 15) 16),Z3821,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1508 29),Z4852,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2235,Z5720,Z2235,Z2235⟩⟩,⟨⟨(R u1 Z207 1),(R u126 (R Z3205 u125 125) 126),Z7496,(R u1 Z207 1)⟩,⟨(R u20 Z1012 20),Z4048,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨Z1756,Z5006,Z1756,Z1756⟩,⟨(R u109 Z2420 109),Z6098,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z369,Z3385,Z7569,Z369⟩,⟨Z1198,Z4403,Z1198,Z1198⟩,⟨(R u109 Z1906 109),Z5144,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),Z6486,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3639,(R Z7704 u92 92),(R u15 Z524 15)⟩,⟨Z1350,Z4695,Z1350,Z1350⟩,⟨(R Z2055 u39 39),Z5532,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2813 u39 39),Z6810,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 Z2979 126),Z7093,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3856,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z4890,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2266 u60 60),Z5768,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z275,Z3264,(R Z7513 u92 92),Z275⟩,⟨Z1107,Z4102,Z1107,Z1107⟩,⟨(R u103 Z1808 103),Z5041,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6202,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z402,Z3467,(R Z7598 u108 108),Z402⟩,⟨(R u20 Z1214 20),Z4494,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1946,Z5179,Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z6539,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z565,Z3689,Z7742,Z565⟩,⟨Z1382,Z4746,Z1382,Z1382⟩,⟨Z2076,Z5593,Z2076,Z2076⟩,⟨Z2835,(R (R Z6832 u92 92) u108 108),Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3023 u60 60),Z7213,(R u1 Z101 1)⟩,⟨(R u20 Z941 20),Z3976,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u16 Z1625 16),Z4955,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2321 109),Z5958,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z296,(R u126 (R u124 Z3302 124) 126),Z7529,Z296⟩,⟨Z1135,Z4151,Z1135,Z1135⟩,⟨Z1829,Z5098,Z1829,Z1829⟩,⟨(R u113 Z2510 113),Z6355,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z476,Z3536,(R Z7640 u92 92),Z476⟩,⟨Z1243,Z4538,Z1243,Z1243⟩,⟨Z1974,Z5445,Z1974,Z1974⟩,⟨Z2705,Z6614,Z2705,Z2705⟩⟩,⟨⟨Z593,Z3726,Z7789,Z593⟩,⟨Z1416,Z4803,Z1416,Z1416⟩,⟨Z2152,Z5632,Z2152,Z2152⟩,⟨Z2856,(R Z6863 u108 108),Z2856,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2880,(R Z6960 u92 92),(R u1 Z11 1)⟩,⟨(R u16 (R u15 Z729 15) 16),Z3793,(R Z7831 u108 108),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1490 93),Z4833,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2192,Z5675,Z2192,Z2192⟩⟩,⟨⟨Z178,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7343 u92 92),Z178⟩,⟨(R u20 Z999 20),Z4023,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1723,Z4987,Z1723,Z1723⟩,⟨(R u109 Z2364 109),Z6047,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z356,Z3335,(R Z7550 u108 108),Z356⟩,⟨Z1173,Z4343,Z1173,Z1173⟩,⟨Z1863,Z5128,Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6426,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z503,Z3595,Z7677,Z503⟩,⟨Z1310,Z4655,Z1310,Z1310⟩,⟨Z2041,Z5509,Z2041,Z2041⟩,⟨(R u126 Z2777 126),Z6794,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2927 113),Z7039,(R u65 Z32 65)⟩,⟨(R u16 Z791 16),Z3825,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4858,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2239 u108 108),Z5733,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),(R u126 (R Z3209 u125 125) 126),Z7500,(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),Z4063,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z5012,Z1762,Z1762⟩,⟨(R u16 Z2448 16),Z6122,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z380,Z3427,Z7574,Z380⟩,⟨(R u20 Z1202 20),Z4443,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1925,Z5153,Z1925,Z1925⟩,⟨(R u49 Z2587 49),(R Z6498 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3645,(R (R Z7717 u92 92) u108 108),(R u15 Z531 15)⟩,⟨(R Z1356 u92 92),Z4718,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u103 Z2059 103),Z5538,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2819 103),Z6817,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z2986 124),Z7165,(R u65 Z67 65)⟩,⟨(R u20 Z897 20),Z3868,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u29 Z1568 29),Z4900,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2299 45),Z5779,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z282,Z3284,(R Z7517 u92 92),Z282⟩,⟨Z1116,Z4119,Z1116,Z1116⟩,⟨Z1815,Z5047,Z1815,Z1815⟩,⟨(R u49 Z2490 49),Z6218,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z406,Z3501,(R Z7612 u108 108),Z406⟩,⟨(R u20 Z1218 20),Z4516,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1950,Z5189,Z1950,Z1950⟩,⟨(R u20 Z2641 20),Z6554,(R u20 Z2641 20),(R u20 Z2641 20)⟩⟩,⟨⟨Z573,Z3694,(R Z7749 u108 108),Z573⟩,⟨Z1400,Z4754,Z1400,Z1400⟩,⟨(R u109 Z2110 109),Z5601,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z6839,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3029 124),(R Z7277 u108 108),(R u65 Z116 65)⟩,⟨Z981,Z3990,Z981,Z981⟩,⟨Z1647,Z4961,Z1647,Z1647⟩,⟨(R (R u109 Z2328 109) u125 125),Z5978,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z300,(R u126 Z3306 126),Z7533,Z300⟩,⟨Z1141,Z4164,Z1141,Z1141⟩,⟨Z1833,Z5105,Z1833,Z1833⟩,⟨(R u113 Z2514 113),Z6366,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z481,Z3542,Z7644,Z481⟩,⟨(R Z1250 u84 84),Z4554,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 Z2008 103),Z5455,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2719 113),(R Z6638 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3732,(R Z7797 u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u20 Z1427 20),Z4808,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2159,Z5638,Z2159,Z2159⟩,⟨Z2862,Z6877,Z2862,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2884,(R Z6991 u92 92),(R u65 Z20 65)⟩,⟨(R u16 (R u15 Z779 15) 16),Z3799,Z7847,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u93 Z1496 93),Z4839,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2209,Z5708,Z2209,Z2209⟩⟩,⟨⟨(R Z188 u84 84),(R u45 (R u29 Z3121 29) 45),Z7390,(R Z188 u84 84)⟩,⟨(R u20 Z1003 20),Z4030,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1734,Z4993,Z1734,Z1734⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6062,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨Z360,Z3352,Z7554,Z360⟩,⟨Z1181,Z4351,Z1181,Z1181⟩,⟨(R Z1868 u108 108),Z5133,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2553 113),Z6454,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z508,Z3615,(R Z7689 u92 92),Z508⟩,⟨Z1323,Z4671,Z1323,Z1323⟩,⟨Z2045,Z5514,Z2045,Z2045⟩,⟨Z2787,Z6798,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2942 u125 125),(R Z7084 u92 92),(R u1 Z37 1)⟩,⟨(R u16 Z795 16),Z3830,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1534 93),Z4864,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2244,Z5739,Z2244,Z2244⟩⟩,⟨⟨Z261,Z3235,Z7504,Z261⟩,⟨(R u93 Z1070 93),Z4078,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1787 u39 39),Z5017,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u16 Z2453 16),Z6146,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z386,Z3454,(R Z7580 u92 92),Z386⟩,⟨(R u20 Z1206 20),Z4451,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1931,Z5160,Z1931,Z1931⟩,⟨(R u49 Z2591 49),(R Z6514 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z546,Z3653,(R Z7726 u92 92),Z546⟩,⟨Z1360,Z4736,Z1360,Z1360⟩,⟨(R u103 Z2063 103),Z5552,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2823 103),Z6821,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z2990 126),Z7205,(R u65 Z71 65)⟩,⟨Z927,Z3882,Z927,Z927⟩,⟨(R u93 Z1583 93),Z4909,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2309 45),Z5807,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z287,(R u126 Z3293 126),(R Z7521 u92 92),Z287⟩,⟨Z1120,Z4134,Z1120,Z1120⟩,⟨Z1821,Z5089,Z1821,Z1821⟩,⟨(R u49 Z2495 49),Z6246,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3510,Z7629,(R u65 Z441 65)⟩,⟨Z1229,Z4527,Z1229,Z1229⟩,⟨Z1962,Z5426,Z1962,Z1962⟩,⟨Z2660,Z6578,Z2660,Z2660⟩⟩,⟨⟨(R u16 Z577 16),Z3710,Z7758,(R u16 Z577 16)⟩,⟨Z1406,Z4758,Z1406,Z1406⟩,⟨(R u109 Z2122 109),Z5610,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,Z6847,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3033 124),(R Z7309 u92 92),(R u65 Z126 65)⟩,⟨(R Z985 u84 84),Z3995,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1656 u80 80),Z4967,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2333 45),Z5994,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3310,Z7538,(R Z323 u39 39)⟩,⟨Z1145,Z4172,Z1145,Z1145⟩,⟨Z1837,Z5110,Z1837,Z1837⟩,⟨(R u113 Z2518 113),Z6378,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z486,Z3568,Z7650,Z486⟩,⟨Z1254,Z4587,Z1254,Z1254⟩,⟨(R u103 Z2013 103),Z5464,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2750,Z6674,Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3738,(R Z7802 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),Z4815,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2170,Z5649,Z2170,Z2170⟩,⟨Z2866,Z6903,Z2866,Z2866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2889,(R Z7002 u108 108),(R u65 Z24 65)⟩,⟨(R u16 (R u15 Z783 15) 16),Z3814,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1502 29),Z4845,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2229,Z5713,Z2229,Z2229⟩⟩,⟨⟨(R Z193 u84 84),(R u126 Z3199 126),Z7492,(R Z193 u84 84)⟩,⟨(R u20 Z1007 20),Z4035,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1749,Z5001,Z1749,Z1749⟩,⟨(R u109 Z2409 109),Z6078,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z365,Z3375,Z7560,Z365⟩,⟨Z1193,Z4378,Z1193,Z1193⟩,⟨(R u45 Z1879 45),Z5139,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2557 113),Z6470,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z512,Z3632,(R Z7696 u92 92),Z512⟩,⟨Z1330,Z4679,Z1330,Z1330⟩,⟨Z2050,Z5520,Z2050,Z2050⟩,⟨(R Z2808 u39 39),Z6803,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 (R u124 Z2973 124) 126),(R Z7088 u108 108),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3849,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z4871,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2253,Z5749,Z2253,Z2253⟩⟩,⟨⟨Z267,(R Z3259 u125 125),Z7509,Z267⟩,⟨(R u93 Z1083 93),Z4084,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),Z5024,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2469,Z6182,Z2469,Z2469⟩⟩,⟨⟨Z395,Z3462,(R Z7584 u92 92),Z395⟩,⟨Z1210,Z4475,Z1210,Z1210⟩,⟨Z1937,Z5173,Z1937,Z1937⟩,⟨(R u113 Z2605 113),(R Z6531 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z560 u79 79),Z3674,(R Z7734 u108 108),(R Z560 u79 79)⟩,⟨Z1375,Z4740,Z1375,Z1375⟩,⟨Z2069,Z5572,Z2069,Z2069⟩,⟨(R u103 Z2830 103),Z6828,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3017,Z7209,(R u1 Z91 1)⟩,⟨(R Z932 u84 84),Z3886,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1604 u79 79),Z4915,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2315 109),Z5846,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z291,(R u124 Z3297 124),Z7525,Z291⟩,⟨Z1131,Z4143,Z1131,Z1131⟩,⟨Z1825,Z5093,Z1825,Z1825⟩,⟨(R u49 Z2505 49),Z6282,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z465,Z3530,(R (R Z7636 u92 92) u108 108),Z465⟩,⟨Z1236,Z4533,Z1236,Z1236⟩,⟨Z1969,Z5434,Z1969,Z1969⟩,⟨(R u124 Z2671 124),(R Z6602 u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z582 16),Z3719,Z7770,(R u16 Z582 16)⟩,⟨(R Z1410 u92 92),Z4764,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2145,Z5616,Z2145,Z2145⟩,⟨Z2851,Z6855,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3042,(R Z7313 u108 108),(R u65 Z130 65)⟩,⟨(R u20 Z991 20),Z4002,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4973,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2356 109),Z6010,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3320,Z7542,(R u103 Z333 103)⟩,⟨Z1154,Z4186,Z1154,Z1154⟩,⟨Z1847,Z5116,Z1847,Z1847⟩,⟨(R u49 Z2523 49),Z6387,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z492,Z3575,Z7654,Z492⟩,⟨(R u93 Z1281 93),Z4599,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),Z5474,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2763,Z6694,Z2763,Z2763⟩⟩,⟨⟨(R Z696 u13 13),Z3759,Z7808,(R Z696 u13 13)⟩,⟨(R u29 Z1479 29),Z4821,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2182,Z5658,Z2182,Z2182⟩,⟨Z2871,Z6949,Z2871,Z2871⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2877,Z6954,(R u1 Z5 1)⟩,⟨(R Z720 u80 80),Z3773,(R Z7819 u108 108),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),Z4829,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2187,Z5667,Z2187,Z2187⟩⟩,⟨⟨Z172,(R u124 Z3089 124),Z7318,Z172⟩,⟨(R u20 Z996 20),Z4014,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4981,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6030,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z353,Z3327,(R Z7547 u108 108),Z353⟩,⟨Z1170,Z4333,Z1170,Z1170⟩,⟨Z1856,Z5123,Z1856,Z1856⟩,⟨(R u49 Z2530 49),Z6414,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z500,Z3591,(R Z7667 u108 108),Z500⟩,⟨Z1304,Z4619,Z1304,Z1304⟩,⟨(R u103 Z2028 103),Z5494,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u126 Z2774 126),(R Z6753 u92 92),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u49 Z2895 49),(R Z7016 u108 108),(R u65 Z29 65)⟩,⟨(R u16 Z788 16),Z3822,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1527 93),Z4853,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2236 u108 108),Z5721,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),(R u126 (R Z3206 u125 125) 126),Z7497,(R u65 Z221 65)⟩,⟨(R u20 Z1014 20),Z4050,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1759,Z5007,Z1759,Z1759⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6114,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u16 Z370 16),Z3413,Z7570,(R u16 Z370 16)⟩,⟨Z1199,Z4404,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5147,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2578 49),Z6490,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u15 Z525 15),Z3641,(R (R Z7705 u92 92) u108 108),(R u15 Z525 15)⟩,⟨Z1353,Z4696,Z1353,Z1353⟩,⟨Z2056,Z5533,Z2056,Z2056⟩,⟨(R u103 Z2816 103),(R Z6811 u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R u124 Z2983 124) 126),Z7108,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3857,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z4893,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R Z2267 u60 60),Z5769,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z276,Z3272,(R Z7514 u92 92),Z276⟩,⟨Z1108,Z4103,Z1108,Z1108⟩,⟨(R u103 Z1809 103),Z5042,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2485 u80 80),(R Z6206 u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z403 u80 80),Z3471,Z7604,(R Z403 u80 80)⟩,⟨Z1215,Z4495,Z1215,Z1215⟩,⟨Z1947,Z5182,Z1947,Z1947⟩,⟨(R u113 Z2616 113),(R Z6542 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z568,Z3690,Z7743,Z568⟩,⟨Z1383,Z4747,Z1383,Z1383⟩,⟨Z2082,Z5594,Z2082,Z2082⟩,⟨Z2840,(R Z6833 u92 92),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3024 u60 60),(R Z7227 u92 92),(R u1 Z103 1)⟩,⟨Z962,Z3978,Z962,Z962⟩,⟨(R u16 Z1626 16),Z4956,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2322 109),Z5962,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z297,(R u126 (R u124 Z3303 124) 126),Z7530,Z297⟩,⟨Z1136,Z4155,Z1136,Z1136⟩,⟨Z1830,Z5101,Z1830,Z1830⟩,⟨(R u113 Z2511 113),(R Z6358 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z477,Z3538,(R Z7641 u92 92),Z477⟩,⟨Z1247,Z4539,Z1247,Z1247⟩,⟨Z1975,Z5449,Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z6626,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3727,Z7790,(R (R Z612 u80 80) u92 92)⟩,⟨(R u20 Z1418 20),Z4804,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2156,Z5633,Z2156,Z2156⟩,⟨Z2857,(R Z6868 u108 108),Z2857,Z2857⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2881,(R Z6975 u108 108),(R u1 Z12 1)⟩,⟨(R u16 (R u15 Z732 15) 16),Z3794,Z7835,(R u16 (R u15 Z732 15) 16)⟩,⟨(R u93 Z1491 93),Z4834,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2197,Z5688,Z2197,Z2197⟩⟩,⟨⟨Z180,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7352 u92 92),Z180⟩,⟨(R u20 Z1000 20),Z4024,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1729,Z4990,Z1729,Z1729⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6050,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z357,Z3337,(R Z7551 u108 108),Z357⟩,⟨Z1175,Z4347,Z1175,Z1175⟩,⟨(R Z1865 u108 108),Z5129,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2550 113),Z6430,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z504,Z3596,Z7680,Z504⟩,⟨Z1316,Z4656,Z1316,Z1316⟩,⟨Z2042,Z5510,Z2042,Z2042⟩,⟨(R u126 Z2778 126),(R Z6795 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2928 113),Z7054,(R u65 Z34 65)⟩,⟨(R u16 Z792 16),Z3826,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1531 93),Z4861,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2240 u108 108),Z5734,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z244,Z3211,(R Z7501 u92 92),Z244⟩,⟨(R u29 Z1050 29),Z4067,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1763,Z5014,Z1763,Z1763⟩,⟨(R u16 Z2450 16),(R Z6126 u92 92),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z382,Z3430,Z7575,Z382⟩,⟨Z1203,Z4447,Z1203,Z1203⟩,⟨Z1927,Z5156,Z1927,Z1927⟩,⟨(R u49 Z2588 49),(R Z6502 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z536,Z3647,(R Z7722 u92 92),Z536⟩,⟨(R Z1357 u92 92),Z4719,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u103 Z2060 103),Z5541,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2820,(R Z6818 u92 92),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z2987 124),Z7202,(R u65 Z68 65)⟩,⟨(R u20 Z898 20),Z3875,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z4906,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2302 45),Z5782,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z284,(R (R Z3287 u60 60) u62 62),(R Z7518 u92 92),Z284⟩,⟨Z1117,Z4130,Z1117,Z1117⟩,⟨Z1818,Z5050,Z1818,Z1818⟩,⟨(R u49 Z2491 49),Z6238,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3505,(R Z7617 u108 108),(R u1 Z408 1)⟩,⟨(R u20 Z1219 20),Z4518,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1954,Z5420,Z1954,Z1954⟩,⟨(R u20 Z2647 20),Z6562,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z574,Z3696,(R Z7750 u108 108),Z574⟩,⟨Z1401,Z4755,Z1401,Z1401⟩,⟨(R u109 Z2115 109),Z5603,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,Z6840,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3030 124),Z7285,(R u65 Z117 65)⟩,⟨Z982,Z3991,Z982,Z982⟩,⟨(R (R Z1653 u80 80) u92 92),Z4962,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2329,Z5982,Z2329,Z2329⟩⟩,⟨⟨(R u15 Z308 15),(R u124 Z3307 124),Z7534,(R u15 Z308 15)⟩,⟨Z1142,Z4167,Z1142,Z1142⟩,⟨Z1834,Z5106,Z1834,Z1834⟩,⟨(R u113 Z2515 113),Z6370,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z482,Z3563,(R Z7645 u108 108),Z482⟩,⟨Z1251,Z4556,Z1251,Z1251⟩,⟨(R u103 Z2009 103),Z5457,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2731 u125 125),(R Z6650 u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z3733,(R Z7798 u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u20 Z1430 20),Z4809,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2160,Z5639,Z2160,Z2160⟩,⟨Z2863,Z6880,Z2863,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2885,Z6992,(R u65 Z21 65)⟩,⟨(R u16 (R u15 Z780 15) 16),Z3801,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4840,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2211,Z5710,Z2211,Z2211⟩⟩,⟨⟨(R Z190 u84 84),(R u45 (R u29 Z3125 29) 45),Z7489,(R Z190 u84 84)⟩,⟨(R u20 Z1004 20),Z4031,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1735,Z4995,Z1735,Z1735⟩,⟨(R u45 Z2394 45),Z6066,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u16 Z362 16),Z3359,Z7555,(R u16 Z362 16)⟩,⟨Z1184,Z4352,Z1184,Z1184⟩,⟨(R Z1869 u108 108),Z5134,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2554 113),Z6458,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z509,Z3617,(R (R Z7690 u92 92) u108 108),Z509⟩,⟨Z1327,Z4672,Z1327,Z1327⟩,⟨Z2046,Z5515,Z2046,Z2046⟩,⟨Z2796,(R Z6799 u108 108),Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2946,Z7085,(R u1 Z39 1)⟩,⟨(R u16 Z796 16),Z3842,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4867,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2246,Z5742,Z2246,Z2246⟩⟩,⟨⟨Z262,Z3237,(R Z7505 u108 108),Z262⟩,⟨(R u93 Z1076 93),Z4079,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),Z5020,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u16 Z2454 16),Z6150,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z389,Z3455,(R (R Z7581 u92 92) u108 108),Z389⟩,⟨(R u20 Z1207 20),Z4452,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1934,Z5161,Z1934,Z1934⟩,⟨(R u113 Z2602 113),(R Z6518 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z547,Z3661,(R Z7729 u92 92),Z547⟩,⟨Z1368,Z4737,Z1368,Z1368⟩,⟨(R u103 Z2064 103),Z5554,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2827 103),(R Z6822 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z2991 126),Z7206,Z88⟩,⟨Z928,Z3883,Z928,Z928⟩,⟨(R u93 Z1590 93),Z4910,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5810,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z288,(R u126 Z3294 126),Z7522,Z288⟩,⟨Z1121,Z4135,Z1121,Z1121⟩,⟨Z1822,Z5090,Z1822,Z1822⟩,⟨(R u49 Z2496 49),(R Z6250 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3512,(R Z7633 u92 92),(R u65 Z447 65)⟩,⟨Z1230,Z4528,Z1230,Z1230⟩,⟨Z1963,Z5427,Z1963,Z1963⟩,⟨(R u124 Z2662 124),Z6582,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z578 16),Z3712,Z7761,(R u16 Z578 16)⟩,⟨(R Z1407 u92 92),Z4761,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2133,Z5611,Z2133,Z2133⟩,⟨Z2848,Z6848,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 Z3034 124),Z7310,(R u65 Z127 65)⟩,⟨(R Z986 u84 84),Z3996,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1657 u80 80) u92 92),Z4968,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u45 Z2334 45),Z5998,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z329,Z3317,(R Z7539 u108 108),Z329⟩,⟨Z1146,Z4174,Z1146,Z1146⟩,⟨Z1838,Z5111,Z1838,Z1838⟩,⟨(R u113 Z2519 113),Z6379,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z488,Z3569,Z7651,Z488⟩,⟨(R u29 Z1255 29),Z4593,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),Z5468,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2757,Z6678,Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3739,Z7803,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z4816,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2171,Z5653,Z2171,Z2171⟩,⟨Z2867,Z6918,Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2890,Z7008,(R u65 Z25 65)⟩,⟨(R u16 (R u15 Z784 15) 16),Z3816,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1503 29),Z4848,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2230,Z5716,Z2230,Z2230⟩⟩,⟨⟨Z194,(R u126 Z3201 126),Z7493,Z194⟩,⟨(R u20 Z1008 20),Z4036,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1751,Z5002,Z1751,Z1751⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6082,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z366,Z3376,Z7562,Z366⟩,⟨Z1195,Z4382,Z1195,Z1195⟩,⟨(R Z1894 u39 39),Z5141,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2558 113),Z6474,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3633,(R Z7697 u92 92),(R u15 Z518 15)⟩,⟨Z1333,Z4680,Z1333,Z1333⟩,⟨(R Z2051 u39 39),Z5521,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2809,Z6805,Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z2975 124),Z7089,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3850,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z4872,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2255,Z5754,Z2255,Z2255⟩⟩,⟨⟨Z268,(R Z3260 u125 125),Z7510,Z268⟩,⟨Z1091,Z4087,Z1091,Z1091⟩,⟨(R u103 Z1797 103),Z5028,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2475,Z6186,Z2475,Z2475⟩⟩,⟨⟨Z398,Z3463,(R Z7587 u92 92),Z398⟩,⟨Z1211,Z4487,Z1211,Z1211⟩,⟨Z1940,Z5174,Z1940,Z1940⟩,⟨(R u113 Z2612 113),Z6534,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z561 u79 79),Z3675,Z7735,(R Z561 u79 79)⟩,⟨Z1376,Z4741,Z1376,Z1376⟩,⟨Z2070,Z5577,Z2070,Z2070⟩,⟨Z2831,(R Z6829 u92 92),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3018,Z7210,(R u1 Z92 1)⟩,⟨(R Z933 u84 84),Z3892,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1606,Z4916,Z1606,Z1606⟩,⟨(R u109 Z2317 109),Z5859,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z293,Z3298,Z7526,Z293⟩,⟨Z1132,Z4146,Z1132,Z1132⟩,⟨Z1826,Z5095,Z1826,Z1826⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z466,Z3531,(R Z7637 u92 92),Z466⟩,⟨Z1237,Z4534,Z1237,Z1237⟩,⟨Z1971,Z5436,Z1971,Z1971⟩,⟨(R Z2677 u84 84),(R Z6603 u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z583 16),Z3722,Z7775,(R u16 Z583 16)⟩,⟨(R Z1411 u92 92),Z4767,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2147,Z5618,Z2147,Z2147⟩,⟨Z2852,(R Z6856 u108 108),Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z139,Z3051,Z7314,Z139⟩,⟨(R u20 Z992 20),Z4003,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4974,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),Z6014,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3323,Z7543,(R u103 Z336 103)⟩,⟨Z1155,Z4187,Z1155,Z1155⟩,⟨Z1848,Z5117,Z1848,Z1848⟩,⟨(R u49 Z2525 49),Z6398,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z496,Z3578,Z7659,Z496⟩,⟨(R u93 Z1286 93),Z4602,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2024 103),Z5476,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u126 Z2768 126),Z6702,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z714,Z3761,Z7810,Z714⟩,⟨(R u29 Z1481 29),Z4822,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2183 u108 108),Z5659,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2872,Z6950,Z2872,Z2872⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2878,Z6955,(R u1 Z8 1)⟩,⟨(R Z721 u80 80),Z3774,(R Z7825 u108 108),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),Z4831,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2188 u108 108),Z5668,(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z174,(R u124 (R Z3099 u108 108) 124),Z7324,Z174⟩,⟨(R u20 Z997 20),Z4015,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4984,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2362 109),Z6034,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z354,Z3328,(R Z7548 u108 108),Z354⟩,⟨Z1171,Z4334,Z1171,Z1171⟩,⟨Z1857,Z5126,Z1857,Z1857⟩,⟨(R u49 Z2532 49),Z6418,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z501,Z3593,(R Z7668 u108 108),Z501⟩,⟨Z1307,Z4651,Z1307,Z1307⟩,⟨(R u103 Z2029 103),Z5499,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u126 Z2775 126),(R Z6757 u108 108),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u49 Z2901 49),Z7029,(R u65 Z30 65)⟩,⟨(R u16 Z789 16),Z3823,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1528 93),Z4854,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2237 u108 108),Z5724,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),(R u126 (R Z3207 u125 125) 126),Z7498,(R u65 Z226 65)⟩,⟨(R u20 Z1015 20),Z4051,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1760,Z5008,Z1760,Z1760⟩,⟨Z2435,Z6115,Z2435,Z2435⟩⟩,⟨⟨(R u16 Z371 16),Z3417,(R Z7571 u108 108),(R u16 Z371 16)⟩,⟨Z1200,Z4422,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5151,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2579 49),(R Z6494 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u15 Z529 15),Z3642,(R Z7711 u92 92),(R u15 Z529 15)⟩,⟨(R Z1354 u92 92),Z4706,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u103 Z2057 103),Z5535,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2817,Z6812,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 (R u124 Z2984 124) 126),Z7114,(R u65 Z65 65)⟩,⟨Z883,Z3861,Z883,Z883⟩,⟨(R u29 Z1566 29),Z4894,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2268 u60 60),Z5770,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z277,Z3273,(R (R Z7515 u92 92) u108 108),Z277⟩,⟨Z1111,Z4104,Z1111,Z1111⟩,⟨(R u103 Z1810 103),Z5043,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6210,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z404 u80 80),Z3496,(R Z7605 u108 108),(R Z404 u80 80)⟩,⟨Z1216,Z4496,Z1216,Z1216⟩,⟨Z1948,Z5183,Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z6546,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z569,Z3691,Z7747,Z569⟩,⟨Z1385,Z4750,Z1385,Z1385⟩,⟨Z2083,Z5598,Z2083,Z2083⟩,⟨Z2841,(R Z6836 u92 92),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3026 124),(R (R Z7241 u92 92) u108 108),(R u1 Z104 1)⟩,⟨Z979,Z3979,Z979,Z979⟩,⟨Z1628,Z4957,Z1628,Z1628⟩,⟨(R u109 Z2324 109),Z5966,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z298,(R u126 Z3304 126),Z7531,Z298⟩,⟨Z1137,Z4156,Z1137,Z1137⟩,⟨Z1831,Z5102,Z1831,Z1831⟩,⟨(R u113 Z2512 113),(R Z6359 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z478,Z3539,(R Z7642 u92 92),Z478⟩,⟨(R Z1248 u84 84),Z4550,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1976,Z5450,Z1976,Z1976⟩,⟨(R u113 Z2713 113),(R Z6630 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3729,Z7793,(R (R Z613 u80 80) u108 108)⟩,⟨(R u20 Z1421 20),Z4806,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2157,Z5634,Z2157,Z2157⟩,⟨Z2859,Z6873,Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2882,(R Z6982 u92 92),(R u1 Z18 1)⟩,⟨(R u15 (R Z750 u13 13) 15),Z3795,Z7844,(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1493 93),Z4837,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2198,Z5698,Z2198,Z2198⟩⟩,⟨⟨Z182,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z7370 u108 108),Z182⟩,⟨(R u20 Z1001 20),Z4027,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1730,Z4991,Z1730,Z1730⟩,⟨(R u45 Z2383 45),Z6054,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u16 Z358 16),Z3339,Z7552,(R u16 Z358 16)⟩,⟨Z1179,Z4348,Z1179,Z1179⟩,⟨(R Z1866 u108 108),Z5131,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2551 113),Z6434,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z506,Z3613,Z7681,Z506⟩,⟨Z1321,Z4659,Z1321,Z1321⟩,⟨Z2043,Z5511,Z2043,Z2043⟩,⟨(R u126 Z2780 126),Z6796,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨Z35,(R u113 Z2933 113),Z7082,Z35⟩,⟨(R u16 Z793 16),Z3827,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1532 93),Z4862,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2241,Z5737,Z2241,Z2241⟩⟩,⟨⟨Z247,Z3216,Z7502,Z247⟩,⟨(R u29 Z1051 29),Z4071,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1765,Z5015,Z1765,Z1765⟩,⟨(R u16 Z2451 16),Z6130,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z383,Z3451,Z7577,Z383⟩,⟨Z1204,Z4448,Z1204,Z1204⟩,⟨Z1928,Z5158,Z1928,Z1928⟩,⟨(R u49 Z2589 49),(R (R Z6506 u92 92) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z541,Z3649,(R Z7723 u92 92),Z541⟩,⟨Z1358,Z4720,Z1358,Z1358⟩,⟨(R u103 Z2061 103),Z5546,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2821 103),Z6819,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z2988 124),Z7203,(R u65 Z69 65)⟩,⟨Z908,Z3880,Z908,Z908⟩,⟨(R u93 Z1580 93),Z4907,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2303 45),Z5797,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z285,(R u126 (R u124 Z3291 124) 126),(R Z7519 u92 92),Z285⟩,⟨Z1118,Z4131,Z1118,Z1118⟩,⟨Z1819,Z5053,Z1819,Z1819⟩,⟨(R u49 Z2492 49),Z6239,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3506,Z7622,(R u65 Z434 65)⟩,⟨(R u20 Z1220 20),Z4520,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1956,Z5421,Z1956,Z1956⟩,⟨(R Z2649 u60 60),Z6566,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z575,Z3707,(R Z7751 u108 108),Z575⟩,⟨Z1403,Z4756,Z1403,Z1403⟩,⟨(R u109 Z2116 109),Z5604,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2845,(R Z6841 u108 108),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3031 124),Z7307,(R u65 Z118 65)⟩,⟨(R Z983 u84 84),Z3992,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1654 u92 92),Z4965,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u45 Z2330 45),(R Z5986 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u15 Z314 15),(R u124 Z3308 124),Z7535,(R u15 Z314 15)⟩,⟨Z1143,Z4170,Z1143,Z1143⟩,⟨Z1835,Z5108,Z1835,Z1835⟩,⟨(R u113 Z2516 113),(R Z6374 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z483,Z3564,Z7646,Z483⟩,⟨(R Z1252 u84 84),Z4568,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2010 103),Z5459,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2734,Z6654,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z3735,(R Z7799 u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R Z1436 u60 60),Z4812,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2161,Z5643,Z2161,Z2161⟩,⟨Z2864,Z6882,Z2864,Z2864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2886,(R Z6994 u108 108),(R u65 Z22 65)⟩,⟨(R u16 (R u15 Z781 15) 16),Z3810,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨Z1500,Z4843,Z1500,Z1500⟩,⟨Z2212,Z5711,Z2212,Z2212⟩⟩,⟨⟨(R Z191 u84 84),(R u126 Z3195 126),(R Z7490 u92 92),(R Z191 u84 84)⟩,⟨(R u20 Z1005 20),Z4032,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1736,Z4997,Z1736,Z1736⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6070,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨Z363,Z3372,Z7556,Z363⟩,⟨Z1187,Z4354,Z1187,Z1187⟩,⟨(R Z1870 u108 108),Z5137,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2555 113),Z6462,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z510,Z3619,(R Z7691 u92 92),Z510⟩,⟨Z1328,Z4675,Z1328,Z1328⟩,⟨Z2047,Z5516,Z2047,Z2047⟩,⟨Z2802,Z6800,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z2967 u60 60) u62 62),Z7086,(R u1 Z40 1)⟩,⟨(R u16 Z797 16),Z3847,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4869,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2247,Z5743,Z2247,Z2247⟩⟩,⟨⟨Z263,Z3242,Z7506,Z263⟩,⟨(R u93 Z1077 93),Z4080,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z5022,Z1789,Z1789⟩,⟨(R u16 Z2455 16),Z6154,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z391,Z3456,(R Z7582 u92 92),Z391⟩,⟨(R u20 Z1208 20),Z4470,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1935,Z5164,Z1935,Z1935⟩,⟨(R u113 Z2603 113),(R Z6522 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z548,Z3671,(R Z7731 u92 92),Z548⟩,⟨Z1369,Z4738,Z1369,Z1369⟩,⟨(R u103 Z2065 103),Z5566,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2828,Z6823,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2999,Z7207,(R u1 Z89 1)⟩,⟨(R Z930 u84 84),Z3884,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1592 93),Z4911,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2313 109),Z5842,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z289,(R u124 Z3295 124),Z7523,Z289⟩,⟨Z1122,Z4136,Z1122,Z1122⟩,⟨Z1823,Z5091,Z1823,Z1823⟩,⟨(R u49 Z2498 49),Z6254,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z455,Z3527,(R Z7634 u92 92),Z455⟩,⟨Z1231,Z4531,Z1231,Z1231⟩,⟨Z1966,Z5432,Z1966,Z1966⟩,⟨(R u124 Z2665 124),Z6586,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z580,Z3716,Z7762,Z580⟩,⟨(R Z1408 u92 92),Z4762,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2136,Z5612,Z2136,Z2136⟩,⟨Z2849,(R Z6849 u108 108),Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3035 124),Z7311,(R u65 Z128 65)⟩,⟨Z988,Z3998,Z988,Z988⟩,⟨(R (R Z1658 u80 80) u92 92),Z4969,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u45 Z2336 45),(R Z6002 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3318,Z7540,(R u103 Z330 103)⟩,⟨Z1147,Z4175,Z1147,Z1147⟩,⟨Z1844,Z5114,Z1844,Z1844⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z489,Z3572,Z7652,Z489⟩,⟨(R u29 Z1260 29),Z4595,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2020 103),Z5469,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2759 u62 62),Z6682,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z671,Z3756,Z7804,Z671⟩,⟨(R u29 Z1474 29),Z4817,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2179,Z5654,Z2179,Z2179⟩,⟨Z2869,Z6946,Z2869,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2891,Z7010,(R u65 Z26 65)⟩,⟨(R u16 (R u15 Z785 15) 16),Z3817,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1505 29),Z4849,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2232,Z5718,Z2232,Z2232⟩⟩,⟨⟨(R u1 Z195 1),(R u126 Z3202 126),(R Z7494 u108 108),(R u1 Z195 1)⟩,⟨(R u20 Z1009 20),Z4046,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1752,Z5003,Z1752,Z1752⟩,⟨(R u109 Z2411 109),Z6086,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u16 Z367 16),Z3380,Z7563,(R u16 Z367 16)⟩,⟨Z1196,Z4395,Z1196,Z1196⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5142,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2575,Z6478,Z2575,Z2575⟩⟩,⟨⟨(R u15 Z519 15),Z3635,(R (R Z7698 u92 92) u108 108),(R u15 Z519 15)⟩,⟨Z1341,Z4691,Z1341,Z1341⟩,⟨(R Z2052 u39 39),Z5522,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2810 u39 39),Z6806,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z2976 124),Z7090,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3854,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z4885,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2260,Z5756,Z2260,Z2260⟩⟩,⟨⟨Z269,(R Z3261 u125 125),Z7511,Z269⟩,⟨Z1095,Z4088,Z1095,Z1095⟩,⟨(R u103 Z1798 103),Z5037,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2482 u108 108),(R Z6190 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z400 u80 80),Z3464,(R Z7590 u108 108),(R Z400 u80 80)⟩,⟨(R u20 Z1212 20),Z4491,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1943,Z5177,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6535,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z563 u79 79),Z3677,Z7740,(R Z563 u79 79)⟩,⟨Z1380,Z4744,Z1380,Z1380⟩,⟨Z2072,Z5580,Z2072,Z2072⟩,⟨(R u103 Z2832 103),(R Z6830 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3021 u60 60),Z7211,(R u1 Z99 1)⟩,⟨Z934,Z3974,Z934,Z934⟩,⟨(R u16 Z1623 16),Z4917,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2318 109),Z5865,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z294,Z3300,Z7527,Z294⟩,⟨Z1133,Z4147,Z1133,Z1133⟩,⟨Z1827,Z5096,Z1827,Z1827⟩,⟨(R u113 Z2507 113),Z6351,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z471,Z3533,(R Z7638 u92 92),Z471⟩,⟨Z1241,Z4535,Z1241,Z1241⟩,⟨Z1972,Z5438,Z1972,Z1972⟩,⟨Z2681,Z6606,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z584 16),Z3724,(R Z7776 u108 108),(R u16 Z584 16)⟩,⟨Z1414,Z4799,Z1414,Z1414⟩,⟨Z2150,Z5620,Z2150,Z2150⟩,⟨Z2854,Z6857,Z2854,Z2854⟩⟩⟩,⟨⟨⟨Z141,(R u124 Z3079 124),Z7315,Z141⟩,⟨(R u20 Z993 20),Z4006,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4975,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6018,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u103 Z342 103),Z3324,Z7544,(R u103 Z342 103)⟩,⟨Z1158,Z4314,Z1158,Z1158⟩,⟨Z1850,Z5120,Z1850,Z1850⟩,⟨(R u49 Z2527 49),Z6402,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z497,Z3579,(R Z7660 u108 108),Z497⟩,⟨(R u93 Z1287 93),Z4603,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2025 103),Z5477,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u126 Z2769 126),Z6717,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z715,Z3762,Z7811,Z715⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4826,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2184 u108 108),Z5662,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2873,Z6951,Z2873,Z2873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35542 ok35542)
