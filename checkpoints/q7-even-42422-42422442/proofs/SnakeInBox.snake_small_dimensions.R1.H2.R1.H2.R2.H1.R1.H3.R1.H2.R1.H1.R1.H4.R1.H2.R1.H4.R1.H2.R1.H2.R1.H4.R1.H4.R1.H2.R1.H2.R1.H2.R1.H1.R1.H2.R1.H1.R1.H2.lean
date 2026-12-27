import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658002029) (lf 8707754993589701623822) (lf 57349)) (node (lf 101715094446217) (lf 7822230214356251344912) (lf 101715094446217) (lf 101715094446217)) (node (lf 65424767508503) (lf 100067101294636) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 882790749182656534) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 40134926082057) (lf 3293463) (lf 134152230699056) (lf 40134926082057)) (node (lf 127004935774343) (lf 98966247473176) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564851) (lf 105565196386356) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1153012774474874918) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 9445624769733565399078) (lf 9961448974183116652550)) (node (lf 59926672416811) (lf 109961632350236) (lf 59926672416811) (lf 59926672416811)) (node (lf 1153027620231151800) (lf 116561923440716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 5460875831733246869512) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605713) (lf 9371900839435329765406) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679437) (lf 1130531059214909452) (lf 1679437) (lf 1679437)) (node (lf 130307833233612) (lf 9445795890026731372552) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 2483101701) (lf 2105473) (lf 127553281785876) (lf 2483101701)) (node (lf 85837127663780156267462668) (lf 7896107262643771342864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 135801968418983) (lf 9371900847131911159852) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 16845766704) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 6198790635083801870468) (lf 3522847) (lf 135253084520516) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 116558433779736) (lf 31338833174537) (lf 31338833174537)) (node (lf 4094074909) (lf 7527136373262611120182) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 1130511270958104632) (lf 8523604055) (lf 8523604055))) (node (node (lf 6420178585566483398790) (lf 3375457) (lf 9445624775231123537968) (lf 6420178585566483398790)) (node (lf 103915728511141) (lf 139648446742556) (lf 103915728511141) (lf 103915728511141)) (node (lf 1026937276696404100) (lf 2080894) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927719) (lf 7305577260705321746440) (lf 7449927719) (lf 7449927719))) (node (node (lf 17044108140563) (lf 6715299469142098378768) (lf 17044108140563) (lf 17044108140563)) (node (lf 864788446912544936) (lf 6715398561528040243240) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1663175) (lf 1130494775464869902) (lf 1663175) (lf 1663175)) (node (lf 16040911023) (lf 108861046964236) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13221666949) (lf 3227907) (lf 134150485868566) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 6346382606463792283672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 31339772715033) (lf 7822239238048180518958) (lf 31339772715033) (lf 31339772715033)) (node (lf 123159665344712) (lf 16510050422) (lf 123159665344712) (lf 123159665344712))) (node (node (lf 42333143965709) (lf 3506479) (lf 135255903092846) (lf 42333143965709)) (node (lf 128104447402149) (lf 7084306414808068325404) (lf 128104447402149) (lf 128104447402149)) (node (lf 4228309039) (lf 1490998) (lf 4228309039) (lf 4228309039)) (node (lf 1585337444088922204) (lf 1071964473856475204) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 11879456911) (lf 3309929) (lf 9003083072441500418116) (lf 11879456911)) (node (lf 61026184060971) (lf 94568603549726) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259987013) (lf 828747552714588168) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273269289) (lf 135249057988616) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 118208171548823) (lf 6346391609265000529936) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638579237) (lf 105564391079976) (lf 31339638579237) (lf 31339638579237)) (node (lf 1646737) (lf 1152999578522574862) (lf 1646737) (lf 1646737)) (node (lf 7852433461) (lf 9445804899425009385484) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11208302727) (lf 3178765) (lf 135250937036836) (lf 11208302727)) (node (lf 125906229436549) (lf 92369177608216) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115288604825) (lf 7896161322331974303790) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810587) (lf 1153059504323035172) (lf 1810587) (lf 1810587))) (node (node (lf 112710479093893) (lf 3506491) (lf 9445615761434799013924) (lf 112710479093893)) (node (lf 128105521160329) (lf 7084360458003596869660) (lf 128105521160329) (lf 128105521160329)) (node (lf 1581121) (lf 9371909865326282195008) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1071984265065775208) (lf 1990887) (lf 1990887))) (node (node (lf 29139004465171) (lf 3539315) (lf 9445840982098098176110) (lf 29139004465171)) (node (lf 131403384938639) (lf 7379517371482252951582) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490495625) (lf 698136016963354636) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 6789194527430081380360) (lf 1925227) (lf 1925227))) (node (node (lf 7896026205551422750854) (lf 6715389541134645952528) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 7084333445201925619756) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1130512368053829652) (lf 1744981) (lf 1744981)) (node (lf 113039213249465437307715638) (lf 134149948997646) (lf 113039213249465437307715638) (lf 113039213249465437307715638))))) (node (node (node (node (lf 155655) (lf 2089087) (lf 9003074035555431710734) (lf 155655)) (node (lf 828746454143238280) (lf 7084369458605781860368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123407855638) (lf 7822284272944942678060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 1044920335768289302) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 79791760605869319544422404) (lf 3490073) (lf 108863999754296) (lf 79791760605869319544422404)) (node (lf 1035927981531660455) (lf 100065759117336) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1466539) (lf 109963242962996) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 1130511270421233712) (lf 6241755165) (lf 6241755165))) (node (node (lf 96216999387271) (lf 3244363) (lf 9445795906519405789222) (lf 96216999387271)) (node (lf 59926672416805) (lf 7896125283639350624284) (lf 59926672416805) (lf 59926672416805)) (node (lf 1613893) (lf 1671244) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 6124958618387998687240) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136316053) (lf 3473789) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215908654132547092496) (lf 123155906297886) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12249124504285601153036) (lf 1130534357749841932) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1067481769849749676) (lf 9076897037348888281096) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630618117) (lf 8657838145) (lf 8707601874500905631764) (lf 4630618117)) (node (lf 990895282651873420) (lf 112159850332176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 16845930564) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7379454317793767399558) (lf 3260709) (lf 130855172161606) (lf 7379454317793767399558)) (node (lf 26940786647049) (lf 1245208) (lf 26940786647049) (lf 26940786647049)) (node (lf 499741) (lf 105565330604086) (lf 499741) (lf 499741)) (node (lf 1843423) (lf 1130531062167699512) (lf 1843423) (lf 1843423))) (node (node (lf 26939175854089) (lf 3490145) (lf 9445831940813982957616) (lf 26939175854089)) (node (lf 130304007577741) (lf 6641584558137745408030) (lf 130304007577741) (lf 130304007577741)) (node (lf 1468229559387750471) (lf 1130481580922486792) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040927463) (lf 6124994647185017716744) (lf 16040927463) (lf 16040927463))) (node (node (lf 30238650327059) (lf 83572547584016) (lf 30238650327059) (lf 30238650327059)) (node (lf 864788446778294416) (lf 95668786282536) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1958087) (lf 882790748645785614) (lf 1958087) (lf 1958087)) (node (lf 7986913395) (lf 135249326424076) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1006706695) (lf 3326211) (lf 8707655918795945803798) (lf 1006706695)) (node (lf 10773348927599370633253) (lf 7526974227183351070744) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 35737953443865) (lf 9371765740242601426990) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159665246360) (lf 747687708499165220) (lf 123159665246360) (lf 123159665246360))) (node (node (lf 81000834017446539126980612) (lf 3309873) (lf 140753998184566) (lf 81000834017446539126980612)) (node (lf 101716168335497) (lf 7084324429206577840156) (lf 101716168335497) (lf 101716168335497)) (node (lf 8523341871) (lf 109964048269376) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 1130538759554515012) (lf 1843423) (lf 1843423))) (node (node (lf 11879456905) (lf 3195245) (lf 9445777909713082318918) (lf 11879456905)) (node (lf 61026184060943) (lf 7379481342685233922078) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512069) (lf 891797947497889800) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 7305649318299359805448) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615985488019) (lf 86871082516496) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538930286629) (lf 109962437656616) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101141137) (lf 10403086356) (lf 15101141137) (lf 15101141137)) (node (lf 134706416615636) (lf 7231799294908138962958) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13355835527) (lf 3162383) (lf 107763280150566) (lf 13355835527)) (node (lf 1026919682362613892) (lf 7527046284777389129752) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 864792845361676440) (lf 117659421818926) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826971) (lf 1130504672680280102) (lf 1826971) (lf 1826971))) (node (node (lf 7527046280383705464964) (lf 3408193) (lf 9003074047650059616292) (lf 7527046280383705464964)) (node (lf 8560118005452542083208) (lf 7084369465202851627036) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 11806492703664705601592) (lf 139650862661696) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315726437) (lf 1108013062084804712) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004465157) (lf 3309941) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715651726) (lf 7527136360068471586846) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1908937) (lf 10403020812) (lf 1908937) (lf 1908937)) (node (lf 15906726091) (lf 8560117987306438590472) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301641) (lf 7822194185559232315408) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702322458773) (lf 95669054717996) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200348022960848916) (lf 1071941933398343700) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204310323415) (lf 9445471634152094990350) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 1204357) (lf 14093889002892771967038) (lf 9076897040647423164430) (lf 1204357)) (node (lf 1286299) (lf 100065222246416) (lf 1286299) (lf 1286299)) (node (lf 101717107957911) (lf 9371810775139363586092) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134471) (lf 1130534358420930582) (lf 14430134471) (lf 14430134471))) (node (node (lf 92918464454791) (lf 3473693) (lf 134152767569976) (lf 92918464454791)) (node (lf 1384489) (lf 9371810764144247308312) (lf 1384489) (lf 1384489)) (node (lf 2056363) (lf 112162266251316) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1130531061630828592) (lf 14832804045) (lf 14832804045))) (node (node (lf 11745239183) (lf 3277139) (lf 8707691961886615994416) (lf 11745239183)) (node (lf 90673421184014633310388236) (lf 7896161312436369653788) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 11953940565911115702276) (lf 1736788) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9003074085041038983332) (lf 8707502788712033533960) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783081) (lf 6420241649148895789096) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832738501) (lf 1130538755796418572) (lf 14832738501) (lf 14832738501)) (node (lf 69826438291503) (lf 81373255860236) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 9463472261) (lf 141304291655872) (lf 90170020102166) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 116557896908816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9076653869361651826838) (lf 6715425586424339398702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430150809) (lf 16846225512) (lf 14430150809) (lf 14430150809))) (node (node (lf 5033287691) (lf 3211559) (lf 129757942218856) (lf 5033287691)) (node (lf 57727112224777) (lf 6715326497336932417564) (lf 57727112224777) (lf 57727112224777)) (node (lf 12685058221) (lf 7896125297933001785398) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1130537659237564472) (lf 17114587351) (lf 17114587351))) (node (node (lf 1225005488064806924) (lf 3195235) (lf 8707755016679445807160) (lf 1225005488064806924)) (node (lf 8707709976289488486564) (lf 7822176178857304195102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1468229559387742214) (lf 10402988040) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577847527) (lf 91268592222216) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546408279848181778) (lf 6641530507245635469328) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12282405043) (lf 98967321215016) (lf 12282405043) (lf 12282405043)) (node (lf 1958031) (lf 1044920335231418382) (lf 1958031) (lf 1958031)) (node (lf 16577880275) (lf 8707610877302113878028) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 91270471270436) (lf 1543626759)) (node (lf 99517413531813) (lf 6198817661073102192664) (lf 99517413531813) (lf 99517413531813)) (node (lf 101717107974313) (lf 105564793733166) (lf 101717107974313) (lf 101717107974313)) (node (lf 778315) (lf 891802896575283236) (lf 778315) (lf 778315))) (node (node (lf 112710479093899) (lf 3424567) (lf 9002758795676143108132) (lf 112710479093899)) (node (lf 97318121808009) (lf 94568469331996) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953575583) (lf 112163071557696) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1130533262130511942) (lf 843877) (lf 843877))) (node (node (lf 10134659219) (lf 3342701) (lf 9076897071433748742214) (lf 10134659219)) (node (lf 91277957943850287122169870) (lf 95668115193886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1646791) (lf 1130533257969762312) (lf 1646791) (lf 1646791)) (node (lf 128108608430249) (lf 9445471630853560107016) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 118208171532423) (lf 6420223621556246741008) (lf 118208171532423) (lf 118208171532423)) (node (lf 64324987297813) (lf 116559507521576) (lf 64324987297813) (lf 64324987297813)) (node (lf 12470512451469814947858) (lf 1130494775867523092) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1103514964915290292) (lf 91268994875406) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7305658333200028598407) (lf 3457297) (lf 130853024677926) (lf 7305658333200028598407)) (node (lf 10846928735012546469894) (lf 9371720692151699734552) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 516147) (lf 139649654702126) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 1130512369261789222) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 3547567) (lf 8560081975002093977638) (lf 1171471)) (node (lf 11745468587) (lf 9371765730346996776988) (lf 11745468587) (lf 11745468587)) (node (lf 106115691389105) (lf 9371900862525073948744) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852630117) (lf 1130537662727225452) (lf 7852630117) (lf 7852630117))) (node (node (lf 83418980840614172431630340) (lf 3228023) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 26941189365801) (lf 105563719991326) (lf 26941189365801) (lf 26941189365801)) (node (lf 1663051) (lf 792718755963994124) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9445615746041636225032) (lf 1941613) (lf 1941613))) (node (node (lf 1261038683667218440) (lf 6715398548333900709904) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9002839869819446395028) (lf 7822230229749414133804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 1153059503249293332) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050111280365750) (lf 8560081961807954444302) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 80273610948740) (lf 9445881521099734106302) (lf 91269397528596) (lf 80273610948740)) (node (lf 1286173) (lf 7822284257551779889168) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 112161729380396) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038103) (lf 16845668388) (lf 14967038103) (lf 14967038103))) (node (node (lf 92918464454789) (lf 3408159) (lf 127556503011396) (lf 92918464454789)) (node (lf 57727112241189) (lf 112160387203096) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362575917) (lf 1474612) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1130537658700693552) (lf 1826911) (lf 1826911))) (node (node (lf 96217938911367) (lf 3424599) (lf 9002893910262034235440) (lf 96217938911367)) (node (lf 97318390292645) (lf 117658213859356) (lf 97318390292645) (lf 97318390292645)) (node (lf 125907840311429) (lf 139652339056726) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274567) (lf 9445372551661757775880) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230218758660702340) (lf 3539327) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318390276241) (lf 94569274638376) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832738445) (lf 10403037198) (lf 14832738445) (lf 14832738445)) (node (lf 140203773485231) (lf 91268860657676) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 10000375941) (lf 3162371) (lf 107762206408726) (lf 10000375941)) (node (lf 855771350710796430) (lf 1179664) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 31339772813353) (lf 98967723868206) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101239497) (lf 16846274670) (lf 15101239497) (lf 15101239497))) (node (node (lf 11476787339) (lf 3326247) (lf 140753058660456) (lf 11476787339)) (node (lf 57728185999369) (lf 86871887822876) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592311) (lf 9371900852629469298742) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 1130512371275055172) (lf 17114587295) (lf 17114587295))) (node (node (lf 97316511015053) (lf 3178857) (lf 9445624786226239815748) (lf 97316511015053)) (node (lf 8707709976289488437388) (lf 6420241643651337650206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430036103) (lf 747682759421771784) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 108860778528776) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615582834835) (lf 85771570872336) (lf 100615582834835) (lf 100615582834835)) (node (lf 16308953267) (lf 100066832859176) (lf 16308953267) (lf 16308953267)) (node (lf 1679561) (lf 1130534357884059662) (lf 1679561) (lf 1679561)) (node (lf 2007157) (lf 9445561705045130936332) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764917767) (lf 3227913) (lf 108862657576996) (lf 4764917767)) (node (lf 125906229469349) (lf 86871619387416) (lf 125906229469349) (lf 125906229469349)) (node (lf 101717107875993) (lf 109962840309806) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827037) (lf 1062939682415673380) (lf 1827037) (lf 1827037))) (node (node (lf 95118293082253) (lf 3359035) (lf 9002803831672416895012) (lf 95118293082253)) (node (lf 128104447385737) (lf 7895990175650529263644) (lf 128104447385737) (lf 128104447385737)) (node (lf 17114325175) (lf 116561118134336) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 1130537660177088582) (lf 1892581) (lf 1892581))) (node (node (lf 14161207443) (lf 3285391) (lf 9003083094431732973676) (lf 14161207443)) (node (lf 131403519221927) (lf 98966650126366) (lf 131403519221927) (lf 131403519221927)) (node (lf 13490512009) (lf 1130537656016338952) (lf 13490512009) (lf 13490512009)) (node (lf 1049465172316979368) (lf 8560036922513145774088) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7895918115861830975622) (lf 92368640737296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 139649252048936) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 1130504671472320532) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260727) (lf 108861181181966) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 40133315338247) (lf 3277077) (lf 108863462883376) (lf 40133315338247)) (node (lf 10847144912193109417990) (lf 95667712540696) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1548467) (lf 100067638165556) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1071947981182058534) (lf 6510321749) (lf 6510321749))) (node (node (lf 25840603750411) (lf 3293509) (lf 8560118003799113007142) (lf 25840603750411)) (node (lf 15772016811) (lf 105563585773596) (lf 15772016811) (lf 15772016811)) (node (lf 141300197728441) (lf 1638472) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 1130538762775740532) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339626131) (lf 3342711) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941189333009) (lf 112160789856286) (lf 26941189333009) (lf 26941189333009)) (node (lf 15772262603) (lf 1130511268005314572) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 9076689871766028861448) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268893333) (lf 95667175669776) (lf 10268893333) (lf 10268893333)) (node (lf 31339772796951) (lf 7084369473998944649260) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443416773) (lf 1130494776001740822) (lf 16443416773) (lf 16443416773)) (node (lf 9372058511608756486326) (lf 9445561706144642564110) (lf 9372058511608756486326) (lf 9372058511608756486326)))))) (node (node (node (node (node (lf 90117) (lf 1711438234930348092) (lf 9002902898769591320590) (lf 90117)) (node (lf 10268876937) (lf 98965710602256) (lf 10268876937) (lf 10268876937)) (node (lf 65424633159703) (lf 100067101294636) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 1130511268676403222) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 79790579942186610048679940) (lf 3326231) (lf 135251742343216) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 7084369463003828371480) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564843) (lf 105565196386356) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 828759098861748272) (lf 761941) (lf 761941))) (node (node (lf 87420906365067) (lf 3260743) (lf 9445777892120896274470) (lf 87420906365067)) (node (lf 59926403964965) (lf 109961632350236) (lf 59926403964965) (lf 59926403964965)) (node (lf 1153027620231151792) (lf 9371900864724097204300) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241445) (lf 5534662808028219293704) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416572945) (lf 117658348077086) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928551661581) (lf 1062934733606715404) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233580) (lf 9003083039456151584776) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 4630585349) (lf 8658083937) (lf 129752305074196) (lf 4630585349)) (node (lf 846763051944411276) (lf 109960827043856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015642742935) (lf 117659287601196) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 12349300792) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 7379382255801213173892) (lf 3178789) (lf 140750642741316) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 9371900836136794882072) (lf 57728185999399) (lf 57728185999399)) (node (lf 499765) (lf 7822284278442500816950) (lf 499765) (lf 499765)) (node (lf 6376054815) (lf 891813891691561016) (lf 6376054815) (lf 6376054815))) (node (node (lf 1187857) (lf 3408225) (lf 9003074054247129382960) (lf 1187857)) (node (lf 97318390243469) (lf 139648446742556) (lf 97318390243469) (lf 97318390243469)) (node (lf 1026937276964839556) (lf 698134917183275016) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798663) (lf 8707529810309797806088) (lf 7986798663) (lf 7986798663))) (node (node (lf 30238650343447) (lf 7084234350616960499728) (lf 30238650343447) (lf 30238650343447)) (node (lf 797232803100295312) (lf 7084333443002902364200) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1958091) (lf 792718756098211854) (lf 1958091) (lf 1958091)) (node (lf 17114718383) (lf 127552744914956) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 13221798021) (lf 3260675) (lf 135249997512726) (lf 13221798021)) (node (lf 1351717) (lf 6715317487938654404632) (lf 1351717) (lf 1351717)) (node (lf 35737953542185) (lf 7896026214343152943150) (lf 35737953542185) (lf 35737953542185)) (node (lf 1008923978503880856) (lf 16846340214) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 42334217707533) (lf 3178801) (lf 140753461313646) (lf 42334217707533)) (node (lf 101716705222823) (lf 92369446043676) (lf 101716705222823) (lf 101716705222823)) (node (lf 4228309023) (lf 139650191573046) (lf 4228309023) (lf 4228309023)) (node (lf 1585337444088922204) (lf 1130534361507938372) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 97316510998665) (lf 3342697) (lf 9445804930211334963268) (lf 97316510998665)) (node (lf 26941189316623) (lf 9371720695450234617886) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 1130504670667014152) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139051561) (lf 140746616209416) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 100615582834823) (lf 6420178585559972954128) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339638579221) (lf 105564391079976) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843345) (lf 1153059502846640142) (lf 1843345) (lf 1843345)) (node (lf 13724904574675183108148) (lf 9076897039547911536652) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13355786375) (lf 3195149) (lf 140748495257636) (lf 13355786375)) (node (lf 810742502202318980) (lf 92369177608216) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 864792845495992472) (lf 116559910174766) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 792724804284579878) (lf 1827027) (lf 1827027))) (node (node (lf 112711552835717) (lf 3522875) (lf 8707755005684329529380) (lf 112711552835717)) (node (lf 6789194545579406164104) (lf 7379508363183486566428) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 70922862534705) (lf 123158187999296) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990891) (lf 1130534363923857512) (lf 1990891) (lf 1990891))) (node (node (lf 29139004497941) (lf 3178869) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010555477762724118670) (lf 100066161770526) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15638012101) (lf 698139315498287116) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 8560081958509419560968) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253401) (lf 7084324422609508073488) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 7527055302971760164908) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045637) (lf 1044920335634071572) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310421719) (lf 135249460641806) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1161938600137375748) (lf 70927023792239) (lf 9445795893325266255886) (lf 1161938600137375748)) (node (lf 1269787) (lf 7379517363785671557136) (lf 1269787) (lf 1269787)) (node (lf 93696104703966975552176150) (lf 7896071249239915102252) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 1130531059885998102) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 79791760605869320014209030) (lf 3375389) (lf 127555697705016) (lf 79791760605869320014209030)) (node (lf 1035923583082487942) (lf 7822284261949826400280) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1466523) (lf 9371846808334429126708) (lf 1466523) (lf 1466523)) (node (lf 761885) (lf 891809493645049904) (lf 761885) (lf 761885))) (node (node (lf 9731956871) (lf 3391821) (lf 9445804913718660546598) (lf 9731956871)) (node (lf 59926672416781) (lf 112160655638556) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734412161093) (lf 139651667968076) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 6493893499862860808200) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339626117) (lf 3506557) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318524526761) (lf 1294366) (lf 97318524526761) (lf 97318524526761)) (node (lf 13758980293) (lf 1098963530625744908) (lf 13758980293) (lf 13758980293)) (node (lf 130307430383788) (lf 9445831918823750402056) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 2483200005) (lf 141304358772929) (lf 9002803822876323872788) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 112159850332176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9076653869361651925158) (lf 1409068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 13288824902) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7379454317793767399556) (lf 3309861) (lf 134153707094086) (lf 7379454317793767399556)) (node (lf 57727649128485) (lf 139648178307096) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953559221) (lf 9371810780636921724982) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 1130533261190987832) (lf 17114603743) (lf 17114603743))) (node (node (lf 26939175837705) (lf 3514795) (lf 9445840948013237714992) (lf 26939175837705)) (node (lf 130304812884133) (lf 6715371534432717832222) (lf 130304812884133) (lf 130304812884133)) (node (lf 1468220762355195910) (lf 698139315229851656) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577798375) (lf 7305586267904576503816) (lf 16577798375) (lf 16577798375))) (node (node (lf 47830836371475) (lf 9371630615761105649680) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466419) (lf 95668786282536) (lf 1466419) (lf 1466419)) (node (lf 1630351) (lf 1130511268139532302) (lf 1630351) (lf 1630351)) (node (lf 13651122103080490516530) (lf 140746884644876) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 9445525681745670045718) (lf 1543577607)) (node (lf 10773348923201055662084) (lf 85772107743256) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 11511025036863824265240) (lf 7527136368864564609070) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123159531028632) (lf 792723704772952100) (lf 123159531028632) (lf 123159531028632))) (node (node (lf 86321394720907) (lf 3195187) (lf 6494001601647080685604) (lf 86321394720907)) (node (lf 128105521160359) (lf 7527046286976412385308) (lf 128105521160359) (lf 128105521160359)) (node (lf 8523341855) (lf 109964048269376) (lf 8523341855) (lf 8523341855)) (node (lf 1843421) (lf 1153059506470518852) (lf 1843421) (lf 1843421))) (node (node (lf 792713258540826760) (lf 3244397) (lf 9003074066341757288518) (lf 792713258540826760)) (node (lf 25841409253391) (lf 7527055295275178770462) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490512069) (lf 1130512367248523272) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 8560027915313891016712) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118208171532435) (lf 86871082516496) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638464533) (lf 109962437656616) (lf 31339638464533) (lf 31339638464533)) (node (lf 123158994157712) (lf 16845537300) (lf 123158994157712) (lf 123158994157712)) (node (lf 134706416615604) (lf 7305586271203111387150) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 11208417415) (lf 3211535) (lf 108862791794726) (lf 11208417415)) (node (lf 1026919682631049348) (lf 7822194189957278826520) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 516157) (lf 9371909855430677545006) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 882796796832153638) (lf 1728715) (lf 1728715))) (node (node (lf 7527046286980976582794) (lf 3440961) (lf 9445795905419894161444) (lf 7527046286980976582794)) (node (lf 8560118009301034123400) (lf 7822239228152575868956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11806492703664705601584) (lf 112163608428616) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852597349) (lf 1130538761970434152) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190509573) (lf 3342709) (lf 46731190509573) (lf 46731190509573)) (node (lf 8781505959783715618958) (lf 7822284265248361283614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1646729) (lf 738675560435449868) (lf 1646729) (lf 1646729)) (node (lf 15906726059) (lf 8707691939896383438856) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759285257) (lf 94567664025616) (lf 31337759285257) (lf 31337759285257)) (node (lf 6936804533563976614036) (lf 9371729710346070769708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 1130537656821645332) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310323383) (lf 6494001589552452780046) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1138823) (lf 141304358953199) (lf 9445831922122285285390) (lf 1138823)) (node (lf 1302683) (lf 9371765723749927010320) (lf 1302683) (lf 1302683)) (node (lf 135802102669491) (lf 109962706092076) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650899) (lf 1130537656955863062) (lf 16577650899) (lf 16577650899))) (node (node (lf 110510650499207) (lf 3490077) (lf 135252279214136) (lf 110510650499207)) (node (lf 26940786663461) (lf 7822320290746845429784) (lf 26940786663461) (lf 26940786663461)) (node (lf 2056347) (lf 117659824472116) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 1130533260654116912) (lf 14832803997) (lf 14832803997))) (node (node (lf 96217938911371) (lf 3391829) (lf 9002839867066505691184) (lf 96217938911371)) (node (lf 90673421238059478307651596) (lf 116558702215196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117111747322053) (lf 139652204838996) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 8781289765007005958152) (lf 1892455) (lf 1892455))) (node (node (lf 6641530511650192507012) (lf 3408255) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524493969) (lf 7084324435803647606824) (lf 97318524493969) (lf 97318524493969)) (node (lf 15906480325) (lf 698139315632504846) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538450182190) (lf 7231790286609372577804) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 10000343173) (lf 141304291655872) (lf 91269531746326) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 9371900831738748370960) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9076653868811560468630) (lf 7084360467899201519662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255881) (lf 15838961772) (lf 15101255881) (lf 15101255881))) (node (node (lf 9597722763) (lf 3227943) (lf 130857453863016) (lf 9597722763)) (node (lf 31339370061833) (lf 7084261378811794538524) (lf 31339370061833) (lf 31339370061833)) (node (lf 12685058205) (lf 112162400469046) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 1130538758749208632) (lf 14967038111) (lf 14967038111))) (node (node (lf 1225005488064806920) (lf 3228003) (lf 9002902921859335503928) (lf 1225005488064806920)) (node (lf 8707655931444491223180) (lf 92369580261406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430052551) (lf 16845438984) (lf 14430052551) (lf 14430052551)) (node (lf 16040911047) (lf 96766150443016) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546404981246148614) (lf 6715317483540607893520) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 98967321215016) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 1130531059349127182) (lf 16040681615) (lf 16040681615)) (node (lf 16577880243) (lf 9445480640251838119948) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 96768029491236) (lf 2617368583)) (node (lf 95119098552453) (lf 6420178589958019465240) (lf 95119098552453) (lf 95119098552453)) (node (lf 101717107974297) (lf 105564793733166) (lf 101717107974297) (lf 101717107974297)) (node (lf 778267) (lf 1130512369127571492) (lf 778267) (lf 778267))) (node (node (lf 112711552835723) (lf 3178809) (lf 9445480653445977653284) (lf 112711552835723)) (node (lf 128104984289445) (lf 9371720694350722990108) (lf 128104984289445) (lf 128104984289445)) (node (lf 17114341567) (lf 9371864829330008408128) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 1071965573368102982) (lf 876647) (lf 876647))) (node (node (lf 12013707411) (lf 3162479) (lf 9445831952908610863174) (lf 12013707411)) (node (lf 97318524510375) (lf 9371729702649489375262) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012103) (lf 1071941932593037320) (lf 15638012103) (lf 15638012103)) (node (lf 128108474212521) (lf 6494001586253917896712) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 118209782210711) (lf 6715371526736136437776) (lf 118209782210711) (lf 118209782210711)) (node (lf 93089501971846011145191444) (lf 116559507521576) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 792718756500865044) (lf 14430150867) (lf 14430150867)) (node (lf 134705476960436) (lf 96766553096206) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 1122313) (lf 3490065) (lf 135251071254566) (lf 1122313)) (node (lf 10847144912193109426215) (lf 6641611576436974796824) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 516139) (lf 139649654702126) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1044926383417786406) (lf 1663131) (lf 1663131))) (node (node (lf 17043571204107) (lf 3178821) (lf 8707655927592038826022) (lf 17043571204107)) (node (lf 11611234443) (lf 7822284264148849655836) (lf 11611234443) (lf 11611234443)) (node (lf 141300197744825) (lf 117661166649416) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 1130537662861443182) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622125) (lf 9371810767442782191646) (lf 35737416622125) (lf 35737416622125)) (node (lf 7181279307) (lf 828747552983023628) (lf 7181279307) (lf 7181279307)) (node (lf 7315742797) (lf 8707754990291166740488) (lf 7315742797) (lf 7315742797))) (node (node (lf 1261038683667202056) (lf 7084333429808762830864) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9002857884217955877012) (lf 98967589650476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 10403102742) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050111280234678) (lf 8707655914397899292686) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1089541) (lf 9445881521099733975230) (lf 101165002326036) (lf 1089541)) (node (lf 10478164980977407000588) (lf 105562780467216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 135802102669479) (lf 7896161321232462676012) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650887) (lf 11141341222) (lf 16577650887) (lf 16577650887))) (node (node (lf 92919001325701) (lf 3440927) (lf 129755526299716) (lf 92919001325701)) (node (lf 31339370061863) (lf 112160387203096) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362575901) (lf 139650057355316) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 1130538758212337712) (lf 6510338135) (lf 6510338135))) (node (node (lf 10671480967) (lf 3490135) (lf 9445615768031868780592) (lf 10671480967)) (node (lf 97318390292621) (lf 117658213859356) (lf 97318390292621) (lf 97318390292621)) (node (lf 1026937276964864197) (lf 139652339056726) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047274535) (lf 81372987424776) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230220957683957892) (lf 5756068777307456864272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766673) (lf 94569274638376) (lf 106114751766673) (lf 106114751766673)) (node (lf 15906480269) (lf 16845488142) (lf 15906480269) (lf 15906480269)) (node (lf 16040943791) (lf 96766418878476) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 108861718052886) (lf 11074117765)) (node (lf 999886538786652302) (lf 139647641436176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 31339772813337) (lf 9371756733043346669614) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101239449) (lf 16375832692) (lf 15101239449) (lf 15101239449))) (node (node (lf 7453250302387237781643) (lf 3375405) (lf 134156257230956) (lf 7453250302387237781643)) (node (lf 97318121824421) (lf 9371657643955939688476) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362592303) (lf 117659958689846) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1044942876092203076) (lf 1843297) (lf 1843297))) (node (node (lf 9731956877) (lf 3211625) (lf 9445777908613570691140) (lf 9731956877)) (node (lf 1433647) (lf 7084324430306089467934) (lf 1433647) (lf 1433647)) (node (lf 15503777927) (lf 1130494775062216712) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 127552476479496) (lf 15503777959) (lf 15503777959))) (node (node (lf 118207768879251) (lf 85771570872336) (lf 118207768879251) (lf 118207768879251)) (node (lf 16308920467) (lf 9371765736944066543656) (lf 16308920467) (lf 16308920467)) (node (lf 1843405) (lf 1098963530759962638) (lf 1843405) (lf 1843405)) (node (lf 7852679253) (lf 8707754992490189996044) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4765048839) (lf 3260681) (lf 127554355527716) (lf 4765048839)) (node (lf 125905424130181) (lf 9371657641756916432920) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115288703145) (lf 7822338317239982850094) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810643) (lf 1071946881670430756) (lf 1810643) (lf 1810643))) (node (node (lf 112710479126669) (lf 3391803) (lf 9445525689442251440164) (lf 112710479126669)) (node (lf 101716705222793) (lf 95667980976156) (lf 101716705222793) (lf 101716705222793)) (node (lf 12819226783) (lf 9371900858127027437632) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 1130538759688732742) (lf 1925349) (lf 1925349))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 9445804952201567518828) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 98966650126366) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 1130538755527983112) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 8707610875103090622472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026205551489900690) (lf 92368640737296) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 99517816152213) (lf 139649252048936) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 882790749048438804) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162455) (lf 127552879132686) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 22541666230281) (lf 3162391) (lf 127555160834096) (lf 22541666230281)) (node (lf 100617059377319) (lf 9371729699350954491928) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548459) (lf 9371765743541136310324) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1130534359494672422) (lf 6510321741) (lf 6510321741))) (node (node (lf 25840603750407) (lf 3342661) (lf 8707691956389057855526) (lf 25840603750407)) (node (lf 1053937981860438154) (lf 9371810766343270563868) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 141300197695665) (lf 139651399532616) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 1153059509691744372) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622097) (lf 9371864810638310735902) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980235) (lf 891797947766325260) (lf 13758980235) (lf 13758980235)) (node (lf 13429720636300764741676) (lf 9445624753240890982408) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715094462601) (lf 95667175669776) (lf 101715094462601) (lf 101715094462601)) (node (lf 65424767508531) (lf 7379517379178834346028) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295802005) (lf 792718756635082774) (lf 14295802005) (lf 14295802005)) (node (lf 2089211) (lf 8707745986390446866446) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 155653) (lf 1711438234393477180) (lf 9076689875064563744782) (lf 155653)) (node (lf 12416393365) (lf 98965710602256) (lf 12416393365) (lf 12416393365)) (node (lf 93694038668630720082395158) (lf 9371765739143089799212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 891797948437413910) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79791760533807327459983364) (lf 3424537) (lf 140749300564016) (lf 79791760533807327459983364)) (node (lf 127005338427527) (lf 7822239225953552613400) (lf 127005338427527) (lf 127005338427527)) (node (lf 1564827) (lf 9371810779537410097204) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1130504673351368752) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731956875) (lf 3293511) (lf 8781713119864653971494) (lf 9731956875)) (node (lf 59926403964941) (lf 9371846795140289593372) (lf 59926403964941) (lf 59926403964941)) (node (lf 1153027620231119024) (lf 117661435084876) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443613413) (lf 78074452492296) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516071190661) (lf 3416479) (lf 99516071190661) (lf 99516071190661)) (node (lf 11215908654132681343016) (lf 117658348077086) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 59929625468941) (lf 1130533258238197772) (lf 59929625468941) (lf 59929625468941)) (node (lf 1067481769849749676) (lf 9076870015751124008968) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1409392645) (lf 8658083905) (lf 135249863294996) (lf 1409392645)) (node (lf 990878240020267148) (lf 9371846788543219826704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 135802505322663) (lf 117659287601196) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 16845832248) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 7379454313395251101828) (lf 3195173) (lf 127556637229126) (lf 7379454313395251101828)) (node (lf 57727112241161) (lf 117657945423896) (lf 57727112241161) (lf 57727112241161)) (node (lf 4094009373) (lf 7896071254737473241142) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 1130512370469748792) (lf 8523603999) (lf 8523603999))) (node (node (lf 9346855575561) (lf 3440993) (lf 9445795912016963928112) (lf 9346855575561)) (node (lf 130304007577765) (lf 6346436652957855711262) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630279) (lf 1130480481410842632) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 8781316786604770230280) (lf 7986798631) (lf 7986798631))) (node (node (lf 47830836387863) (lf 7822104113566684741648) (lf 47830836387863) (lf 47830836387863)) (node (lf 864788446912544912) (lf 7379481348182792060968) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1663119) (lf 1130500273023090702) (lf 1663119) (lf 1663119)) (node (lf 1144045712696983726) (lf 129751768203276) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 140747555733526) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 7084252369413516525592) (lf 29140078370853) (lf 29140078370853)) (node (lf 35737953542169) (lf 100067235512366) (lf 35737953542169) (lf 35737953542169)) (node (lf 123159665344664) (lf 17181139072) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 42334217805837) (lf 3211569) (lf 135256305746036) (lf 42334217805837)) (node (lf 97318121824393) (lf 92369446043676) (lf 97318121824393) (lf 97318121824393)) (node (lf 8523341879) (lf 139650191573046) (lf 8523341879) (lf 8523341879)) (node (lf 193522637217886) (lf 1098986071620747332) (lf 193522637217886) (lf 193522637217886))) (node (node (lf 9731940489) (lf 3506539) (lf 9445831951809099235396) (lf 9731940489)) (node (lf 61026184060967) (lf 6641611579735509680158) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259986953) (lf 882790748243132424) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 6125057697579801018376) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118207768879239) (lf 6641539514444890226704) (lf 118207768879239) (lf 118207768879239)) (node (lf 64325255864371) (lf 7822320299542938452008) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101173961) (lf 698140415546802196) (lf 15101173961) (lf 15101173961)) (node (lf 134706483601589) (lf 81373390077966) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10134610055) (lf 3244301) (lf 96768163708966) (lf 10134610055)) (node (lf 1026919682631073957) (lf 6641602569237720039448) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 833265998702641304) (lf 116559910174766) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827019) (lf 1130500274633703462) (lf 1827019) (lf 1827019))) (node (node (lf 112711552966797) (lf 3350935) (lf 9002902910864219226148) (lf 112711552966797)) (node (lf 8560118009301034123428) (lf 98966515908636) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11806208975238779568176) (lf 1572928) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 133056612319460) (lf 1099005862830047336) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 46731190542357) (lf 3195253) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 100066161770526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13490495625) (lf 1130484879725854732) (lf 13490495625) (lf 13490495625)) (node (lf 13355938164705535279146) (lf 9002803816279254106120) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 13745439023113) (lf 7379472327789397770256) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702591025301) (lf 7822203208151649861676) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1130531059751780372) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421687) (lf 140747018862606) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1106053) (lf 14093889002893308969054) (lf 9003083042754686468110) (lf 1106053)) (node (lf 237595) (lf 7822239221555506102288) (lf 237595) (lf 237595)) (node (lf 93696104730989123407757334) (lf 105564659515436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248672278) (lf 1130533258909286422) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 79791760605869320014209028) (lf 3391773) (lf 129754720993336) (lf 79791760605869320014209028)) (node (lf 1035927981128999046) (lf 105563317338136) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 2056371) (lf 7822338320538517733428) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1130512369932877872) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938927759) (lf 3457357) (lf 9445831935316424818726) (lf 96217938927759)) (node (lf 59926403915789) (lf 112160655638556) (lf 59926403915789) (lf 59926403915789)) (node (lf 11953940561512800755716) (lf 139651667968076) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16443547813) (lf 7305550239107557474312) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670533) (lf 3539325) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751783085) (lf 139648580960286) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758980237) (lf 1130537656284774412) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 9445840926023005159432) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630683653) (lf 17249059040) (lf 9445525680646158417940) (lf 4630683653)) (node (lf 1302559) (lf 9371864802941729341456) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925142) (lf 139649520484396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255893) (lf 16845946950) (lf 15101255893) (lf 15101255893))) (node (node (lf 1138699) (lf 3326245) (lf 135253218738246) (lf 1138699)) (node (lf 31338833158153) (lf 139648178307096) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559213) (lf 109963377180726) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 1071957876786708536) (lf 15101321375) (lf 15101321375))) (node (node (lf 10035244958226898321416) (lf 3539297) (lf 8707746009480191049784) (lf 10035244958226898321416)) (node (lf 130303739076749) (lf 7084306415907579953182) (lf 130303739076749) (lf 130303739076749)) (node (lf 1468229558448218118) (lf 1130484879457419272) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15638257863) (lf 8781325793804024987656) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447049751) (lf 6198808649475800924176) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421747) (lf 9371729708147047514152) (lf 3691421747) (lf 3691421747)) (node (lf 1958111) (lf 891797947900542990) (lf 1958111) (lf 1958111)) (node (lf 16577896691) (lf 8707601870102859120652) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 9445624760937472376854) (lf 2617319431)) (node (lf 10773348927599102173188) (lf 85772107743256) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11511056563710617518104) (lf 7822284274044454305838) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 778333) (lf 828752501791981604) (lf 778333) (lf 778333))) (node (node (lf 95117487743115) (lf 3424565) (lf 6789149506826970382372) (lf 95117487743115)) (node (lf 128104447402121) (lf 7895981168451274506268) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575607) (lf 7822338327135587500096) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 1044943975603830854) (lf 17248821469) (lf 17248821469))) (node (node (lf 1204243) (lf 3260781) (lf 9445795924111591833670) (lf 1204243)) (node (lf 34637770711055) (lf 7822203200455068467230) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147973) (lf 1044920334828765192) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353597059530792) (lf 8781388844198808289288) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 118209782145171) (lf 9371657637358869921808) (lf 118209782145171) (lf 118209782145171)) (node (lf 64325255864357) (lf 9371846801737359360040) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 738675560972320788) (lf 1728595) (lf 1728595)) (node (lf 134706416484532) (lf 9445408583757311688718) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 13355901063) (lf 3244303) (lf 127554489745446) (lf 13355901063)) (node (lf 1368103) (lf 94568200896536) (lf 1368103) (lf 1368103)) (node (lf 499763) (lf 123156980039726) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 1130511269750145062) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980775231620) (lf 3506497) (lf 9445804912619148918820) (lf 7527046286980775231620)) (node (lf 8560118009301034107016) (lf 7896026204447548293148) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 11806492703664705568816) (lf 112163608428616) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047258181) (lf 1153059508886437992) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801187861) (lf 3162487) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959233624260750) (lf 7896071241543333707806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638012041) (lf 747682759690207244) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 9002839845076273135624) (lf 16040943787) (lf 16040943787))) (node (node (lf 1261021641035644936) (lf 94567664025616) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9002857885867424759972) (lf 7084360466799689891884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 1107970730417373204) (lf 14295916741) (lf 14295916741)) (node (lf 140204310192311) (lf 8560036925811680657422) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1204359) (lf 140204310388927) (lf 9445840929321540042766) (lf 1204359)) (node (lf 1269907) (lf 7379562399781945344016) (lf 1269907) (lf 1269907)) (node (lf 105015777091751) (lf 7896125292435443646508) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134423) (lf 1130538756467507222) (lf 14430134423) (lf 14430134423))) (node (node (lf 92919001325703) (lf 3522845) (lf 140749837434936) (lf 92919001325703)) (node (lf 31338833174565) (lf 109961363914776) (lf 31338833174565) (lf 31338833174565)) (node (lf 9224227824150015983770) (lf 117659824472116) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1071953478740197424) (lf 14832738461) (lf 14832738461))) (node (node (lf 10671480971) (lf 3424597) (lf 9445561724836340236336) (lf 10671480971)) (node (lf 90673421238057828838834188) (lf 116558702215196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 125908377247941) (lf 139652204838996) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 9002650693891923230728) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822122132367603810436) (lf 3441023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783057) (lf 7379472340983537303592) (lf 106114751783057) (lf 106114751783057)) (node (lf 13758931085) (lf 698140415144149006) (lf 13758931085) (lf 13758931085)) (node (lf 1648378493627318318) (lf 82472767504396) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 11074084997) (lf 141304291655872) (lf 96767089967126) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 117657408552976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1515577) (lf 7527082325669036064814) (lf 1515577) (lf 1515577)) (node (lf 15101255833) (lf 16846258284) (lf 15101255833) (lf 15101255833))) (node (node (lf 11476770955) (lf 3260711) (lf 134155988795496) (lf 11476770955)) (node (lf 57728186064937) (lf 7822131141761518780444) (lf 57728186064937) (lf 57728186064937)) (node (lf 12684992669) (lf 7896161326730020814902) (lf 12684992669) (lf 12684992669)) (node (lf 2089183) (lf 1153059505665212472) (lf 2089183) (lf 2089183))) (node (node (lf 1225005488064790536) (lf 3260771) (lf 9445777902016500924472) (lf 1225005488064790536)) (node (lf 8707709976289488486540) (lf 92369580261406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512007) (lf 738675560167014408) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 101164197019656) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546408279848181766) (lf 7084252365015470014480) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16308936883) (lf 7084369471799921393704) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 1130533258372415502) (lf 16040648847) (lf 16040648847)) (node (lf 16309182643) (lf 8707655913298387664908) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 101166076067876) (lf 4764852231)) (node (lf 125905692598437) (lf 6641539518842936737816) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288719529) (lf 9371810776238875213870) (lf 106115288719529) (lf 106115288719529)) (node (lf 680011) (lf 1044925283906158628) (lf 680011) (lf 680011))) (node (node (lf 86321394720901) (lf 3211577) (lf 6789194542823244169252) (lf 86321394720901)) (node (lf 101716168319113) (lf 6715398554930970476572) (lf 101716168319113) (lf 101716168319113)) (node (lf 12819292335) (lf 7896161332227578953792) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 1130534361642156102) (lf 942183) (lf 942183))) (node (node (lf 14161191059) (lf 3211631) (lf 9445840960107865620550) (lf 14161191059)) (node (lf 105015240155303) (lf 7084360459103108497438) (lf 105015240155303) (lf 105015240155303)) (node (lf 13490512009) (lf 1130534357481406472) (lf 13490512009) (lf 13490512009)) (node (lf 128108541542600) (lf 6789149491433807593480) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782145159) (lf 7084306408210998558736) (lf 118209782145159) (lf 118209782145159)) (node (lf 93091568025198314593337380) (lf 117659019165736) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 1130500273425743892) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 101164599672846) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13745036271623) (lf 3522833) (lf 140748629475366) (lf 13745036271623)) (node (lf 10847144907794660253702) (lf 7822203197156533583896) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11584834534455200006170) (lf 7896026217641687826484) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9224371956932425629850) (lf 1130531060959739942) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 25839664226315) (lf 3195205) (lf 9002803832771928522790) (lf 25839664226315)) (node (lf 15772000427) (lf 7896071240443822080028) (lf 15772000427) (lf 15772000427)) (node (lf 141300197744817) (lf 123158724870216) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693605) (lf 1130538762373087342) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190675) (lf 3277175) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941189365777) (lf 7822338308443889827870) (lf 26941189365777) (lf 26941189365777)) (node (lf 1486246156249423882) (lf 1130504670935449612) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 59930564993069) (lf 8781541966586139164680) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 84122774184073) (lf 7379481334988652527632) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832804037) (lf 16845553686) (lf 14832804037) (lf 14832804037)) (node (lf 1112522164304265398) (lf 9445525677347623534606) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 872488965) (lf 9445881521099197104318) (lf 107762072190996) (lf 872488965)) (node (lf 10478164998020038606868) (lf 105562780467216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 135802102669463) (lf 116559775957036) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430036119) (lf 16845684774) (lf 14430036119) (lf 14430036119))) (node (node (lf 92919001391241) (lf 3473695) (lf 130855037943876) (lf 92919001391241)) (node (lf 26940786663433) (lf 9371864807339775852568) (lf 26940786663433) (lf 26940786663433)) (node (lf 532541) (lf 139650057355316) (lf 532541) (lf 532541)) (node (lf 8523620447) (lf 1153018272033013808) (lf 8523620447) (lf 8523620447))) (node (node (lf 11745222791) (lf 3391835) (lf 8707755012281399296048) (lf 11745222791)) (node (lf 95119232770189) (lf 9371909845535072895004) (lf 95119232770189) (lf 95119232770189)) (node (lf 954875284611965060) (lf 1835104) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986864231) (lf 6051198663690790535176) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822230220957885309060) (lf 6346364587667236257808) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751733905) (lf 9371720700947792756776) (lf 106114751733905) (lf 106114751733905)) (node (lf 130305886822541) (lf 738675560569667598) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 101164465455116) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 13221601413) (lf 3195139) (lf 127553416003606) (lf 13221601413)) (node (lf 999903581552459926) (lf 139647641436176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35737953558569) (lf 7084369475098456277038) (lf 35737953558569) (lf 35737953558569)) (node (lf 14295834777) (lf 16846323828) (lf 14295834777) (lf 14295834777))) (node (node (lf 1155085) (lf 3457325) (lf 135255768875116) (lf 1155085)) (node (lf 101716168335525) (lf 6346436651858344083484) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592287) (lf 117659958689846) (lf 4362592287) (lf 4362592287)) (node (lf 1585337444088922204) (lf 1130531062973005892) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 97316511015049) (lf 3228009) (lf 9003074065242245660740) (lf 97316511015049)) (node (lf 26941189349415) (lf 7895981169550786134046) (lf 26941189349415) (lf 26941189349415)) (node (lf 1035945575462789254) (lf 792718755695558664) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870068535266164902) (lf 129751499767816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87421443301511) (lf 9371648630159615164432) (lf 87421443301511) (lf 87421443301511)) (node (lf 1089971177462849682) (lf 7527136365566029725736) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1679505) (lf 1130537656418992142) (lf 1679505) (lf 1679505)) (node (lf 7852679221) (lf 8707908114877520871436) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 129753378816036) (lf 9597689991)) (node (lf 99517413499013) (lf 6420223625954293252120) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115288703129) (lf 112161863598126) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 1098968479434702884) (lf 1810635) (lf 1810635))) (node (node (lf 112711552868493) (lf 3440955) (lf 8560118002699601379364) (lf 112711552868493)) (node (lf 128105521225897) (lf 95667980976156) (lf 128105521225897) (lf 128105521225897)) (node (lf 17114325167) (lf 117660629778496) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 1153059506604736582) (lf 1990885) (lf 1990885))) (node (node (lf 1220629) (lf 3342703) (lf 9445831973799331790956) (lf 1220629)) (node (lf 131403384971431) (lf 9371756724247253647390) (lf 131403384971431) (lf 131403384971431)) (node (lf 1646789) (lf 1153006725885853704) (lf 1646789) (lf 1646789)) (node (lf 128108541313192) (lf 9002758780282980319240) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7896026202252887867526) (lf 6420241635954756255760) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 6641611587432091074604) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 1130511268542185492) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 129751902421006) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 40133852274697) (lf 3211543) (lf 129754184122416) (lf 40133852274697)) (node (lf 127005338443943) (lf 7084360455804573614104) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548443) (lf 7527136372163099492404) (lf 1548443) (lf 1548443)) (node (lf 794717) (lf 1130537658029604902) (lf 794717) (lf 794717))) (node (node (lf 81604190059559036492267526) (lf 3162439) (lf 9445561719338782097446) (lf 81604190059559036492267526)) (node (lf 1417261) (lf 7527172387765978988572) (lf 1417261) (lf 1417261)) (node (lf 869299194305118384) (lf 139651399532616) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 76974940848136) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416605737) (lf 116558836432926) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925323) (lf 1130512367516958732) (lf 1925323) (lf 1925323)) (node (lf 130307900154029) (lf 9445777875628221857800) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268893321) (lf 9371729694952907980816) (lf 10268893321) (lf 10268893321)) (node (lf 31339772698647) (lf 7822239236948668891180) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416725) (lf 1130500273559961622) (lf 16443416725) (lf 16443416725)) (node (lf 2056435) (lf 9002893891570336563214) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 90119) (lf 1711431637323710524) (lf 9445624756539425865742) (lf 90119)) (node (lf 12416393353) (lf 9371756716550672252944) (lf 12416393353) (lf 12416393353)) (node (lf 93696104730989123407855654) (lf 7527136367765052981292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1130512368188047382) (lf 1761367) (lf 1761367))) (node (node (lf 79791760605864921497911300) (lf 3473689) (lf 107764488110136) (lf 79791760605864921497911300)) (node (lf 819750800968704134) (lf 100065759117336) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 2056383) (lf 7822320306140008218676) (lf 2056383) (lf 2056383)) (node (lf 761933) (lf 882802294390292528) (lf 761933) (lf 761933))) (node (node (lf 87420906365063) (lf 3342663) (lf 9003074048749571244070) (lf 87420906365063)) (node (lf 26941055082509) (lf 7822338307344378200092) (lf 26941055082509) (lf 26941055082509)) (node (lf 1153027620096901296) (lf 9371909871923351961676) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676933) (lf 6051171642093026263048) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108257235077) (lf 3441021) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215841098488869093392) (lf 9371909846634584522782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12249052438445024641036) (lf 1071941932861472780) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 130307833036972) (lf 9445804897225986129928) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 2483134469) (lf 70927023611969) (lf 140747421515796) (lf 2483134469)) (node (lf 990895282651873428) (lf 7822338300747308433424) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 135801968320663) (lf 9371909854331165917228) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 13154607172) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 7379454317793297612932) (lf 3227941) (lf 129755660517446) (lf 7379454317793297612932)) (node (lf 31339370061861) (lf 117657945423896) (lf 31339370061861) (lf 31339370061861)) (node (lf 499757) (lf 105565330604086) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 1044936279022436408) (lf 15101321431) (lf 15101321431))) (node (node (lf 26939175854093) (lf 3473761) (lf 9445804919216218685488) (lf 26939175854093)) (node (lf 103915728511117) (lf 6420223629252828135454) (lf 103915728511117) (lf 103915728511117)) (node (lf 47833655336967) (lf 698136016694919176) (lf 47833655336967) (lf 47833655336967)) (node (lf 6912794663) (lf 82472499068936) (lf 6912794663) (lf 6912794663))) (node (node (lf 47832447000599) (lf 83572547584016) (lf 47832447000599) (lf 47832447000599)) (node (lf 864788446912512144) (lf 7822203205952626606120) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1827015) (lf 1130504671069667342) (lf 1827015) (lf 1827015)) (node (lf 1990771) (lf 134149814779916) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1105927) (lf 3318163) (lf 7305658333195195957270) (lf 1105927)) (node (lf 10773132750418941878276) (lf 7379400274593406222360) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 31339638497305) (lf 100067235512366) (lf 31339638497305) (lf 31339638497305)) (node (lf 117661972889752) (lf 17181925504) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 80999653353768227677749252) (lf 3244337) (lf 140753863966836) (lf 80999653353768227677749252)) (node (lf 128104984289447) (lf 6420241642551826022428) (lf 128104984289447) (lf 128104984289447)) (node (lf 4228243487) (lf 7527172407557188288576) (lf 4228243487) (lf 4228243487)) (node (lf 193522637217884) (lf 1130537660042870852) (lf 193522637217884) (lf 193522637217884))) (node (node (lf 11879456909) (lf 3178861) (lf 9445840959008353992772) (lf 11879456909)) (node (lf 61027123601455) (lf 7084333437505344225310) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729259970569) (lf 1130511267736879112) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760168) (lf 6789140484234552836104) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 118209782161559) (lf 7084261372214724771856) (lf 118209782161559) (lf 118209782161559)) (node (lf 29140480991253) (lf 7896107275837910876200) (lf 29140480991253) (lf 29140480991253)) (node (lf 13758963857) (lf 1130485979774369812) (lf 13758963857) (lf 13758963857)) (node (lf 134705544077493) (lf 82472901722126) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208351879) (lf 3293453) (lf 101166210285606) (lf 11208351879)) (node (lf 1026915284316102788) (lf 7084324427007554584600) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 864792845495894168) (lf 9371900848231422787630) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056415) (lf 828753601303609382) (lf 2056415) (lf 2056415))) (node (node (lf 7526974222789667537028) (lf 3375425) (lf 9445624768634053771300) (lf 7526974222789667537028)) (node (lf 8560081976655523119240) (lf 9371756723147742019612) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96718788228421268288241712) (lf 139650862661696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 1130537662458789992) (lf 1876069) (lf 1876069))) (node (node (lf 46732801155093) (lf 3277173) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781442908838841073806) (lf 9371765731446508404766) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595131529) (lf 698140415009931276) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 9445525674049088651272) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759301653) (lf 7527046280379342618640) (lf 31337759301653) (lf 31337759301653)) (node (lf 103915996881045) (lf 95669054717996) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 1130533258775068692) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805995245751) (lf 8707601871202370748430) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1138821) (lf 14093889002893308837950) (lf 9445804900524521013262) (lf 1138821)) (node (lf 253979) (lf 100065222246416) (lf 253979) (lf 253979)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248573974) (lf 1071941933532561430) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 84122371432583) (lf 3440925) (lf 130854232637496) (lf 84122371432583)) (node (lf 1035927981531652230) (lf 105563317338136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1400987) (lf 112162266251316) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 1044931880975925296) (lf 15101304989) (lf 15101304989))) (node (node (lf 10671497359) (lf 3490125) (lf 8560118009296671146032) (lf 10671497359)) (node (lf 90673421238059478307651620) (lf 9371864809538799108124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 11953940565910847266820) (lf 9371909876321398472788) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15369543845) (lf 8559928836122088685576) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136348821) (lf 3359103) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526737) (lf 139648580960286) (lf 97318524526737) (lf 97318524526737)) (node (lf 112713566560397) (lf 1107970729880502284) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 78074720927756) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 4630814725) (lf 17249059008) (lf 8707754996888236507156) (lf 4630814725)) (node (lf 10551816850382935736334) (lf 116557896908816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9076626847213796245654) (lf 139649520484396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150857) (lf 15570526312) (lf 14430150857) (lf 14430150857))) (node (node (lf 1006739467) (lf 3162407) (lf 140750776959046) (lf 1006739467)) (node (lf 57728185999397) (lf 6346391615862070296604) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953559197) (lf 7822338321638029361206) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 1130534360702631992) (lf 1827031) (lf 1827031))) (node (node (lf 1224988445433233416) (lf 3162467) (lf 9002893914660080746552) (lf 1224988445433233416)) (node (lf 6936768500368374268044) (lf 7379454321087469649950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027736550504451858438) (lf 1130485978969063432) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257831) (lf 90169080578056) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517438318590189256710) (lf 6346382602065745772560) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11289920813158069854226) (lf 7379508369780556333096) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1826959) (lf 1130512367651176462) (lf 1826959) (lf 1826959)) (node (lf 16443662547) (lf 9445471633052583362572) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 9445804904922567524374) (lf 4764803079)) (node (lf 10773348927599370608644) (lf 9371648634557661675544) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 106115288719541) (lf 7896071250339426730030) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 882795697320525860) (lf 778323) (lf 778323))) (node (node (lf 95118293049483) (lf 3359031) (lf 8560036937906308562980) (lf 95118293049483)) (node (lf 101716705222821) (lf 94568469331996) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575599) (lf 7896125303430559924288) (lf 12953575599) (lf 12953575599)) (node (lf 2105569) (lf 1130531063107223622) (lf 2105569) (lf 2105569))) (node (node (lf 1543675923) (lf 3309933) (lf 9445804931310846591046) (lf 1543675923)) (node (lf 61026049777679) (lf 95668115193886) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 1130531058946473992) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353596925313064) (lf 9002749773083725561864) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 100615985488007) (lf 6346436645261274316816) (lf 100615985488007) (lf 100615985488007)) (node (lf 64325255864341) (lf 112161460944936) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 747682760227078164) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 90169483231246) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13356032135) (lf 3408145) (lf 129753513033766) (lf 13356032135)) (node (lf 30239724216359) (lf 94568200896536) (lf 30239724216359) (lf 30239724216359)) (node (lf 499755) (lf 1425454) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 891803996086911014) (lf 1728667) (lf 1728667))) (node (node (lf 7527046286980976582788) (lf 3522881) (lf 6789194543922755797030) (lf 7527046286980976582788)) (node (lf 3154485291) (lf 100066027552796) (lf 3154485291) (lf 3154485291)) (node (lf 11806492703664571351088) (lf 116561655005256) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7047258149) (lf 1130534364192292972) (lf 7047258149) (lf 7047258149))) (node (node (lf 83417800140907063963435012) (lf 3211639) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 105563719991326) (lf 1450033) (lf 1450033)) (node (lf 15638012041) (lf 1130494775330652172) (lf 15638012041) (lf 15638012041)) (node (lf 9224444023324234301610) (lf 9445561702846107680776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1261038683667218452) (lf 9371720687753653223440) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9002857885867424759956) (lf 7527082324569524437036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916693) (lf 1130538756333289492) (lf 14295916693) (lf 14295916693)) (node (lf 1144050111280365782) (lf 9445480641351349747726) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 1204363) (lf 9445881521099734106334) (lf 82473304375316) (lf 1204363)) (node (lf 1269899) (lf 7527136352371890192400) (lf 1269899) (lf 1269899)) (node (lf 105015777091735) (lf 112161729380396) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038151) (lf 11007123492) (lf 14967038151) (lf 14967038151))) (node (node (lf 84122371432581) (lf 3359007) (lf 108864805060676) (lf 84122371432581)) (node (lf 22542605918217) (lf 109961363914776) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362575925) (lf 9371909858729212428340) (lf 4362575925) (lf 4362575925)) (node (lf 1008927826794610844) (lf 1130534360165761072) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 11745222795) (lf 3359063) (lf 8707746005082144538672) (lf 11745222795)) (node (lf 90673421238059478307602444) (lf 9371900838335818137628) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117111747289221) (lf 1753174) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 9076437670186895654920) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822230220957885309074) (lf 3506559) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751766697) (lf 7527046293573482151976) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906611405) (lf 1130485979371716622) (lf 15906611405) (lf 15906611405)) (node (lf 17114718443) (lf 90169349013516) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 13221568645) (lf 17248813248) (lf 101165136543766) (lf 13221568645)) (node (lf 105014031999119) (lf 123154966773776) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953558581) (lf 98967723868206) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430052505) (lf 15973179502) (lf 14430052505) (lf 14430052505))) (node (node (lf 13624254603) (lf 3309863) (lf 135255500439656) (lf 13624254603)) (node (lf 57727649128457) (lf 86871887822876) (lf 57727649128457) (lf 57727649128457)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 891820488761327684) (lf 1826975) (lf 1826975))) (node (node (lf 79724190736521) (lf 3342691) (lf 9003074058645175894072) (lf 79724190736521)) (node (lf 8707709974640019669132) (lf 9371702681051725103134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 1130493675550572552) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 107761266884616) (lf 16577781959) (lf 16577781959))) (node (node (lf 87421443301523) (lf 7822122127965194256400) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282388627) (lf 7379517376979811090472) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 1071941932995690510) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224480056519836713138) (lf 9445525676248111906828) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617434119) (lf 3211529) (lf 107763145932836) (lf 2617434119)) (node (lf 99517145063557) (lf 7084261376612771282968) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288719513) (lf 7527172397661583638574) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765570287955020955674) (lf 1062939679260966939) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 95117487743109) (lf 3277113) (lf 8560081973902582349860) (lf 95117487743109)) (node (lf 128105521160357) (lf 7084333436405832597532) (lf 128105521160357) (lf 128105521160357)) (node (lf 12819292319) (lf 116561118134336) (lf 12819292319) (lf 12819292319)) (node (lf 1594336947366314084) (lf 1098987171132375110) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 12013723795) (lf 3244399) (lf 9076897090125446414440) (lf 12013723795)) (node (lf 97318524477583) (lf 7527082316872943042590) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012103) (lf 1098963530357309448) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542568) (lf 7305658325498614562824) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 6715326495144419672198) (lf 7379454313390888255504) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593337364) (lf 1376296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 828747553519894548) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260759) (lf 107761669537806) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 22541129293831) (lf 3195157) (lf 107763951239216) (lf 22541129293831)) (node (lf 10847144912192706764806) (lf 95667712540696) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1564861) (lf 100067638165556) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1130533259983028262) (lf 1810525) (lf 1810525))) (node (node (lf 25840603766799) (lf 3227973) (lf 9445525690541763067942) (lf 25840603766799)) (node (lf 11745452171) (lf 105563585773596) (lf 11745452171) (lf 11745452171)) (node (lf 106115557171377) (lf 123158724870216) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852564549) (lf 1153059509289091182) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108257235091) (lf 3309943) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622121) (lf 112160789856286) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679563) (lf 882790748511567884) (lf 1679563) (lf 1679563)) (node (lf 7315693645) (lf 9002902895471056437256) (lf 7315693645) (lf 7315693645))) (node (node (lf 101715094462613) (lf 7822203192758487072784) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 9371756731943835041836) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 738675561106538518) (lf 14832803989) (lf 14832803989)) (node (lf 1144050110474928310) (lf 8707691943194918322190) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1409359877) (lf 9408965512754617893054) (lf 108861583835156) (lf 1409359877)) (node (lf 10478164998020038606860) (lf 9371810759746200797200) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 100617327796375) (lf 116559775957036) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650839) (lf 11812429872) (lf 16577650839) (lf 16577650839))) (node (node (lf 110512261243017) (lf 3490079) (lf 134153572876356) (lf 110512261243017)) (node (lf 57727649128487) (lf 116558433779736) (lf 57727649128487) (lf 57727649128487)) (node (lf 4094074925) (lf 7379562420672666271798) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 882806692436803640) (lf 6510338079) (lf 6510338079))) (node (node (lf 11745353871) (lf 3318163) (lf 9002902917461288992816) (lf 11745353871)) (node (lf 130303739125925) (lf 1277980) (lf 130303739125925) (lf 130303739125925)) (node (lf 1026932878649892996) (lf 139653010145376) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927751) (lf 6124985639985762959368) (lf 7449927751) (lf 7449927751))) (node (node (lf 1237015) (lf 6641512492847125954576) (lf 1237015) (lf 1237015)) (node (lf 7084346957107568115856) (lf 6641611585233067819048) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8707854107422429315212) (lf 747682759824424974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452463) (lf 107761535320076) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 129752439291926) (lf 11074183301)) (node (lf 999903581552459918) (lf 5829873772398985314328) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35737953558553) (lf 7379517380278345973806) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101141145) (lf 16509747227) (lf 15101141145) (lf 15101141145))) (node (node (lf 24740957921293) (lf 3457327) (lf 140753327095916) (lf 24740957921293)) (node (lf 92919941079177) (lf 6715371533333206204444) (lf 92919941079177) (lf 92919941079177)) (node (lf 8523358271) (lf 9371909859828724056118) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818524) (lf 1130533261996294212) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 9731956873) (lf 3260777) (lf 9445795923012080205892) (lf 9731956873)) (node (lf 26941189349391) (lf 94568603549726) (lf 26941189349391) (lf 26941189349391)) (node (lf 1646665) (lf 1130500272620437512) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 134149546344456) (lf 1908841) (lf 1908841))) (node (node (lf 100615985504407) (lf 6198817656675055681552) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 7822284270745919422504) (lf 1482805) (lf 1482805)) (node (lf 1843401) (lf 1130538755930636302) (lf 1843401) (lf 1843401)) (node (lf 7852564533) (lf 9003083041655174840332) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 134151425392676) (lf 10134560903)) (node (lf 125906229502117) (lf 7379454317788934766616) (lf 125906229502117) (lf 125906229502117)) (node (lf 101716973658265) (lf 112161863598126) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056413) (lf 1107975678689460260) (lf 2056413) (lf 2056413))) (node (node (lf 95118293049477) (lf 3473723) (lf 8707691955289546227748) (lf 95118293049477)) (node (lf 128104984289417) (lf 9371729701549977747484) (lf 128104984289417) (lf 128104984289417)) (node (lf 17114325151) (lf 117660629778496) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 1130533264412213352) (lf 1925351) (lf 1925351))) (node (node (lf 15944596496403) (lf 3482023) (lf 9445831974898843418734) (lf 15944596496403)) (node (lf 131403384971407) (lf 7084369466302363254814) (lf 131403384971407) (lf 131403384971407)) (node (lf 15638012101) (lf 1153059502443986952) (lf 15638012101) (lf 15638012101)) (node (lf 128108407095464) (lf 9445480638052814864392) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7896026205551489900678) (lf 6641602564839673528336) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447573) (lf 6715398563727063498796) (lf 103916265447573) (lf 103916265447573)) (node (lf 1089988771796639890) (lf 891797948303196180) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13798700558169410289718) (lf 130851414065166) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 40134926016521) (lf 3277079) (lf 130853695766576) (lf 40134926016521)) (node (lf 100616656707719) (lf 7379508360984463310872) (lf 100616656707719) (lf 100616656707719)) (node (lf 2056381) (lf 7896071253637961613364) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 1130538757541249062) (lf 6510321693) (lf 6510321693))) (node (node (lf 9961376916589078724614) (lf 3211591) (lf 9445615762534310641702) (lf 9961376916589078724614)) (node (lf 26941055131661) (lf 7822320292945868685340) (lf 26941055131661) (lf 26941055131661)) (node (lf 9445602264933595545776) (lf 116561923440716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443580645) (lf 8707493781512778776584) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657349) (lf 3219847) (lf 86321931657349) (lf 86321931657349)) (node (lf 26941055115281) (lf 116558836432926) (lf 26941055115281) (lf 26941055115281)) (node (lf 1663115) (lf 1044920335097200652) (lf 1663115) (lf 1663115)) (node (lf 130307497500845) (lf 9003074032256896827400) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12416393367) (lf 7084360451406527102992) (lf 12416393367) (lf 12416393367)) (node (lf 65424767508519) (lf 7896026213243641315372) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 1130504671606538262) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056427) (lf 9445615749340171108366) (lf 2056427) (lf 2056427)))))))
set_option maxRecDepth 524288 in
private def p38867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213449186c0a4e3126c2744f93804e00bc7c9526f914649b64be88fca4d749ac936906d0526416a936c2ab053e4142935d05320f60a64832526980be028a933c7290ea9498e3fe9262a4cb219445352638f5e19d2930c3cb0dde00ac126525f80ae0ff413a88d3889622bc4be88d2a4bb05440ca525b83821acc12040ef8d72137c40e40eb81d6003c077519989ae466292cc7fb0d621fb440d5257841e130c0d18232a45712ec9155255894e1de44025253893a19f434d92518d8613ac927c929125623b2926c2130479347e3558d1ea4970bc41c683689a3f1fec4158ce389a62072283c60d109e226a0cecce3104a347a0cbc19700220672282c0350e1a0f8c16a82688157141c23b8504815302ac00680a8a493017c054483f8082147241ec00b107e20f22c6c0b70b1a03a246bc6c3102222b64c78920910b0e348e2484592f62212311c4dd103d1136380851a88471c0c1608758883f1064165828c80f31c543a64077809601340278049024601e403a80770256188c4568fd9207641e4835804706ae48ec85288d70e26211414384190846107c8448e2d1c5600041d383a309c20bf4256844d092a235418c883f20b222948fbc6ef04952116023923b214a000415d82c320b24224377884491af011c91d90a500024924145828f21120aec2139059215a1bbc38b88458e9624ec49f883f108a229446b824b089a0bf427083a4915b012c02488ad0b563f1a54bc5a91fbd22b603a8079009a012445691f7008e1cec8f885510a7a071c54b48ad8c4601dc03a8079009a012445691f6a4930b0c923c419051922b639d80470aa214f492388ad0519491e13d8caca48b0c94921c70904cd49062fe8644a47f186c29e523d8e5e0a3291dc72f058e0a2a90dc42724350d6e05c835b024148e63d6841d0fe948de1dc8494a46b1cb429e5233876210aa918c041033148ae24e84eaa41b487446a4b0da2d22c340618ad0a40f05440ee48ad838e297a40fc7fb103d188e095804b009a012402383f7115a188c7e39033206a0d5c8f848ad87ee04ac03b8079009a013c024804700023f6483c906b06ae0a3c14386d90dbe1c4c39a872f057642a485290590dde22b43a59207127620fc452824b05fa0c3491590a68c470134024862323ef16ac7e847d98b2219d2311c04707ee47c419d873b051a04ac03b8079009a013c0249231241a152429e86af0c52188c8fb85a10b5616a47f182c70716366c6cc8fdf1fb619d42c887d91fba1c1c3c5523187ee011c39d828d23e201dc03c804924620d641ab82c705763f7c7ed88ad1f9d48c6095804f009247da917c043003148b62e98674a457164c3c252298a4616e429052278d2219d24b4d2210e9521de4bf887692a725f44a94847908e25a2912c5a10b4e188c33a52239b7236dc33a5221a43a24ea497c70f0086147a3ecc71d0dd21d8c3a58939107624bc4a986d70fb21e4a90fc91f11f148764bf88a4a4371eb43fa52198c3a154429e521782a200fc1f48198a3b7186c3fa48ad8e2a1bb400091db0e96030c4a1824b1097212c45640bb842e02ea90ac35506a61252909d1d70a1d47fe1298018914316ac2d4836890a7228436188531259225e8ff8896a4231e341b4520f92421b0a906cfd720ee0d5c834520b8ff60a3c39a8739103d482639c828ca40f425c8f89068a2e71a3c8b9520585e20e2c1b452038f46047c1b45201896a089a8ffc991124147f60c6817b003147ee0bb81870031089e3498226a3f31184256839709f947de7e985ab20f147d635b8213023e08fa8f2c21123c947ce3fd86b50f4620728f8c73b051d47be2578502a3db23dc432c97310c9476e38a91daa3c708448f1487992b221e24a5c973129547ae4bf88f4a3d31cec14649179322245a8f3c8731245246e8c48922923324ac48d484f909e24628f2c69523c712bc11451e1872213fa8efc8f9123e22aa8eec4ad237145d634a917490331fec40c51db80021bb48ecc50d0e96475e47a897f127547561c891c2a3a723344bd8986a3a30bc41b251cf8e561d528e6c2f10efe0954198475f8db21fc23aec75d0db21d7a8e5d16f1315472605e87712371471e39887f0a38b12b427e51c388c213f28e0c45d22f946fe21991bd89120db28ddc0e1045146e61788334a36f0a64830519d897246728dad1a309d122364748873930a2232428c85110e546ce12884b1065d46c60ac823ca35f173c30651ad81c6097419b51ab876246a617884b10929469e106868b043946960ae81eea347462447451a189660604277519f845208942598198a33b0eb4204519b8d16200a8ccc213037e08f28cbc70b0a414656451919392fa22ba8c8c99909ce23be42988eea31f20ec49786d6917f257c45f518d82a200628c5c213047d46264c28982a30f239c8c2c991112d460e4cb889f9256227a4c7c991131d460605e8334a2ff116c8bec4ab09f945ee2588330a2f31b5c49c897d125d45de4c7899111cd45d610880e522e712d411451718976126c106837309d602fc476821f22df2144449516d841a02fc10f813122d722344c2886ea2d345a460c80c113d945a605f80c51455089e1088183044d459e0df87f489df084411344ed89de11ac27646c7841a19fc24d821c8d8b083c34f84bd04651936363864d0d89459621f84b909d9458e3b7848f0ce9) (ReplayFast.packedGroup 6 0x4f1a207c40f09294a0e03c83452505220e3d4860b0806220a942c34525094d0e01b856526294c9638c9324a5031c6441d497785464d0a441c1b30fbe25dc4415209a5021d2a213c42724114f5e335862aa7ab106c9e9c73905114f46146828b081e48523c5c6950f15244e4c28912a79f0efc0b853cd85864ee2300c1550ce917ce30085f2a7970d3c13a53c98dd61d2a9e3c71b26f54f161ac93bea7871c6495153c1824a021a9dfc06b084e4afa9dec7190a594eee08b8018a77310648f453b78e364e329dac0b70ce94ece37687150e914ec6095808687cb1eb438583e4a6bf1ce49af53af8ece1e02969c85f25a61d229d6d2d310bd4eae3d18622a72f08049cb533fa526020a313c627267d4c0e03693028bdf17bc33a497180da18a429e49578ec61e544ab897312e21f7a97dc05725f54ea616f875891af1a7446b496f8e3a1d8c3ef893112dd4e9e0f583cf274125264bf8948a74b15dc33a53a38dee17943e153a185420ffc46992a690d325f4434539f92e6255a9cec30b0de6160c9ba52f9809e07940a792f8a73722bc1c3537983fe4de297cc4030c164be49ab539984064e5e01980a6a72b17e4323539384ea1e549c8c8b911ca257246cc70111b14e3e1e78a80a6ab4a9c3d4896b91721f0c472896a91b317ec9aa487f9322236423a485b90fe256442d538d853a4d4a9c5c3fd26ad4e2610193878066028a9c2c4d322fd4d2e02d9357269622e29c1c52d270304044368900a6ff1a4c11248c38e561d5a457c8c3115d4df6393805b26494d8e39782cd0ace4d8a43dc97d10f54dee1fe8276a6db00f49b648f98802241447c87dea6f3187c20e81daa6ef0cec3ca534d809e4d3404453758ec61dea9b9c6070fe508f611e92c6a6e3053c0d953038e5a155c981523b86ae48ea9b7c40326364d5c99bd33712094db62ce851ea67f188433a48fda67e23f291fc72b0aae48fa9b5c71f0f294da638f852ca6cf02e417d41f783ee1192212c04f0a591086210842509294d962a6875892ef23944bc493192fe24c436b47e18e464c6c30589050fc223e648f8976908f211c47c496d92fa25b29b1c7010eb50f9630183e50f9d4d8602692a78e4a4a9a046c7670f09022e045800101194d7e20d828ca6bb008c287520783ee481a9adc72724fd4c9e9938780a51321cc44c48f5a51223d29aac04126a94d661638756a6af1c9c13b441f8e5e107a9aac5630a414a560f483fd252a022a9a9c34304e94d461fb86070fe94d3e482933704e94d3642f934b91ca241c9505349807249729a3c20705b602a29a2c4df0d7249324a1c94311714d0e1fe83cf11a64bf29a0c00d0e1617e4290533f92fa2154044533d8bf60652193c3270636125299dd1eb11fd4c9699288b8a6731fcc3fa87311a3d4cde48f88b6a65f24149978744a66b1cc440992b726671b8c3d253318dd21d2a30cc6190c2a19d2996d32d0e954cbe48f8940a65b49b449c532b868a09d2994c783264f1b8c3e4532591ca241c29652778a9e49da991c7ad0e161b92990c64b0a66191298fc70b0bf249e2002c04b03660014044531d88064bf24a1c8e512861d1a98dc7230c1614ba98cd2e7009e250498bc08910bb247c42e531583fa017c05353138e6e10c6031853c885f10bc2408430a62300c409b92c2a61f1bfc3ad530d8f920ed43e6530b83ba076c008810f01454c261ff82a304ee4a043a65307916621b64b9886ca60b1b84981c61d0a794c06008800d03ad4bfe00681d8a5fb1c6c02b8276a5f7053c0f383fd04ee4be60d988b525ef256443f43f585c215bc05443f187ea11e41f851e980de47a28f9c4dd23e54bd62af87010ea9077e24e84a717d9076e0ef801503b54bce22187d2a5e34bc4979905b055a422a979c2b105724152978cf3b1e6a0abc79752ef8076098a976c4bd0d3e49423e9ca810892320a3e6c7d30dba1f323c5c01701a2467a3c3c78b0db61e1a975c687018649543bc831325d3262445ec95f11794b9e38c874aa5cb0bbc1a852e38e1e09aa970c427083a0b922f9c5f30ce94b7e3d687ca847f11f423b86ad047d4b7608a8018a5b7135c26d828ea5b3135421452d782a2076296ac6d90db61e92969c8e512854b4638d92cf80b64b363a5883b907624e2965c027061a092a964c15103314b1e0598120a58b1abc33a52c3816603a2960c7fb10611fde3d983bc8fe71fcc37087f6a363084c8d88674a56b05ec95a52bf8e720a3a925c4cf249508f635b823ca57b11ec24192bb872e140a471c47511e2238a95cc409132a23464bd88d0a56f1cc440987f0a56b1a4c27752b386620ce417980e6a3eb136c8fa4229842208a2958c0b301cd4abe10b821101cd25964bf8964a55b16cc33a52ab85e6006293fc04f24fd4aa68bf846103254a9e1ff8276a54b133c27e52a390aa20ee41d88fd0a594a86393852ca53f016c297529d809a016c7bb496792b2259a94dc3b109294a6623e848f065d4a5e39a86e4a52b09dc949d19310a94a460ac86150bbd4a3e1648735251b0184145528b810e2296452928992fe215a943c93d118f25cc46352858e924a0e13a9281a32624e2461c97d118549fe296808724fb23f44be8854a4f70bc41b1491592f6245293cc56524ef00dc29052758dca1ff43d88674a4e71ca43ab49838016228c4be883889cf12ec273484d9306)) (q (ReplayFast.packedGroup 6 0xd3ca1d54af8a924fb2a56c1e5011152ae2fd883ea95317d42f685a50b5e19d2a53c7010abe4fb2a2bc04328ad180e0208602a7db00f49f654578582515aa52c70128fd4cae390932aa9470b5c38194a187c209a2a4fc721126552661e69498a93b1bfc3aa549b8df61432a46c721003a0494a4654998df20932a4bc3cb175d52562bc876ea9270ec4216520da41a112aa22d44502e152463908274a91f21e445a475b8e02158c3ad548d869e021ca45d29304e952262b4875c8aaf1cb42ab875aa90f02bc1a78100a90b1cbc3ad5483a902467436c826904ce0f6418c9215092a1054143548186420f74131547f8a9a147aa3ec73b051551ee18c8494a4fb01249b4927d010951e603080a6a8ef07f4934546f80a651baa3ac027060e092aa39c02d07960932a38c6070a614dee02b937aa8df02bc09390d6a8db1c341345461805e1504a30824ca893512449d546b876213542165287870e4a1c3a654698db2099aa33c1bb02b5519614f83431749518e3818266a8c3487449d92e6a58b174c962545f80b61c9c995545d849a516ea0788a2a8b31bec12591df0a1d515e397870328ab0a34145826911c2099aa29c70f04d151463878266a89f0c8c133544d806a098aa25d2610dde25a2a24d21d0499511e35b924ca88b21e44545443806e159c0525441830212cc34a84eea87f1bbc3a5543d8e364e829eec02f0a1e09342f093dca8771c6c1528274a87320dc41684f3103d50de1b094358e6a0a3a96bc15127ca4b5a975c36125d517de00c81c9024117762ee87b302b517be2fb85eea4371ce490d543388ae13f2465c4cd09fd22f618a88bd1195195e360865712454e0602a936906924e02a18c3b107d51d863b08794a85f1ce4145493f8fbe237c49f542d92761d12a15d32f0a5950a699d9368a84f0d243ca54258dbe1e02a11c76d016a0bea8ebd1d70e89508614d891ea83f134428151ed8de602bc014830b019247b4286541d89a24732a0dc72928331bf43ab541789b21252a0ac8730d8d504e23d8228882310440ee53c780ae4f1aa08c939281f49b4950532d8e3214b4376932ca81b1ae48c553238ece4c8a0bec17d02b5502e37b850ea813069c29754078bf61482a02c6ed12e921064208100a80700dca00c7010a3d4ffe1d883eca1af0d0c86b53fd895e13ba9fdc4d104714fe626b8238a7ef0ff49a54a21941606b451053f58766056a86ac2cd00c20292865d0cb21ba433414f90d4908321b442053f3a67614ba3a7c2c500c24bca3a6c74f0da21d329f8c6ad0475465e49c87448c07180c8cb53ef80c648d29ecc6b904814f462bd80ba9ca73944729867480174bdc00551bf89aa46fa9dbc6b704754ea602f9252a4274e84376802d24254e9e02983430e3609d29d0c6ed0e914e36399853ca71724e43a35337a66e4d5a98cc05526314dbe375874ea6b31c1c28f534f8196006298cd2a10e4e0d0c9a7530b8d5a462a984c68f0449435e080930704e9432e86590d70536433a865c2a3056a432a979c35925d71cd414552958d6e137c8c5528590f2002a929c1d903ba135c8e6c6b7231546ee39d853ca33f19fc36045f18a9e17c28cec2c327a145b6032930aa2c71c6c98449918a8a4c624c2c2a1252925fe414925292fb08448cf497b894a45b24bac71b250925ce37493d892c301349d047e180b21f824afc4a725d525663ff9162928b01249db49378e524ea249ac04d274d24ce026938c92571bf49ac492980b64dba48fc05b2715247627092f2843b083410e422f841e08ba11ac20f0469244634a91ba843f083410f4221841a088210dc20d0435243e21b919c8467083c1194231841e08c2478c38b23992256478889490eb23c443a490d925624a2472c92b121d2226495888890932394424485f91ca217a482c91f1209220648f888090cf247c433490b92be2432438c95f10e123364bd88cc8caf261432b4843930a210a484c9851215233e4c888ce8ba325642e848df92b225d22bac9730ae90ebe4bf83ae90c725fc431483992fa20e23d5c9610f551d964a287648daf24dc36b48dd926a1b5a46dc9330dad195e48e86568ba324442e84575921215d223ac8dd08e9232e46f84749087236c23a43af91960eba005c84300152106420800a907320e400548499092002a994c70526514dfe108937ea6d301549b4530580da4c121fac20707e94d5e02d9356a5971bd496552a180b64a827c9c02b1f25496e109925aa4c30abc9304885899e2212671c7fb19c54866036921888471cbc211435b80ce0d6a8b9c21122e5056e10a815a8f6f1ff43db48178ff6205a40dc7fb103520763fd881c84470844111422584220892115c21104551dbe3ff876e8477084c11d42418426090211cc2130471466e254919a884f01ac21353ab8d6a4eaa4b8c73712e1107e035841ea477019c91d525989b24962077c7fb01dd47c603791f0a7db165428f53eb8912120c21553e98e324cb429453e7836e00629f2c103003149260fd82db249117fe38d920904ed0ce603082c506ae0a2a199c33308f60ce22f8c0370e1649dc28f85ff0be24e929f1c13d268d4f860578100a50b0a7c94253df8ab2186c989536d8e0e4db28d5c3a723520ea2470c4d52355224e4498475125623829eec3bf03314f6e03082c926bd22e647288b8a7b30ad43a453c78546) (q (ReplayFast.packedGroup 6 0x305c2c18ebb1b9e39aa534c09b1bd205945344bef97de38da6e7c72f05152fbe3308673042e0854917859f2baa00d423e848f066a1d8c5f78dcf1aee348c3798e591ada0a2c389872f1afe0adcae64e59853a39626e7c30b1b9e4e4e2c18c169b9f0c2c6a28dcf1cd60a2c3978ebb056e2e626e7c345053a2e425f7c03f006a085c10a922f00360a4412b939306162fbc6a28ddb0256373c73583450e4201341c388af04e9373e1488217042a48bc15e82c11d3e3aec0f587151b9e25cc9d680769b9f1214245853f0a8a3adc8f891bb0e764864695c61b08592fbe18582110b061bcc9ce8be315962fbc4a78345243e1434288816d1b9e34ac16085471bc54e4e1488763006a085c10a922f1aee348c3798e591ada0b046bf87152b9939661a28721009a4e4a6c1ce592ba6360a72cc30706163962af2d5e506920d0c73c55e58ce619a4330866f1b3e0d1491155e3842e084c2de8120abc312f427455dfabbe0a4c1548d38abbf392414e8d34abbb04fc09055db8e3249fa4b4c96923ed576690e95d792761d1aaeac215042e0062ae9c3091ad5573e10a82172b9e0adc69195d1806a0062ae7c217042a1c5400c95cd842e08549178d77003600d401f8d231ac6151c90987490bca25046c5885d0e1a572c0f58d73057a5712ae5c08929e6013c6b095c98b5635eaae3c1a50461536639d806f29b157161f18264ab87031410f55c184f6116417555bf91a223aaadec67f23a556ee0e581d1003156e631585d30c9556de1f49592ab6b0bdc1b455b389ae1acc0e9924cab631b8436c87ceab5f19fcace55ad89ae06fc11c55ab8d66070411d55a98d66070492655a789ae073c11c55a58cfe5674ad1d1e70d85568644b864c90eb21d4496446f8e16180c29080e104550c5e429823486230c5c2378310ab3f263c8c284cb2afa08d43c680f10b6d4f5e35793d70b6d567625280bf043d2dce34e869f16e5566e30986748bd7173c2f5559989b2565e35a881aab2b06041f855938e1a09aaac8c6af0a7216da1b5c7a306cf0dac2418366ab1f060c9bf5575896655d292ac67b109a4952656c27b085d071e3f681c69913322421b8cacab1b09ec9f58364ab171a3c8d05589a2ee203aac3c0db04495616177837512bd560e2ed815aa3ab133c8ea558189561174280557f80ce0a1aab3c971237610aa4c3d567130d071e0e3842caafb132c352881087ab23341ea557b8d62338aabcc57f017555de267839509f955d60c08222aa670574a99556d899e55b2ab9c15303314cce3709332a4230554460c7b10bbd22ee2558500878f03c4908430f90fe22ec1874351878e0d4244fc6b519c511b62368404878f227c4604221878e0882ab8c4af0a0155be06d91e4aadb0e548e0556b8d0e4952ab4c7c107ad559e48a85ea820b15fc082556585064b62ab1c4bf101d50ce2669432aac304441b1555f89461f04401553f896a0364111817302fe543c32e808f013a0064955953f027a02eaaacc0d72ab15576178838f02221e8c26e8368aab71cbc3aa5559819a0062082c1050175555e1cc825105c555561d883eeaaa71c1c29055518faa067c217554f84fe10a2aa6d1a31009552e347917309de00e4067817300310f5e25183d710055526468889aaa8f1cd414455458d1e13baaa1c06706d155062eb815aaa7f03641118335065e05fca9d553d866a0cbca9dc70904d154e6254868b0ee22012a9bc18107dd54d612883ecaa3312b41c69518aa671ee41f7553181b2088aa97c18907dd54b60338018aa230b54a88552b8d5a4662a94c7dd1a2d474e0b1821c87af474c1eb552787e654962448330aa4713f4a90c4830661547e269882b0a0554760c784eeaa370e54a8cc4cf0a05545e34793fcaa2b1f744074681893e1a04062816d0441544e230839d0155544601a80a6923324644cb49899312242c2c4550f81b208a2a86c32f05ea1e029acc04126b145f6266844f22f9542e01f8262aa13067c3ea842caa0f09ec1b155058e0609928f1c68f23c5540e13282630db2003414555018d1e08a2a7fc4cd08ae1402a7ec0c301ee0dd4a7dc235026304c4823c87111393cae8238f2b00b601647944f2ba08e3d5c02b8f2aa08f012c026804f208d53e637d9474a9ef1c0ca7ac03504cd4fbe2ad93eea6cb1c049b2520da9320f34906513d8dfe1c0489e54f3809204a404154f183d651cc452808aa31b01948c654ef8e4e09d2a76d47502564a2aa75c153077953a60339436a9cf0084095928b29a15396359924c80ef022403b808aa8171794a0554e38e1e15749f652eb80ce4baa1a5c71b0e950c4e37780210e36012442b8855243a464c8fb824d128a50ec13b83ad093e0d2c1a6887f11760c4aa70c3cb048d52ee38794baa9bf0aa437c83d10106229412654a3807e528a9eec6fb27b95376359918aa9b714fc3aa54d98e1e010ca2a524780d6491aa6bc03f0e1a0fa413454d5807a1472a03c54b280d534e094927e9323007c0f58990a9a31bbca3a45238e1e010c29154cf8e32151401094cd8dde52e2a65c01d24fd532617d8494a98f1db417d54c580460222a61c6ef0e2a25a4a3a53c1803a01249e054c1857a4ee2a5fc61d0a9646eaa5ec2cf07c609a2a5dc0430a4152e69698086a96f169c33a54b58b16164430b54b38b42185e30b86110ce95116a22824ca963) (ReplayFast.packedGroup 6 0x49c064409988fa123c19a95d50132057c6988959006e389c3308673006e167c185939294d338ac2a08e2e92b3006c6918037006a00cc6bb8d831ad625646bf8a690e5215b4a4e4a699ac635ac6bb847d0cc2122c3378d8b07e6181453449598de60aac8fb921d127616a46bd841f8a824b9a0afcd690132575400d847d091e0cd4095841f12b2057c1a385b11b610d1e02786e9056e151438c94b882bf013c095830b003602bc56583471d76010c0208e551bc60aa496588a3114e22ac41c886510ba031c0af8082868f04ac2a1834695971ba415b85450e324b4c9e04959803616a4095830b1d9a0adc5658857116223141c3833b12b201046ef85b11b5a4e9ca798e6f03ca07ac39a828f1c0a2e5e20c8ea292b319cc330895895971ba433982150cd21984337821723d648749658e53245e3adc4f3c5830a8e14324a7c8ab10ba01da20fc41f05521bd4a3a88ab10ba0264aea801b0b52253ca7693c1009e16c46d6494f88fa253c15486f528ea228c8c987290616123c19a89e70a861ca456592f51d892b2e02782a90e522b2ca4482cb25ea39ac39393530b6236a2565c47d0486122c1f695d325ea3a7a4f3c47d0616123c19a86730cc24bd44acc59f27263ada4a7c2a90dea51d445388650e5204ac185801b0dfe253c064800729b653b24a7c01b129e254639492f4929f160c37f86f50e521d54154853f0aa653b40278eb6883f0264394841f0e0623262b48754883f0c2c23e848f066a107c39486730cc2306497a859e883f1ca42c192f51c9d0d1e2c191ec813311f424783350ce619a42428661091619bc4ac809906ca0d1c14888c905520adc1598951083e396c770894f1d592546245866f1ad635fc6b9894f8e061cbc9af8b96883f198433995d50cd219bc4ac848f090a02641b283470522232415482b7056625442cf8369003611f419a812b083e253c2c18bee929f0c2c08889e6883f107c75d86f3273a160c2a18947929e487c286441f8e3e0c2c3b1872f083e393474f87030de64e7437289470f4e463a20fc72f091619bc20f935f15961c0c5cbc6e52b8a1eda565c6690a4a19bc3158e4f1bee397c2c1860b18292546245866f008639545cb8e4c91930d1c148848f090a02641b286610cd219cc33789592baa122c4a88acb0a12232415582a71a9a35045cbc72f0e024d7c37287b70abe4c3a565c9511a46026471b8763067635149ce894712a64dac5cb4951891e121404c83690222575401b83471c6e254446482ab054e3aec1fa8e9e92a3123c24280992baa00d46c186610ce600dc2cf80330ec60d1c1b2833b003611f419a86690cde25446b5939d128e254c3ca871f1142394a4a8c29105560a9c4a885831afe0fd46b94a698bca0f445f849518de61d8c1088acb0ef6251c4a7895112a6487c42587950a22093c389871d02da0a346eb841b1bd90d1e04c95d500360d1c53488c906121bd412588a312a639646a980371d81396619d848f090a1d8c3ca871f172e00dc4508eb6972f123c24288a11a9129a623e848f066a0cec24283690ce61984284859f14d22e5c3b18c291a464e744a388a112a64dac6a44c29806a385a5cbcd53006a396a534c6f300360844184824b1146229c45589531296487c6148d871aa6160c0198acb172e29a42884c298ec61e549ce871f2b91256e90e88c49193232402180371a6923266a280351c9d0d1e247848501320d941b4833b2baa006c4648d83068e1bd412588a3114e254c4638387091e121419d812b1b0e22843b187950e3e35ea464c48f090a02641b283690676575423e83350ce608543308217245e167c464812b1b0e4a1c45087631af61c7c02787950a5a24144ad48c9807e085c10a922f0676006c1098c291cb248fc943830b070e2314464894910ba4e740418ddb03c607940f58e011d3e573620c9300a50f35dc2a195c8a47f085c10a922f010e215c42c91eb118e0e1c1858d771ac61bcca058d8b2b9e35fc160872f0ad24c3a72cc33b1b0e3b041858583172e0b047708547250d30a610b8215245e013cae48c290b563b4a614c30b070e23144a4939d17df16ac75b4347803619cc33486610cde360c6b58e5b02560e1c46288c9129221749ce8e4f008237342c283470105161610a821303c607ac0f28e4d1bee10640eb409997de026470b43898d3e0c5a1a3c04f0b56394a04cc09917de0d1c14895df05520aac145872f1a990d1e04c8d311cb22fbc71b87631b061bd496588a712961dec2c288c717c604ac1c38389068e04ac6c1847d091e0cd44f58213167e170c614869f10520c5a72cc09908fa123c19a95d517de38dc6c186610cd219cc3378959003635ac69186f50552092c45191931cb248fc6b6804d265548fe3b18d6b0dea006c154824b243a24ec451887b08fa122cae68d7f0e5e0b2c6b9923f231e1e9c37286ff1b160fb4ae9c3cd17e548fe38e871f1b1e48fc6bd55cd8e2a1d2429f85470a8a35dc6bd8041297e46ec8f88d631ace4dc630383f7009607949b84e5988fa123c19a8b98813302646b44dcf842e084caee40998cc219ccaea80370b3e11f4247833517de38dc6c182170426373c04c92cb114e252c463939d17c657746d44be38692049c1c34099806e085c1098e4f0b062f8c5cb8349013204846ce4dcf806e373c9c98e4e9b9f0a4401b82ab0526)))) (q (q (ReplayFast.packedGroup 6 0x26eaae8ce1f1c5e0a7c70d533d842a084499e539ba736398c15b8e72a7370a741528e8ea50b4c3c4adc95b070d477e1598e66a1af0d149cd932a9b9f10a414d83fd17412e56942817094d31bf43ac44258132387c6b481270256366402e8d308133109410a82172ba202642128c291c4e387c212809918522e5414890d71ad2373c2c0848f090a00a470b830729f2229c432815f14d1373e2c08e171c4e00bc37d91df29f129a66cc8dcf0b6216ac1b282cd14d1574e27e89f8a1af026423e848f084a575401a832f0f0d360e02990d698531c1c01b85611b052e56af3847d091e1094aea8035065e5774ae98e1f185235a47138307261e229c463856b172a29a42d485ab1c6e2f8c6cc55e7884a575401a95dd1c3e0aac70b55e394d2389aaeece2f2ba7109404c8673091e19a424286fd0ada1d64394872f0e5a0d946e785b6a3bf477c28655cf806a5752a5ccd7f060e39526bbd4b91aed572670b82a71c4556de33986690cc219bc6bd83071ca5537e6d883431ce5534672483431b3952e61838e4ea90b123c2428217042604842da836497df2fbca70535b853a4d6aa1bc215042e35149178d6aa7731bf493353598e5e1d5a99fc08725264caa97ac04d267e4caa966c14b13a13a9e10a8211007e0f84102819297bb0acc7534425884a2f7471752878aba57225eec48f08fa2f7419795d504a652228f6cd6d1cf239bc9c18d9e9ad700740118d7697bb2f7404c8d6b0b721bf4247848523da556c1b252659c4e150c71551ff88fa121427e51ed97ba02646b585b90dfa578c8f6872d0ea947b633986690b6d373616b948893f327e450d8d9586e627aa6b5c7870131352636f87549a6b49940644c5da32a09d25eec09917ba34d462e4d45804200746b54d358dfa023439485b90ea9348e15494f898bb10947174c35807e56da5eec4251c5e026423e848f065e1ca438487670eaa2b2e2dc8780942b16c41b1483d85821d5a212c099091e085423e8217084a20f44eb922f065e39724ebc5a913ae151c2a292f493af35242a08d44907b109429f8e1f0132123c23e8a15065e2b2c2a38545107a35ac6bb8d7b00421c1c2c993590a3616ac6b185f9277235846c5804929be078c0f29484907b2e5c71b85ab056e20f472789d71b5120f62d582b708fa122c3838dd70b26010428d85f907e620f46e68d9313af0c1ca68895b17c520f624784850b560da4095801d056e084441e83071b3a02bc024834915b603144eb8c34907b04ac00e82b718ba218c90e930f1b3a02bc0248349018e2f740b0883c98bb04ac00e8857118a25645f183871b2a52fcaf24b97856e19cc33486610cde394c76986ef29a21c54aec4acb942a387c6918d531a6a1c5437782ab2bb2534250ac4251c3e123c10a8485042e48bc50a8d231aa635142a08d490b56349c1b4812706922b2c148829f28fa34e2565c217042a00641088ba913f22b6c1298be7018a16f462e4a15842e08549178e1f056e151c2a28d771d6e00642d5803f1bb604ac00e8ec1091e084424283691b5202bc024834917522b6c12b8c3713af05840b1883d10ae020a212ce1f1a620adc4eb8425003a04ac50a8b972bb62b2a5cbca151a62387c4eb8425042e08549178019007e04ac15b848f090a16ac4508b9710aa21748c9887b128215448f68db70092251473c873b237648643038e0ea3db4ecc62c83491b51383e6db8de91c1e25140a781e51cf206cc1fb828e99d7012402592191b292e5e00e80772782021c0f1804b03b23652565c12b003a085c10a922f056e084c7698eb727661bb449d894123d621742878077010e17840f1804d009647b47378e051bbe075c0f58b96942b34c470f89d7084a04ac00e8217042a48bc04c8709056e1d9c50a92f50dda16c42d48dad015e01249e0885710aa47ac8c988690a1a251408085811cde0cec3c2873523fe0a2a50acd311c3e275c212812b1429109610b8215245e387c6bb84251596361a212c217042a48bc6bb80230dda387c15b8715276652e449c8d7b24da1092565c0230b5235ec6758aca9cbb1c1c9434ceb8b624ee24ebce1f1a620adc04c92cd003a04ac72e943708fa123c19782110b5215444eb8b01182603142de8cea9cbb1c6402789e5010e21744a0874927421b9c3758e4f1cba572e2ae85932b9317e428d52cd9c3e0adc6b586ef004252e46bd8719009e4b32a5cce1f056e16a46c389d70e2a048c3a493ad2971536e318853ca99f07647005437856e1cfc33986690cc219bc72994e729860134024804b1da639bc6d68e0525d650dc20c82eca973572c04381e3009652160ec8d66942b007456549e5809e533a4ebc5ab0aa2387c247847d090a122c1b493b913ae27d4af2873b051e46ec90c861b085a0af422a832f142a0dcc4f253b9825204ac6b0539380b625d29c1c0af024e4e029b5c05527054c3e15594d0a5eb16a475b52878b26023291fc04f0a5d47b610a8211007e0652756c767252d397e3838d8283b30854109861d03b1396638b874a9bef013c026804b1d16398c9dc8dfa9bdb0a4415c82b11d0652847254dd78e0e15746c1c5930a3d350636f878891931bf44644c15842a1214245821303b207840ff842a97e31c042b1948497df2294041494f929e4b2a04cc0991c3d2b2e15b95da81330264719495980960794041415f815e) (q (ReplayFast.packedGroup 6 0x1edc71980932bd621a40328047084a1c6c4618d6b003a007c6b88d7b1ace0a046c38d63272626143758d7307ca362a461c71b0132011c2128085010e21548c9943b11860d1493f8e8a9187021438d842524fe3b4a434c099008e10947478d7f1ce63b8400e933e8f6f16c407f42819afe359c6b68d8f0a8a24a207fc0930132011c21280851c660a0438487b71d9a3a2c6d68d7b015e007446193c110ae2154431919310d24e9c737806b1c0a03fc080833b06923b4c3b38735252e358413f8767008e19a43378b970f0218ac2de85b914413586719870901321d9c006842504ce0bf406485810f01230e29f85470b8e3ada3dbc099008e109404288c30a8a1c64a6587190a8a02146b092a30f6d374e2c08db18dda1432461c099008e003421280851c663a3c6bf8db1003a374c04388552326230c704806b1ce635163938932918738cc7478db11afe02640068dd327063b843b38425008e021400e808710aa21a493680af05021c240498073033e4c6c0388ee90e6a4a5c461833b172f1d9c3d287810b721f943f185bd144203fa461ce33001a374c0238085003a021c42a886927c10a060498099008e10940428e331a8a2e5c0438857243a0a047668e8b2b6e47dc7284281918610940428d451c66024c5cb95db013201cc173828100d6109402380851a8a38cc0498b97010e21549368857243a3a3c72a8d7f1b623824a7c94ed27064c6c75d86f91dc23ba49918ee4972f4a6404c800d2bd2374c7668d7b0a8e3adc72e8b969ba715142a18dd71d7536de6ce93691cb52516af48e8b1d1e3a5438a927e91870214212807302962762049c073013201bc04982e7090a01a42478363008e00340428e330b5235dc4618e731c92398c6b689451cd535de2a48e5e9187026402388c31d2a3b8472d8d871d8225162a394e69187351494c8099008e10944a288b710ba021c461834f1722368c6bb85472971368e74785471d0d2516390932b04ea03f61a78da281270264034806f00da011c2128073010a38cc04982eb0b5229a407e8e951d0e398c6d18e8f1ae2151ca4640fd810a03f44a28db71b62367ca028da8928b1edc42a885d232625045ee8945293e3b825eece731cf24ecc7354a698a92171a07ec0851c6614fc2e38d6b118603f42a38e6b1c023a9c4a28ddb116e21744ac40fd918635ac6bf8e091ce6537c05780fc918736c42a38da881fb03f442a8ea712b2378a3dbd3c11ad1024e0498e8f1ae202640348da300de398c02380851c661edca4685a91d291ede29f85471d0e171e2c9892e81270264034806f010a024c2d495e48127121404c8069091e01bc1b1842500e64b32042ce33052229a404996172736171c495809900de0a4404996170b8e24ac04c939b00ce02122e3c5c71d1e0ac472545c7856e0aa472a4085ac2e19cc33485b70ece024c148848b0cde4e6c39a85c7248e021415b82a91d9a36c47048e55009e04a4384892b013235fc006801d015e4a5c13483e107c6378c3db814f27aa0cec42040858126171c14895e91bf63a2c7478df705621c64725852d0e1224ac4838099084a35c442f800d003a02146f681e51ba5171e2e382b9056e3a0a2e3cbdd1d1d024e46180928b8b47b47314093a7461cbc39482910dfa024c69891df0dbe171c3ae8669287217143c045c7812634c49d1872f090a1ca436f847d1d02140c2428669103e0a44733892b084a1bf43ae87810b8a171caf751dfa86e477c7315437853a0a8474153a385225062495c03b1255399e0498e67245d4d7e247848527aa550c9af533d914251f2917d5df1cc6392c14b8d3c94d329a471948c38dfa0a444614e678522584a726c0432489259e4b387c29c77010499e4a699cce170472696171cce051c1488a690e124914192803f29120a4413283bf042e085491794371c4e38bc6e482a50572151c70d8e2326be57147208e3b0f52502c423c847274529a6b0b95cf2c2e0a445344e4dac2e0a4400692451c9929a6aff8a68ac2f024c6984e67812634c414882150cc219bc1098e670e124914192803f001a010c13283a92c2e5714227845d0c0a389c71d8dc903ae17946f981e51541585e14894892c23388c15c8e2e9ccf0a44726d5cf2bfe15a4534ca691c9a0ab41508e489c9b399c14b8e4cab9f385c1588e2e94d31cbc53455c983ea0282495c709065a099a049d6172c22386c397892b2c22386c03080931c3e573cae456118126388c148829b052a5842b0bc0930522388c71782af056a584670b96111c3d024e1038092ac2b166c95756138dfa4d62b08c035248957462b7875c812758440a281490132024c03082910eba5742b08c2912c1f15ac05454bd8e1a52f2a22c6f907a251122abc2d70aad583614e834303d20ff4a79929304e1582e38182d30eb124de49b85b6ac13229493052878e164a1ab03d1950495581601e8595255d580e247847d0422085c07380eb00760cc2b00c5430a5957fe16e9488abfb17e43e755fb828a00c405255f9842a085c0378018a5171bec017928b049557de14b8086abeb106414340fd90d2464c13880fd035220e2af9c6a5046957c637482a50e9157be51b8a3d104e287274ec68b09522012740ce9d053a3a02af6d18709d157ae04c800d1c5e151c2a28dd71d6d57a674785451d1551f6037947cabcf23a427255dda2d2) (ReplayFast.packedGroup 6 0x4ee40498085091e12141b280ff0416171402e95e50ce61edc41e80910eb920f6212848f08fa27744e882d9065d1ede212847d090a0bf43ae809105c2574a339ce33041600342e28661828a58522e2c0931a61154e01786fb0495082e3db8e3281ff19cc3348d3d0cc219cc334805d0b6d024e719855301fe082c04988c324c907660919615084903fe71980930dfa03fc39681d881ff38ac2a980931c66171401080230422085c4618d6b01fe393a2e2c04f0aa6024c0428e330422085c2e2883d1186166cb0a813b01da048c17e832d010e21549368db7251636a49b48ec0907b171471980930dfa1d9c2cd87808b8b38cc04989290b8a1bf43b38aca8b8b013c0428425010e215493691931c3e38cc04986fd11921714397927f0da21c7c6c394ed107a36da494ce3301264ee40278085084a021c42a91931c3e1bf4464955b0b8b14942e295e529dd23260278425010e21548c9809900ce38dc9958e1a9187157c72f45538aa6387a2c2c36103d64c5c45545539c66024c2a9872f1191154e461820b1c66024c0428553001a026401e8e6b1cde150c00d8e790b0a1c7ca698d9e8aa700342a98098918709b41058e33012600343dbc6730cd2232439486618b6e1616247848506ca026410b8213027604822a9c6fd0ece1e0407187828417024c396820b1c650d8637d947286270c4c4cf816513610c4e0b6816713350a06396820b8dfa07662a9875481af228c43d81b2812701cc0428e33091e0844242809301ae14fc9b68da31c5e15142a3859b1d6e0764006801b007200ec4eb8ddb1c9e3b042d583690dde36a4024812906922b6c105808325ea215c42a8e6b243a21ec39d91bb23e2093490c860707ee05840d98e008417078c0f294ce83b302147198211042e57e4b0a80ed1cd604ec17e832d0e3636a47278933004246548fb40fd8076006206bce2f012601cc71980d701fa006c0118021003e57e4189828081fb035c2d4809301ae03f404281d92bf200f401c803b1d0e1edc09485ab1b51076604980d701fa07640428e33062639ac1b0804d1d0e36a4094820b010d0c4e38394ae84173a1caf2866083b338cc2cd80bd010a082c1088217001a011c037806901da4abc19681231aee393c0438e6b062636a207ec0d7012602147198211042e14240ec80fd001a011c034859b0b525854076812305fa0cb4043928b1c96534433040fd81ae16a40ec86ed0a12035c0498073010a123c24283650b0a398c74a95d500760b9c2a885ab01fa2e922c2c3612bca1614024866110d304a4043466190aa21748c9894128762f722c2cd9f0b0a01344ba4361827652120ecc0d7012657e401c81d91c3e04a41b085ab1b250d862d495f900761cec03786ed010a04a42c286610e2a24ec4a09213243a21741b080890b5633aa0ecc09301ae57e401d80390dda02140ec8869276616a46f44869810a035cafc8093007200ec37681d910d2215c42a91eb243a464c43d850f0b5201bcafc803b0dda0d8401c8073091e084424288c306d251f48f882ed08b210644948e4b049a15440b68a4692531cec675806f2766383c2a886072375230e078866090d357e401c803b0dda076439d8087009233ac2da8661a766161633986690cc219bc2d5922283b3003449d894123d6487442e850f010e022c02581e306c207646e2436186c216123dbc2131c9e376c3778ec10e2a1d2449d8941243a2174930808b12b23a7c0f195cd1c010d860b3824c8503393c6ed870912560cb413583e105d5035e049828101ae006c01180211c66084410b859b01da0cb46eb8e4e81af38cc06b8361024658521b0c0d7118602147198211042e166cb0a813b01da36b417e832d0092394404388a523ed035e719876701ae166c3db40d78076003404282fd01ae0d8490e91f71c2d0d861b088ff277a38aa1b0c2170426013c02680491cde36b41b081208f6f00ec01c803d010a084410980eb02461edc42b80870116013c026804b03c63adc6ef8e511cde381437694f12b9a3a8a3dbc0851c6648743db8ddb1c9e1bbc126878507a21c1476247b7a3d638cc4618ddf28163b5c382878487cb166c3c3428181260a0409180851c6608441f2804f0e321edc2cd961501d6006c01d82fd1cb647dc937852c8f6f1c640428e3304221edc2cd92af01d6006c01e803b05fa393c37789688f6f1c64027808510764eca1f2c0851c660844769859b2c2a5814075801b00763adc17e8e51276648848fb42818126021410a821104260a041f287b711863b4c38a886927661bb449d894123d62174287808701161784023804b03c638140eb84191d4607ac9a48dde90d302147198215042e3adc01e801910d2011ca6648c3810a576a3dbce33042a085c00d8003004600844618869270254b43db40ff865a03fa434c673042219a4330866f042e394c4348eb69187084410b8ec110d2396a3dbc211042e36a44348d9c87cb024c0428e330422085c4a2801b11850a0604980851c66084410b82810e360f9474587b724fe230e01180211d0e392c434c59d065a03b21f2c3e505011ede00d927e87cb38dc38d804d010a4a0a140c093010a38cc10882171cde2794724832d007603fe2cd80ec812702147198099084a0034023809301fe019c3db95eb050235b400e808710ba25046eb8bdc8503021404c80ff00ce))) (q (ReplayFast.packedGroup 6 0x1bf46a48780a353136c8d4561d834610229f0c69327c1586e3529256a32f463c8cb5619a7aa551c8f882872afe585e03593d6ac2b12e421f84e8a74f469c8cd815d274d5836b0681dcac2720dc84a540d8d72137ca06560d876605441f5560189120fcaaf8c49d100557be3f6881ea5834b0472355eb89020eccaf4d2dd2315579641a9094abbf1abc743532789624c9c1f555db824a3dbaae9c1b725b91dbe2bb859f0b7252ea17cc2f90edd573e07786b909be16c48c555cda9be35b2ae5c25707d5571e12b83f0ab8b120c19b55c3830a0faaadbc49b1ad9317602b8c5caabf398c8c1d1830465542673195090465556e32d866b0b3d552e439838111d213aa1e3d57d078e57caaa1c1c11c91526e3d1949aaa7f19dc8d055378ffe0bd424a485190a204ca9f3c1bd27cd54d602e80a4aa6705d40c28018a91b0394a46552d81be0062a92c175030a4b7608d92dcaa3b1ad440e55158d162012a87c4c704694eee08e93baa98708541d991a882330464a61550784ba06141f8538181ee131c9c054fd84de419aa7bd2c7001a4b0aa78c06b051553be35c9198a9db1f241f754e782f2062c00c54e189120d92a6fc88d09d5534e0df8e48a9a3461c27554cf8ece0cc2a06d20b00ce5032a66c48908f60fb2a61c113003152fe0ba8018a97349348d881dc908f211c77254b1807e099a444c88911d9527e2ae859ea9371374a0182f1023e3924902842706d91dbe2be876ea92b0ecc00c4e0180c23802a46c69504554e9e3dc83f28fd71fac9d3548382f20062428c85111d915ee1b2948306d115e62bc857b05f5521617b836ca90313bca408228a907019c1465481807203a2a3fc88d09d911ce1c08472a8f70ed424a422f835a08baa39c6dd0db21fd2a32d32707e5518625883d928f5516600b81dca8a31ec4372544f8d6a205aa1dc061050d50de41091f2a8170e94842540787524212a02c3d90929500e35c84df103d4f860c7822aa7b31e7c37253b986f648aa9d3c7e50dc939ae3498e6aa74b0bd4a4a51b5897246d29d1c8ef09d14e06351823492bf03c48c54473893a55ac4af898d08e623bc275536589ae12529a9c03b289d3b5e2598ed6a69306b43518232a67f1a2cace532d889213b2993c489066d4c8e3dd8930a6370ccc19b82f1074d4c5e25984eea5eb094417652e3898e53f296dc2a929d94b666fd953ea59b0af4a4152af853a4bd2951c04d2c194a6638d95f0929f009c4a7528b8556539a941c6fb28c149de2a0932c930b01344c2478b801e1e2a237c70b08dd36a62688da8a4df1a6c8d74b978e2a2e5a4fad5f913e939663758e58907b1be441e4d9586f63652932c04f2c01071e26c81c6a48f1a8cae34959803e2562911c4b32a6d474e25091d280ef007403b521b896254d2909c02b29c147b615594c293cb0ac44f251df809a52c28ddc02f28b110460ab8410a27b014c9a9497783ce25da739c4a51ce5398e3528e629ca713147294d7b895235ea60ac06318293fc6017949a9fdb016ca774feb8e1a5712787c6fd22793c2e341955e9dd31cb49b24ee5805a502a770c4b52a1d3b5e349951c9da7187c90d4ecd8082501a762c2cf29013b0603694be9d770a7c9d34eb780b24c6a753c4d126153a8e38f83491d3f1d8c3ca49118422244274ac4af044d392635b8e48865b1c241964e8f80865142745c2d929ed159e2b394029d0f01bc8dd4e8380864b8a740c4d12b5139e633d86c29ce71a24ae14e6f8d1213a444695c29cd713bc11480b323f9399e0c6822a9cc7132c4074e5f89521a2c4399189043a54cc8cd4e5b8d060594254821c9cab09ec96c4e538d425452728c6ab09b2206a237c51b0d2a11ba727c6852b39392e3529185131e08cc200880e9adb1a246b64e4989b6047c12046218e6e188429e4e0f904e382634e86c09c0b12d4aa54e0180ba0d9a6fdc0d92ae937de41b91f29bdb068c3624de9906e03ba6f1c69b233d377e0e993f88a0f141c1194ddb887a13b26e2c235208e04ca6dbc4b3044d2e560578025172936b635181a5046536a61cd85029b471adc6cfc10f231522b636088ad101d367626a95069b271ae426f881a9b1f493c3614d8b837e135c2144d87891211e412883309aff12c4a9283ec9af71a2c10f4d7380ce4afa6b8c695045135b6060821e9ad7137c9ec4d6780c20b140524d63806a0b44922432d80760cb4135440d8aee1f62205c40d08e2102a3c9c7630f25358696d924c99d70134a1d4c158aaa57ea5eed1eb243a4f725cbc6e90e89156e9f786af0ab61c0493b940315971a442e993a4944300bc37d850e93eb1c042a6947f00de148491a89d78d2215dc96249b180be05440fa81dc9337266c4d882b7054a3faa4d8cff1053a3fb24cdcf091e160a7c78740fd842a085c07e49698c361fca4a2c705264d24a6367882c919335a40928d988cc301b44b88660907b0f4412647b78e0e572a339c2cf07dd198630e8c148b8b0ff42ff420b8b261e020ecc06503c102162e2808500c6082c04c86611c6503fe05180a5040e0b92049c42d23e102160498d31041619cc07f80851c66123c2428c290cc2076404c806100ba0d8c41e87b71c3d20f602e8d988f6f0184af18e1b28ca0d0c04889f48ce70214717420b801a00c404c40ff812615ac6984085812602142b78d30810b38cc37e955b1c66) (q (ReplayFast.packedGroup 6 0x3ccc0928fd2adfb07ec92656e989a65bf2b18d6e92c61028601a80a0ae7b005c00a8120a8a3514433a4ce38d6a16a4671573b877a1252815c3cd079640aa0abc1570fed588e23096229c931a540bf8e48a32346447295739893a10dc78584e7a346139aab9d57309dd22ee22d88baa91b12d4a464e678d2612d406f8e66ae6f03048b58d6ca88f1344a23573581ee3712a7ec43929f95bc626a96f0ae670d3c87b4e4981c208920e9c1d31c915cc624e8804ae5f1a4c962572dadba5932b49d2dd2d260062b95c73724e9226e44d88d12c395ca6177849f10855c9e257941eac3b0eb421d961c900f128c40356af8db21c24b5756e58d5e5b92b92c00f002e0662aafc4d504f6132c3528e552abe10aaaf4c4cd08aa1402adfc6b70d2a24442bb91b12bd1101e1d684b92dda56fc203571984a65c62b91c78d2e2d5c8602d9276ae3f1c243c052bb89a612b495d571d8ee20ccab8dc4c1075a224ab8cc0e3065d1ed63da85db07795c5e1c5827b09aa4742b8ac55501455c4e0958f4287771ff41dd8494ae23005c00880e6ae1f005c073570da30a263c1e343d78f821a0c0b383d6ae0702dcb8155cd905a54620dac38b05e2047c6ce41b189365732004c1b5001206c2b85c68523963c2ab84c4452d32474a49ec93d0ef55c1e1af93a2ae0b16c411c570384a6039ab80c03101cd5bfe36c87a4a38713448e14169834e05a2b7ec4ad0a055bee3f693aa88eb06940f743d587aa11d2af7c4d92bdd5be626696f788aa13faa70c72d0dc90d7613d8d9d06ce12241ae52b9a5723672656c231033e32b472a881329c15ae61b284592573122472a51a7ad72223a1afc4a9234d02e61af80b8909311540554169898a1f7495c8e5282c305840b48848adeb1c0c13456f386a64faab78d185131e542424483c6addf1c0c19951a790e646248d383cf23351a16250868502da0872b76c4b909d14726254868b10e646248e443c789960f1a9a4c4c3269147266bd91c91009514e9e99547103d2336021945287a7223c46683d2add7133c1c684feadd3004400a80a0adcf00eca36568dad1a422a9ecc03f24b914de29b873c8ce719cc1f9520389b6480a3ccc79927b15b962db85330b955b8e3b485b6adc300340ca56df87de00fc1f656dd8026003407455c384ae570ab6dc6a5099608ca725c4cb1c955b660188d66abe7132caf956d78d22167c3358604adab4ba401a83eaad2b24e44a9879486db5a541b654858e62521400c56d385463d7ab68c6b9023e39243d193ab2d9f594c2dc8970ad9b1c0c37f83f0ad971e340788366aacb1b8c36f87f4839f073cab256c98e721fd21aec81306b955e617b95788afb15f496255498d62207a202d54908094ba61f596b704cd0c5697483148f071c243c1435d86ba10aab63c1cf03920062b44d6892d8b01ac1b1547b8ffa51eab44d68906d148b6348922ca98f3cec79882991e5d02e605c94c6ad87176c33a56c18966062cae555e98d6e57a2b5fc49909d55af63579652ad77226cb5cc84503dd17ae3dc815d0bd5542635284cb2a110c46ab592e9062154268c2898f2a115ade1f5870d07dd5ad63ea862aabd71adcaf556b380da07722f3c9091226161c32a85e6aa9f135caa7536587624d92283c6a30a0d5ac631b85ca8623030c3bc8310a447488c2409580ad5f0b941768061051d15e62bc849486a31e341a8412da08e04b2b56c033032923964728588ab8f0614ae356ab897e209427556a980ca075ab53d1a309d55a96268918aad471cdc3f856a18d6e4662b4fc2af21e15a767aa8f45055e3d62b1dd63b1e6a419c152908aad37067c0f7564f8e52593ab4cc88d09d15a5e178838b066145ae8b58134ad1f1a14b4752c7a58e00349585695a3d216dab49c1bd276d24f64a5893cad231a1424d968f82ca0872b46c29920cd0a16abc87a100320a141b6568b80ba01841b156898f420a341b1568783865592b42d52109fd5a0e7b390f7052e436ab40c4b104ba58b2b3fc4d10a0159f635a881d10361e5c3f5567b89021402aafc7d5033e557ab3cc0c1043559de3329675819e02eab39c4a91ad959c615982b7053a43e2b33d667113559be96e93b6acdb12a48d3566b905a02aa283c5cf0a0d15ee3d193ab0e7215eab34c3b10851599e42281f0a74f12a49d3561ba30a586ab32d24d00ca462ab31c4b10316037c11156619302263c729565f91fe4874127507fa0ca3f4c1a7907eacbb1fec416565ba5ba08e2b2cd6551a860ad46a756578cb219742db56559a7e3a1415c8e90aca715dc2db5651a4e61d5cb27c72b103d593601880a2910f21c44434eb59d6a3bb415c8d5eac97584469856498e72019c14555db9326394a7dcd5db1f71590e02e9643014120663ab92730e562062b23c72b0fe1591602e80a52c87003c09056418bbe19d2b1fc78d113d460e35184cb1ca606b48c1563dac7a0ab41509050ac7b3cc414a8f2eac7758ec15182a11e7558ee83682b91e6158de1ed84949b1706fcb1b8d8aaba71adc92695d3231558e61579050ac6f10b439c828b00ce08e2b1ac4b104ba062c1f5563380ce01ac7e3563180be0772b17c73126661fc2b16c031065d58ae26985009aff097c6bf562986d20d8c39a962780c20a32b12c39722fd588e1cb80aaac4314fc3a5561f80c24afaa1ac0612869553e0e7954e9a93) (ReplayFast.packedGroup 6 0x489e2bb9226b01f008c379850e849f00ac37c824eb01b15acafd580b83ce053c016816eadcf0f8cb7358098916121421448d3a27a057c43288b2915f234c9ab4385915e0e12c03c05d01454ec600e829d276157de01095f6a73b013414e8086a53f1c9c94f49478b0600a44a3939cb00b0fdcb135803805e5262c00c71f231d5ffe82a9067052e3cd2ac4c02f049d537ea6f86c68d4312fc35095892d555ff64138c9aaff712bcba44cff983a1de467f57f9898e03dc34f8dc494972a6453680c514955fdea9a85b6afeb052405556e1802a5b82bf8d7f117915a162569684afe712acbd68500afe3298403e89d8afdf479c35f57ed83465fae26190dcafd31a3c115546589620944a3257e7acda4a2411957e5a3a64a246d64169875a05a2bf1c4d3105954be1d884532a5d5f8633f89baafbf493c32649879e161f044c35649894208729fcd64927f15b662649670acf31a24b3c522388ba488a3c5c2110f1508be261822eab8f050cb6c55bd88be571aabcc4af2cfd20f6015883c9b5312b46d4479b894256f208bc1172af10be63cd82f8afbb123c042877108fa0cd2acfc6a52b3d4b5e03292d68bef01942fb488380b6220aab3c06d2acd5f6e25994e7292a0fcabecc4c51879350624d8d40877708541dd57d78d3a2e3a6bfc6ff1afd5ee630e97b8afab12fc25d84b918915f4e1f6860307d5129e2538802afa30644a7a57cf894a087abe6c477085903b6009800d01d95f2e5a08e7315713506b4c821e82eb05d46a057c98d3a1a7c34d8b86af8f17e41f7577581ee5dd2be2c69d0d3e2732be1d1cb2ad55f0625e8dacaf7f21cc6bd80bd09620cd42448e5ea303397c6bd8489230149c625e9270af7b1a7c26588acaf77285cbb7d56b13c5543e07b950e8cc7198cbb757b980da14f27e9c73b0dc93e3e34f95a29dfb3f4c77e8f0502563e3a7b1cf630a395ede34e9250af6b126c92854f5a9ea1812bd9c6d90a795ec6252821caf5f0dec1c08beaa7f3109c9fc93d2af5b120423b83ecaf57005c00880e8af5305540ca5659897e235ab2ad6592ca94a9625592a4a7c312cc9f057a789962eb20bec5d702f95e96799907b054a41929b2c21326c939be2528e6eacb3596415982b71d515e8ea7384ee9eab397c4914f539eaa3d4abd0c49b043d5e7e33d867919995df633d867918b52776ad28ab293835df44ee838313815aae24e96aa93bb27744df579d8e121e22bcdc04f24ed35062ed8d4090b7216c0d74ad795ae2b241bd8ac695af0e041ba8ad6af3321cc491864c944f19ec33c8a269eb35b347ac57978dfe1c0c1f657958fba337a8b4d169164527be4f789fd06e6287abc9c67f0cf619e45834f6380863d8ab38c69d11594ba61ff8bb89ed312cc0c5803d04453d6613392e89eab59c47ac829f056a3d527acd6711eb20a6c7b443b3876612341da9640af2312cca4a94e707dd4ba6974930d07e15e3e24e95e0af1b067c86e53bf898e43726b0c739277e3582a7ac92f07e105f61d9817ca8cf1c24a7a4d418766519a429c6d91a8108c634f885304615e2e25e84ea938327041be977cad1b5a3482a5789801e003409057878d6a500c26f897124995e1601a926aaf07248c4398cd1181e39cc57c54bf807252fabc0c8731ce5549e2589526aeff1c1c28d5777890211dc1f95765806652fc05356a796e25ddc59a4efd8252049c77e569dac060262b00c38107062e6aa0bc063006a0292a02c8970465437634f88530465433e3f5881ea19b0f74a024f4b8ff60ec4a0b4ae997f22824ad28ae89e8f3d2c8668f4705320ac4b4e50cd9e960ae4151969c9e8f3d1c15290cc9e973d2c8678295055a5a72867d0f9052e3da27a5d0dd219e0a847a550f18c3e49327b1c4b1007a0104a324f61891211ec1f94f539ec243bc87882b91ea53d86b008f6305463d82b00c2a50542443a838c53d0dc2177a5d1c175030a4eea592c7030dfe4acc1998331007258024eec381164927564ee89d49727525424a4b9186920d0c83849d597225d944ea8b9297232f845d1837f13e527765c889dc968f1b8436c87c8965b1274b5395f09387270c596837b07062c9a4e1c9c3138e0ddc4df4b2d968e0de45964d7181b635c2bbecb2d16760dfc4e3577b89660844371936728f55de6ab58b40aeef10f45b25775898e0e224eac37106ea2752bb9c5a50ce95dc64e583178d3e12f418b576f8cd616dabb6c449087e274abb3c3ef0f5a53b6b5b94ec93bb5d9c4ee837d13a12e461c0837b07062e42bb5c37b2ed30e045f4485190a213b2a2cc01328b15d9e1b98377139d5d961bc837113c50f1e4c7918505e20e3c26a83c6aec71a4c7705761821e56aabafc10f2b595d76739888d2d7d5d6e26b8da2aeb3043c94a5757873647babaac335007e54eab8ec4cd0a050f4e0b683d30d0954562548873231235eca8a80bd2e395d4e0d296bb1b59055e0ab97269b3f1adc2688d9eaac309ecab05751875a5ca2ba7d2ef2a16088ab7bc4af2ded226e261889aae9b134c45d47cb8e1a1f2a2c2c0230b095d2e1ad8420ae931a4c1145747895e58aaba2c06b051d0766b9e81d8ad535cf4b5457438dfa0b92ba0c0df2e7f05fc1114ff988c642527dcc41d08c507de7dc8ff882af364c257967f09be1ae4926841d252a03bc10887fb02ae125405c8397064e07dc1114fd39f36))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3c7038d4b25f607a46f080050a7e151c7668eb8a7170374148852f0a7e4d2c2a28e0b30564beca5d85fb1bc94d2e29f80dd0522353c697854125f6351c6968ecd8bf652ea6d2c6e90e8d14de24684870852037414884910cce19b417585371b4a1c4c394872d06ca18ac7668eb31cfe3a6c70a8ef507fa60da766cf2b090e12342148ecd2696124424383651d1a39c4c1c8ed4a69712442438365269637e4200860b19754d2e95383ff116e2414c0d8e11188e0d146fe4ecd8922121c1b2848d08523a147348dff1d4a3abc201860b1d99371e1ff8dc69bab3b2c2a18d5e9b8f1fec65488251989369606e82eb18eb1c0c3ff87fd0dc928566ad8edb0a863b224b5cd3b1ce2150c736488388fe121c3fd84fd105d14de3fe87fb2c8d037614882bf05a20b5450a8da501ba14dc29f93df11064dbca5d931f0bf625ac7528e71308a381a4b5d3df110617ec98f934b0e6260cc246848708521fec3f986070c6225ac7328e851baa4bec6fe496bb066250c23f848d07de31d44b58df91ba239f40f3938e98eb39a4757916d265525ae02d891f1bfa4cac7084883891a121c21488830a82380c7368ea107fa3a2473684910ffa121c3fd91c706ca60dc7614883b06631d229bc0dd1b4a285429f82d5057e0a4429b9833110625ac63acea51ce2381c75c938b278d25ae2a08e289107199c336862b006a11fc246870f2976147c98f85e10bf60fbc135948d11063acc73f8e1511bf37bc4bb8ef8910711fc24683ef3066121c21488df1cd237fc7528dd91d62100c305814f110631d40b18aec91bf60cc46f8df91ce2374473e84010c160f3c63a48df87fe237c7098dc71c0e1bac1e787a912d64d5a46fd3c7116a237cc18860b308b3b644bb8de0b0630ffc97d8c750fbe1ef46f54ecd868a310a6cdc70f1d9914de03180dd1b4a285429f82d1057e00d414884910ce2123433685372712056c00c85ab0176538c7218d9b1c521c5c9c5d1930dda4e2a29bc5a9142a14fc04e8537306160fe21f8ce48a6f0b4424382d509220afc1b282d90ffe1ff429b86e504aa11fc24384fd307d60c62e1864881bb285429f82d5057e00d4243848d01ba25c421581fd0c3a60c2c21c3ff19816106248848706ca12342158ec91cda3a8474498391d8560fe710983b985631bc1b98ce4b0730ffcc1bc345188d037616882d5142a369429f8035306e52eca3b85fb01b960de71485411c5960c6a3b81db0cce121c09f918a81bb14fc01a849108fe1234387851f263e0fbc13580dd305f30a419a582d8ff61fca9a5c6e90dd660a46148ef09b4b0b647184a1585b228549a58da51d9d4d2e50a82d9305a0afca078e749b4b285416c8291305a464c16a8ea9057e39d41688e911b4a382c3fe87fb0b5636cc1a18053227a09c4953871307ee60ec7754da580ae247c1fe932b1d9e09c49a58ee2942b60b4936919305aa0b4415f82911b4a2854c188ebb0e3660bc6ff8d97306e38541ff935704e6381c1a285b51c2160de9ef92a11c0d60be38d937b263a3acc9ef92a11d4936e63f88e7e942b0a4415f82d105aa60b46d28a15127647ac6dc87130e3660bcc194db985220afc16882d5305a36948c987fd0ff636e4c188ebb04ee0fdcc1b9839307b1cdcc1dc6290ff160e6936829123264cac13b83f70ffa1fecc1c87f90e624a8476a58398c0e14bc7165837852260b48c9932b05aa60dc6d38eaf0b6a503c7525837852260b48c9932b24da4a9c6df8ef50b6a4a8476d5831857e3872c17c48d090e0afc16a982f08561ffc3fe936f0dca39b43868e7d1dca374430e89b09b7336e49ef82bf306136e615f8db9306338b402d8e1ca2db3a9402d8e689b730afc16a8db91c3a38941ff8e429b73123424382bf05aa10ac14882d1305a36948c9849122da0d8cc1898371d760d142d48db8b06f36841a498358b5239eac18c555187d45b615f82d5091a121c21585589b4b464c243848d1cca3a149e38dfd306210ac74d83ff254e4d5c0298e8d1b4a15662ac861d03fa45b2c18d1931d0a4f1c6fe926d25423a34c17c55512e160b616882bf05b20a4449c982d1d22399438d874b26621bb47498c291d1160b649c82d505a20afc16c8291142a38c29b7c7ff0ffa1c3c372534b868616d46d94a15806a1ffc33887fd0926199c32f8a1526961c3cb9586e50e261cccc18897300f235dc777534b8ffe124424387fb26963a849d98eaf0e6622843d2534b8ffe1ff49a586e50e261ccc9d080791d854d2e384870d26961c6c9b78e7ca69725cc9e48ef0942b1244243982d305e2854c19934b1d4a39a42d893191b4d60ce38c871b1ce14d2e3ff87fb26961cc43d2534bb0664d2c9d08ec8a6970ffc1a586ed26963ae2c19ce71083e39b2c17c0350ffe1ff438786e50e261cc4c1798319d664c7c72c8eb0b05f25cc9e48565263e147c2c98ef0b05b60b403c8ed4b05b1c6403c8eaf12e63bbc20f8c291d85366e70e8e211d76366ac15cecf1d7a150c6a758298dda1bac76358278e4e0a4c89e91950aa56096184824ab047018401a82bf014960863658616aac7209cab14a298ef228a220fc6ed083d607e2578222b03b1ca439a82e6b03701643058530b03327ac4ec837d1435605e1f092eeb02b531c15882a520a1433e26a90ceb02723b4486919eb0231ab4268924cad77068c92b843b2d75) (ReplayFast.packedGroup 6 0x1fe62da8d548fa300ec191813982724b0a3c4c0dd0c52352c38d82910ffa1fec3c4893923264a9c13b8d5b07ee60f23c4c6ed0e361c5e14887468c530a44b90408b8ce6037439f82eb0522022c02792770a8a1c6438b85378a8a013c940408b8ce6037439f82eb1c4a0014148808b1cda013438d853726c2464c49c8da50c511c5e998862991be3afa29bceb90ffa1fec76486a10c521cdc4b886e70ff214fc1fb85fe81170a443768547011647ac49d874b06961c54c1a983281170a440028e2501161c5c2a386ed0f1221744a0834b0a6d1e2614880051c4a022c38b85470f1224d43e88e7d1dca37423e8c5470dda1ff43fd804d0bfe4d2c1fb81eb307a37823c4c6ed0a8e0a440028e2501161c5c0a88537009a17fc9a583f703c638b430e96b28a6f1ff43fd8e710a6e39fa38bc5470dda121c24687d50e2e10ac3a5893b127247ac8c993611ce239f40368ee51ba218740a881f903b9022e2a386ed00460a443ff87fd0e1a279c38b874b127624e44a091eb232621749ae850d26c217842c087d104ae09441f487891ba239dc0f589610112022c6b7804902464b0c6d049e78e1a151c37687ff0ce21ff424986670cbe279c372972b0e261d2c49d894123d621749ae89350bc20fa43e849e78a8e1bb43fe8e71069624ec8f5935d0bc21f2249ace7f1bde01340f5934a8d431ffc33884930cce197c764972b1d7119ce49a86a10a8a013c38782910ffa19cc4f3938f1cf9279e9b78713107720ec9e446738d4224d438780dd0e7e0bac71287fd271e4dbc389829108fe123461a86731d060c8c54a8d9b03c6279a6cdc54526992a5600e801f1ac9279e2a289e71bd615740f58a94986b17ec2ae94ba93cf50449e446a1926a1c3c06e873f05d6389400287fd1a764e3c02d80dd052211fc2468d590dd61574a5d85e10bf634b433983cf1d060c941cb8d510d424d546ad46a186de1fec3ea861f1902326c64988010d4124d638780dd1c4a1ffc33884930cce121c32f848d126a34ec6a5972b0856610c6ad493581ba1cfc17589e7126a237c768493593ce389406e873f05d6199c387865f0ffe19c4249972b08fe12346cd854b297617e43398e83064a39dc49a90bc93cf389406e873f05d61c3c3ff8671092611fc33384870cbe12344f3972b0856366c2a594bb0bf219cc74183971932339421b8cc093cf1ba41488e2526de1c4c0028e71009a279c76d8c351272464c13b83f70ff6187c3f94c35a6de1c4c6d249e792864d8249acde7126a3bc229bc6290e6e1fba002c0dd05221ff424387fb091a10a429b82d3000a350c7348ea91bfe1c6c4f38eb31c2a30d475093a126e65a8c75253738e36013449c8941232649b442e93570a5e069c9a54c3581ba350c1698ea91c2a01343ff86710926199c32f870f2e563a9494080dd1a860b4c7548e1505221ff49b98eb1186a09443e553738e364f2261ace8308fe123461a85f92ecd38562a385451d423a9439b936e93cf03740028d431cd201346ff853705a63aa4148847f091a4c7445b919310ba24e44f38e150a7e151c2a28ea11d4a366c74197c72975385672c8eb1186a376400f94ac93cf14dc16980051d5239a41488dff263a464c49c871b064a36947554961803a1ba44f3426b8b061432002c53705a6037414887ff0ffa00143ea8e1526e639d4705804d26c207a445888b710ba531475e80230112020cc158961077e591c135825527161b92135c7252b2609ac77386e70e121ea476f89310ec616a477156478076360409285ab1b65531614882d31cea4d8445b885d03d21f549b7938b1d060efc4b0538f8bf21f229c5c2d31cea013414883231b02007404181251b6616ac2d8873ca6e714dc002848d090e10a49b98df9080233029b9c7171c2a0a449b091931272369471ac8df1c69458e7368e7114d239da46fc7ff11bd385616980dd1a9e34ec6978291263a464c49c80570e3603748b187470a7e1bb43758d471ab236462fc94ba91bf0c943c148b58b523552002c53705a61234243842901ba0a443fe87fb000a22d4b518d5a916b1ff43fd88b52d4639fa45ac04d116a1c4c39b8eeb1c2a4f1c0f488b72326217449c934b1d92364429f94bb0bf617e446f534b8a8e531245ac04d0ffe1ff43fd936f0dca1b9c9a59373116a171470a53738ffa1fec9b9534b8ffa1fec9a59373916a3baa9a5c7fd0ff6151c76488b58c361fe2002c53705a61234243842901ba0a443fe87fb26e64dbc0028a1512d660ac3fc98330c0e22d46dcc5450a8e3ae245ac0dd2696352a002cf2b0ffa1fec00287f11ab5001645a80051b7122d63fe87fb0fe23852002c3fd03d2001448f93c71d9d00163fe87fb116a22dc97b885d000a022430380230ff23b226dcc7fd0ff636e29b9c0dd1e5614dc169848d090e10a414887fb0e264e2c73a8d3b1bf239c473f8545271e215493693730a5d4e3e0f4854500ee02246b7802329c639b29c5c71301ba3cac29b82d305224e2c3988eeb1ab6385476d8545278e07a445b919310ba24e46c8c07701124f246c8801f1df20c8c61a8deea7170374795853705a61234243842905221fec39e938b07fa34bc70587f31c0e151436c87130ffa181c29788ff120a47ac4a093c91c261f242fc85e11c061bb49ae538b8e260b4c06e829104ee22d445b92f710ba2414c1686072716)) (q (ReplayFast.packedGroup 6 0x149400287ff0ce2124c333865f0a763a3c38788cd26de24bca5d82fd04165cac1df87130e6616042f086a10a5a3bd42fc8ef30f521f0c4b295d68a5b4dbc3898747125e16040028e8f05fa24ec49c89492326477c9ba8a690a591a868b18e7b0ec624f46d2453b800a14ec76386a11cda47a474383f70b52181c30d8ec31d921c543a387a9127d1a8638d85a91d861d1c49c919323be16ac6d545739d7e237c744453b8a4a00143ff86710926199c243865f091a1c3449a820b2e561a842158ea125d239b2284c2610a4a14fc00287ff0ce2124c23f8667090e197c3fd848d0dce1d0c374820b2e56458c28498290d423afc49a892911be10ac7508ecb09fe3a241ff84e317691426a5d85f90ae50fa604580051a9e0fa43a18bd687d309846a3870f26de1ccc6aa86670cbe1ffc33884932e56356c389853f297629a41f48d5112961d8c46d87a90bf235621f4d36f0e6635544978581000a3a3c17e8a6926ea3542130c7ff0ffa0984372853b0ffa1ffc13086e50e661c4c333865f0ce2124cb95820b01ba151c376853f07d234ec6ad8d550b5634a41a780530a1234fc14f853792863aea284c8df1aa21d8c3ca895512ba24c445c87a904ea356415189351a850fa60028491091a19b401a941704ce4c549cc815b00320cb6aac810484c303742a3853f02c31c3438486ed0b560584023806d00de018c6978d3b1aa23564694871b0b5235543b1834f04c2178c6ad42618f52100c36b88b904f1058636c85ab0e1a1c2437685090ce211fc32f866d0a7a16a41968035007e00ec1308d511ab234a46aa8d2d0c0a08ac692859f2f72186c38a87630bca160c0578d2f1ab62c1c64680510f52058436b432d8db216ac384853d1a66096e00284910ce211fca0b8c15014e052405d8335003205d413140dd811638c2049c4910ce21234336813f028a02ec00c9765262a056a045c703011501e68f48d2b1d0d001600282bb057a01e41f4853f1d0e1cec2488487091a2284bdc861b012501e61f4807901ba001415e82bb05820a4439d820b04aa096c90c8e310a6e0cb43a6894110ba37d439bc04b03d24d2a29bce851bfa012c0f4874d275a4d2a296c5ab1b690cb66ff804b0a5a4ecc2d48eae80f338a403c832d00090fa603c8e2c865b1c3c716820b8ffe1ff47e940dd80f2001415d82c101ba0a443ff87fd1a9e352c39d86e50e121d3449c8953116a34fc6a78d510e2a1d8c2d594271a5101e606e8d3300f200141608e3080f3001414887ff0ffa1c642a2832d0e1e4a5c29b87ff266201e41058eee865b151438c804f000a0af415d82910e6e0cb47428ea11d620fa412b8251274214b6011893b128247ac42e8db1010e1604091812b025235d49618da6865b013c148927706590fa63fe87ca865b1cdc763832d03c607ac0f48ddd1c0617f490b432d8e6e3b1c00282bb1d12151438c804f052214b4483890510be2504044807712e6007c6bc8ebf1bba0fa419647378522151438c804f10751c5e3fe87fb0e721fba2f1c7fd0ff6178a002c0051c390cf63fe87fb2d45001644180dd067a0014148871b059e34fc38b893923263aec694873d24da24ec4b291eb0e6e356c98e8d2f0eca352c02d94711a9601940ff89351ab21ea437583f708fe197c3fd92071a5a13bc3c48d470ff24a7c3ee8aad1646058c0b287c28ff314fc49785bb0c911e262a08ee48ecb18742da8d3f0922121c3fd83651aaa0d1463987dd18d11cf61399357068a1fe46a547378e6e0fdc20e92fd1a5d1cde3fe87fb12d2471c6a5945f1aa91c5e19e80dd000a220c38d82910e8e1bac49a8d588bc71cdc30d87ee867b220c19e85e30a8a013499245e3867a464c49c88830e36001414889350bc615cc3a345e3800a24d419e91931272220c38d98290e2d0cf60268883000a0b3c148833d0a8e151449a85e304ae0964128845b0eca3a2475c932b0e791d962b98ceb0676375cc1d871b0ffe19c424986670cbe3a3474c8e932e5616a474d8e970f5236943b191788bc71d942f18e888ecb4cac2f18eb90e7b16a476145e39d06010c248847f0f1115ce37486eb1de229a476c433d800a1ff446188830e7a25ac2b9833d1c7915ce0268291000a0b3c441873d1c4224e49958ebb1d8636ac2da940f1d710cf6441873d12d624ec8f598290e364d749918291000a0b3c441873d1c4225ac4a0885d004624ec8f5804d30524d742f18db1276233ac19e932b0ee615cc472876492d760a4148834a926b1ff4461473d800a0b3c7108291009a4cac4418ebb26de1cf449c894110ba4ec449a873312d616c46d7496b91060134940873c926b1c3c6c494af281e3b5239ec291009a4cac9b780431106001416b92990e7a1cc46eb8eee8e7b4a64026932b1d764dbc38787ff0e7a1ccc49a820b21791cf69b7873d14d23bba49ace5926de1ff439e85b11b7a230e1f187ca9107001416b8e308f13538c6eb83348ea31c3c3a894af1b011d46248847f017a29a419a46298ffa1fec3f787f10c0e0fdc3144673809a0494a434005800a38c471280dd05a631d4395875119f21c0c04586732976010c248847f091a23642fc88c3294e0fbc19a8e828ce71234243842b08fe25ac50a888309fe371c6ea8edc8c534cdc94f408b8ffe1ff4a7040059c4a001406e8673011634ec6a386291a961e2402985ab1a51) (q (ReplayFast.packedGroup 6 0x1c343c487f11d911fe6027801f03d602223f8d26d0ffe1ff43728739254239b23c4c70d04c21ff43e485e10a1e00049de452f8e3218a413087890e960014a6b870d0e3218a43a182610ffa1fc47598ea11bb200b43e485e10a1e23cc93687f91da61c5c6ff860700b214ba3fcc7190a4a098400284870ff612348b68e690a5e0a943038d430fe61fe421447f185720a8c15a8e1d0e1a1ffc3fe87f11ab61ce437247f18ad6608c0a48e208f130984758874b05720a8c15a8d591cfa220c74c46298e8614ec1308005126a18a47738ef90e3260a43f88e7d11ca24e43a482a5053e35643c48e9891cb1fc473e805b0e321ff43fd919324da14bc30387ef0fe61cc41fb8ef326ae4e4c9b482a51d3236f46ac856b27c518a63a186291c851fc63fe87fb0e72106c3f846298a7609843fe87fb0c52239438c893d0fde1fc4303861f083624dc7368dd11bf23b9402c93f2927b18a432f866d126a181439c893d1cda37442f28d10927b098429d862911ca24de49a805b30521c64130942a91cb3af46f28ee511e649b44728739254239d2472c7fd0ff61fbc3f8860708364a7c73a46298a76098400287fd0ff61f0c1f082052a161b9c36c870908ca1fbc20e841b0c0e24dc4728ebd1a9e3b7c73a80230c524a7c14e88ff1d2247ac191850d0b06360249bc56b0bc602a2472c7190ff61ff43f786070a4a3cac997852e91872f143e08bae916b09843a248af928e3602441c56b10770524c1147438a121d0c3e5c53b1c611d0e3e5874310763b0c376872304c200143a2893924da3adc70887f924ca355241dc72304c216c44578905128220ec3a286e9110522be13080051d6e4ef402780551a521fe46cb48839b6a3afc02a86ed285520ee13087ff0ff61c243c085bb0b7233ec4118cf48ae71bb437485728ff300d42b593148f971d0c391853b04c23bb477b8ecb0dda1d1449c926d0b624ef402a8dc28f1315ac3a8c2070eb11d0e29d87430db21d442848261000a1fec3c489351a4233e45eb880b0ad63ad23c4c7230a76098400287fb3052348467c8bd70e8a202c2b5893b1d6a47ac3e18efb1d961e246f847c3807e52823c9c7a9231d1d9675582b91aa11d4629d85091dda202c3a847438ffe1ff43a186e48eb3052405447438a761c3438486e70e46098423f865f0e863b7c75f8ef10e8a24ec49c91eb24da1e2475b93691bce38346da803f03f20544032801901663614014850f0bc208a492e47438ec614ec38686e70e4609843a185090ff633e4690862f101634447768efb0f76465a3a1c70d0dce14ec13080050ff61d0c3a8880b12523bb23a8c7fb1a411d0e3b187230ff61d1449c926d12a63adc9b4918f0f52384c6de80650e861f5c67d879317b215ac19d8d5905160a9473e474399e648fc2b58d588a7715a429d474185424d8239ec8f30daf49b493245e3892211fc2f146a18ffe1e02130c2610a7e14ee002875c8a131b3cb2e44938e521d62130c2611c610fa66dc8d4b0a82351a130c26107d238b42a28d3287d3098429f8005092211fc01a83e909265bd4131826928da1c242848ecf1db214ec05485e3828a052419a453b80c260cc02f8e071ce201746d78667090e12340f1808f040e080c75285e31bc114260028493119a00d4b7a83e900ba017c030853f0d4214ec0a280a91c52121c24883630a823a446d98e750686081c28446a184c2001424988cd006a5bd4a3683e900ba017c03081490d42150471846a18a7e02a40f18667090e123475e8e6d1b56380c7639833268e080c7508ddd0bc70f3c350449384c214fc002849108fe124c0548145029238b42f185411c5260bc74745e384c20fa402e86670ffe19c43fe85e31c61124e1f4805d0cce09843ff86710ffa124c36b8ecf0bc71c0c2f186e48daf0fa402f82611c0e0184738805d1b5e023c0f183bf000a199c243848d30661a841038ea48d43090421a82a307fa10a44e98b2b01ee497a249c3e903c60efc02f80610926150436b84350e821cf423f848d0d42380a3a0c47f091a39b4350c2030d411cf61fe82a3115d1b5e23f848d040e080c75086a1a63e0fba249c4931c620fa402e82610a7e19c43338703126d124e1f4805d0cce098433884931c62178e39485b68a13382c73a8487091a373c7544493890e12441f4805d00c20d8c04780050ffe1ff4372870304be3a448e089d487d314fc0028035014a124433883e92bf604fc05d43e9800a00d429f848d0cda142400c42618a7e001424983e9282e052429f826109260fa4002803500c6029ca0b84910ce2121c246866d182a16a409f8369017651f400c853b2eca05d40ad931303f616f449798408a770014248847f04c609a438483348a134c549cc815a89270984045853f000a142475e94bb0a76393476f84930de217e4773453b811600143a88e8e8927142404582611d7a1c3c29f936f0e663b8c5348edf0ec60014333865f0ffe19c4249972b1dd652ec2f08713119a0efc2fc8ee70f5214b63e1918f12c51426130853f000a142429682b70e820ae4152853b1d123a8473688df0bc624d4a3e91e91d0e3afc7648ec706760d641fb86070f52255c761453b8a4a00143ff86710926199c32f80431d1e1c3c466936f125e52ec17e820b2e560efc39985810bc239948b18e691cfe39eca5e93751cfa25343d489668a5b) (ReplayFast.packedGroup 6 0x5f048c395e0978b19fc24d92ec976b19f424e92ec975f5fbc3424b97912e5f02595c8292be12c1e92784e8952b5e044914a698cfe25ea50ac6bf23ce1e6a44bc8970d7d279e26397e493a7113c2804973898e5cd24b5c00528a9259e41690be92cb0e749c24963873a257622d80aa9197113c4654937895624da4abc4df2b51255634a9586929b425c30590a09293150c79d4947a1b2434414e8f4e927f468c785493d9b0e486a446c88d043924de1d8844f07dd24d624e961492530ec422784cd085123de12883f091eb0fcc10283ec91cb0ac494148dfac7a5ffa461c923116b462478548af8d3a558a450c38d23b9220e26894dc90cb11749524847899e49ea406c6f530491fc618485528f270c24c1347838cb213ba3b5c5ad0ce91d9638a8da486bb13641ae47438e46606a399d3f721251ba61cd84fc8dab136c8c546a1a32a5262333d7c31ce518a625585e38762113c72f45738956140a297c4bf09d110562f28510881f105420745058ece1dac1b4442380c24e5a041c125010509ae025826a867b464c936940904ed09ae01081e9055a0222130c04d276223d412dc6f304d505860a7898281bb1bd406e415f8ece5bfc3c040dd86120a9c125409380860014afc94d8800b00142ae826119f1022e026829d21ad01de10380a6800f050c08240058a5e098400280070ee201dc06e808b1d9e3af46a786f302be3054457809281170014381808b1a9615b474584930bc6096c76a40dd80ee001c2978261000a037475c8ecf0de61c0c0b094a3126a378476c8ee511e61d5c38987290e563b5476d87630f2505862978005090e12347528c750e561cbc76d8e7108560a8497440dd81ba01de03b81608417017cae441618a5e38b4049c5a91c7101de00386e90e7e098400287630e2a024c2118077041605847448d3f1d0a595419e87491282217439b8dfd0ff6154430e8bcd12e22f1c49887d71d350586049820b00ee108c38a8261000a05842a88e2505722f2219ec7150ec61ba41308005127625543a49299057215cc7344161800e1ba4130942d1a8e001c3748261000a47ac1358d2502c24d4a105c07708461c5400387630dd209840028505127624e48f5919312a6388449a86290416351c6ac826b1dca349419e8d2c8c5300142b9d37728f9082e49a91eb000e1ba413080050416477c7368e7d04d63b946b78dd1067b0c8cc0b420b800e24d438a857304160a94026827707ee0cf22b9c5ab1b790cf638a8763067a1ba42b987a9126115ce2d58dbe8a0b001c37488b4884714bc0af8e8d029215ac12dc0350f1a001433886672fed057e00287cb1c41024e0038771000a01dc049803500c61554a0b813f0bc6096cbd98266812701dc1b78715000e1ba413080050922121c0498d47056e1d2449c919302be4cf4736415f868a33aa049c0770e2a001c3748261000a251c049815f1a4a5b9c6ac91d704c200147728d2d0f8605862a8816082bf0984374894706de1dc400282b7276624ec8f5980f0bc2057cb738e3d04c23b946e58261000a0f842a888c282bf0984002849108fe0cd47f58d8d1dca35941f0950a8127001c13086e9128e01dc1b7873f000a59549d9893912a6024c0af833b068a51f46b7415f8e2a3a7c003409384c20dbc39f9655276624e44a980770e2a001c3b1800501261e5419d834528fa34ea049c00504c2001c9d980230f1a01dc4a0885d02be2764094893912a61c543b18092841716ac6d0409386de124424387950b5622841a2809282bf0dbc2488487024604ec9ce808706d20124049d47d1b4101de2978e2c800f14bc130800501263ae4768892b0e12237c6be8e8d0052082c76780071a9600d413483bf00ee0ad4752850507c23b643148de080ef00144958d7d0052082c76780771daa09849d9893b23d61d9203bc005000e352ca3382fd125635f4014820b1d9e237c74682610ae616046d888f723d6219449d815f1b5e4bac7389833053e4e82003c005125635f4014820b1d9e237c746870904c21ff415b812b000e4ecc76a85731d5a16047388db111ea4e72003c6ed000a24ac6be802904c224ec4a091eb10c6217436a850f00ee021c17e85e103c6001c02580c71c0e08640b293d91bc1082e46f8e8d000a24ac6be870904c21ffc35085810f060bf41058d4b0e6639c42dc84228e6704ac14e804d273a215c42a88632326057c9958daf0b623b52105c0052ba1024e13080050ffe1ff404587431d7a3b7c495870911be360410586e51d2200a473a87130e663b8c1a287f11a9e00d40318555282e024c13447f1853a04ac026948b27391d0e71a87428f9715540a494168e87001424884870e864cf4710829f1c391b56130800524861b5400d8dd28ecb36c42c085728e870984002855117911b563ff979c8c531bb4772884723d61b54a1645738ffe5c7a135c02904d514ee1fb8607136114be0028bd70a1215cc2b5852f0f9618a429d8eb52caa237c40087648e1b24e493687888ae71f2c3a182610ff615cc3678cf719fa208438c867d0d3a1af44908923131e4624407880d08d6132440287632d2a2e5a2b9c62908fe121c28082610ff633f466588251c8d14be3e58629000a11fc24387fb0a5e1bb42b98ea106de0ad449484ff1d96138c5e1452f8a5e24ec49c91eb0e1a38f23c4c71924c91c36936874304c2)))) (q (q (ReplayFast.packedGroup 6 0x4d2e25e8daea67b0e3c1788d9d17ad264615c8990880f125c20345c580ae171218fc005063d2f1e24b8bc68577001415d51a9842646a220ac02d08291cde15c873682d310ec0b452ff89aa4bfa971c69f25c54cde00294569d630134758420b8066082a998c4ad2dd53b7e0088ede9b3713346cd44238592108a997c2df2ba10f4637d9588849f0f441274cf788fe33da992c77d274934de0028d369cc300147305323acca52e239cc7392909101e21b84068b8b0a8c2e2457b89ba15ea7b1d77f1ec54c7625997a28767122c1d952ff8726558297dc6fd2d5d4ba60029460a5b7009c96d52cd800a4b326bfc6fd1afd433600290cca5a71334b7b52c38986587294cc45f2b854a4e26c967ca50b1ac476d881aa5075684be04dcf897a373a940d47d085d2c1e58386c0a4ff11dc6d1510b86de45b48078343221549ee21a93a2a0ff137424a4d87896a361a7efd5f3069255f269ac0271a6a092a5c8cb9120fe3f7c1a28fd0a167015c99590c1263a42ca8dbc1a3207138de8db90729b33386c6cc834f1c6d04c60608130a4bf126ca6f524b89323e3a90bc4bf242d490e439923f924639e2910c4a11ad9485e41397b6a4131aac40e51e18bda4a42098ced501ee04c28efc1ff08cd477627d9074a3a3208c729510f89620faa514c451145143463b8973088e343447cb83091f350f5e887847107ad471e34f9256965719f459544e586e613928d8c49b2d325a428d1d5f32d9655f2408c69d1021465e33e8b2ca30f187c3245179931e21fc1a08810a2db1e346cb8349068a3fba449c8930d01251e4a3916d21ea0a5c7b2516d85520a4c7ae5163b02a531c836829720b5443e78591a31b5d43e642195e6a1df1284b8450d9824a3d0a868c30d0616414a865c477085142ee26a82f106d2084425a8495076e0ee475f8feb819e54b2514c27b2465245651489ea921704641b4489180260034073488fabda08ca32ac2bf2c4d17a61d8845307dd086e34481650436142c448888f121624542c386550bd13f4e25d83732eb93e3e25e837b29a2543a77dc1a521b93bde08793b69deb136c08682389de71de47694ef18f46492a777c4cf072245fa099c87502653b66257868f2a023b642774eeb8d6e3b9e8c596651cd53b8e34d8e9e9dbf005c00a97909db71fa43f186e49db360440598ea69dab1a7ca874ed3893a55342754ecf893602fcaa597ce9d931a7433c8823109b21347854ec7904e36ba761c8271d693afe1788363237237941974ebd8d5620ac269881a9d73126c446852e911307cc44484e89d6f1ac440b4eb5897e59c2283c1a50a0d3ace3ce87970dc90cae0108297009a581c13b431f863e0cac24a496da9321ea4451896d0fbd3ac614e932a81930c2c06440b3816600e48c64eafa3163ab623b82289d570fc474796d69d530e04a3f959c90d301244344ea583ca39c2750cebb252653ca00ec049003a020a74fc6790d812e56b368b951af53a6e34f94050d7d3a6639a8359081e0a2274bc13b25853a4e3fa8f4b0fdd0d2e38d804d0dde0ab40108e9304ee3a5c044843b28920d2a74bc6ef25a53a4e38d86ef055a482242dc04b03ca053c42d8e709d2315dc4974e8d827e54d2745c1f90c3a152c2fd864685770aeca6c47cb85a21f2a744c1ff0aba4a1c9ca85910b161862742c6d710a939fe2fd92309af319f434e8d789cfb018416293989cf7142472349878d06261a73bc0370a3939d6a17842d050d39c6010804b01112f760a881f500662f72736c6bb105939a691092609ccb10dcb764e598e364bea678c38b071e0292645cbf30ef2323a582cb0519165c2c6784e4d809a57da71ec0a3006608aa1abc3572be9050e0a193469c735ca44744e35859201da710c719287d38760028d370612354270cc0051c31385616d87589c270514b264df9824e37e2708c03300be07d40514e0d8db21fba705c155236211dc2774e07893619fc7c7821e978f11145e3421b82ca086a701c0fd066137fe26995489bfb122423d83ea9bf30aac18392849beb03549a74df1a06e3cd40f2901a9bdf298c5d98445178537963848eac81fb03f404c4003a6d6000c93f4de180224bfa6eed09b0bca42ea6ecd7a51bb23cec14e906c9bb30adc14f8f309bab114ca354dd386de10d4b784dd1870613b26e7c3812d7d0ebe1d7887e9b8f135c0df84532925370e08695ac9b7f0ec4a844bcd8cfa2f326dcc67f1c1e493c2974db5a82a248a6d9c2f1071e0da26d7c497088a13a236ac6b30da936b635588168a5f126c2974585855a16126d5c4d910392e460788b909b4f182c83c4da589963686ad08dac9b0313346c04d9b889e48ca6cbcff52e66449a6c6c4cf071a47426c4d07321820d3c7f14b91972241fa6c3c0d9065d3616252968e9b03113ca494d7d8d5e18aa6acc4cb1b590a9e8658d59054e0aac14990f89ab3356414a969e9af321344024d75895e50ca6b7c4cf23c133de2488cf69acb00141974d5b89c642326acd0ef0532443a6a7c4571109352e4139658919712ac4654d47898a235a6a1d7990f3534ee7b88d3b1ef51b5608686d49a7715047be4d2f8c6a53fc99c4d2b897613aa67ec4ad2a3d33de002833099eb0594b3c43e987d260aa679c82d2a353236252830b043d211e1c6884698eb12bc27e4c35821a4a525e6c49d24a1285633f8a14978f) (q (ReplayFast.packedGroup 6 0x1d9486040658e320aac377936d217a57644064003a04a1c3c0018025003e3ea47a0856127d9000e3878043003a42dc72080031e82019415f8061012625ac856873500aa4304041853f277a4e0c4808fa9273e24ac75190bc810724bc2de982280cb000c7a0870f003a42dc8398ebb1162218c2b08c29125e4fb485e85811f52049c05780c880071c3c021801d216e40947208e4302520adc03281eb03ca424c821800320e63aec45b885d273a14fc2a2936b0b4e42b2001c419057a53040358287051a42b419d87130a8a000a032c06501061524856408380ca14fc15b94f310aa49b402493bc80cb0adc75090730252390472194bb125e019485683470b2642f2032c9d71d0d00768128e411c8601947f18083210605c4856854d0ab63d0400f8129003a41cc013829d20c2010c29b94bb00da178482181e5029e4a8c4ac909310ae0b5c43b93cf2de900767218e410ab63d04094801f009201bc4fa8537007a41847d482a9060e02bc00e8101067651f416590930496484c45294f2803b02bc00f886b10da218c90e8859018e091c0b1801c82e3020c84180651fc64094a53855f1f5200940b89073052624bc1959060852705c483994a71f5202bc093855f0e0216042c990bd01922184433895311563a8c860849305220b04965906082e3529c7d480af024e157c3808727004e41842e3892f217a160418580c911a62184148895309263a8c860408380ca020c812413da4fa4302041c5631fc6529caff8fa9212600949978f41049604f414882d3058e020a09ed4a71f521c043ad84931dd21cbc86090ad20e60a843394083a0c20f2c8398fe30092529c7d4808310ae215490e9193048e093496582fd0da242f413a8e5d1b110196812813d00ca017403390431e8241cc149906102e2420c16985630eb905c600f814f03ca011c006829d0ac652ec2f0873321260b5c3ad96f50e520efc8608171291e4caa09ed0251c8204f4830933720e6158c2aa90830b360b6416b8f4121261cce00f824b294e3ea409592af12a243022cdc13d20c2010c2b185552106390499b90731c8614dc856805b28c60bf439990c10b36529c7468fa91e8204ac86b459b85360a742cd47338e521d6a2cdcf4100ef01dc849455585a61d7229bc0430a9a48d4a5289d7297504f6812813d20e648ec84194a70b563ea4856832b860e00ac9b18f41055204ac0278bf10596424c1258bee827b159c0139083027a3d0414b804d0e02390472187270282529c2af8fa90b624304aff90930a6e42f437a830d25961d8c19588a3231e0fdc1fe926d0f4e410c2d785a50a624dac30393550aaa146c94887d88aab145c31d85ca8a6f157c2c994a9089911c6aff90928527009c841813d1e820a5c0108701001a0194821856311b24d042909025218a17840f2814f28890a06a0790ac849707ac46c9024848720f4862413d80ba04f416f9442804f092c7a08e43004e42b472082432142156c85b871b0dde0a4c39985371fc5090e12187331fc5090e0178027215a092c7a0806305260dbc121826d0686014c1408fa9006211c409185550b524304390932b116222cc90e939f101a154c85e82fd0b3603fc37e87610f0911c6017824b1e820a047d4803100a6009c85682930b5205148608721265622c490e880d0aa642f417e859b01d202b46c1428180a6009c856829308e253e2125c24b2142008401390ad050214ea429c97507e9092e0268027215a0a4c12590b70e36214c9958ebb218216d47f14853804222c48c9921d25a24c3c406853f1f524db485e4733804e159e2d590ac8a7716ac7f142818686009c85682930a76203485e8567050242da2b3c2930e36151c675919325a10a060138281215914ee02684719146464c99583f48497009c85685ab1fc60a4ca538fa904960fd62d490c084971c84a3740278526016c90f824b004e3d042a190a1294e3ea4183812b12a2435c8604027849614fc90f872700b60a4c01390a1005e1bec29d83f5212611c4458921d28ea20342a994991f5242f417e90c50b36214ca4e4471a65644f486085b11fc5009e90f85670b021c9c02d829306de090c61494a7217a3ea423892cb004e234c4518fe323264cac13bc5b12181092e90f836f0486092c7a0856d04ee428461494a7217a0ccc2388c1284ef487c1258f410ada14ec29282930e6609dc84982e103f602a2125c02104963ea4095935a8497008490f8293294e428437d940f114623cc406824b1fe242f417e85810f0d487e85b921f216e1c9c149836f048609b429f85450a823d04850853b270a00dc07f930f00ba228c7f1919322794e1685b836f048609b47d4921f0a7e15142a08f41214214ec018859501fe2244b6e94d50d2612d42fd84eea5a31bbc49c8748a43f1bbc14992d097bb3aec7f1453b8e4e0a4c0a2813f1f523f8c1838027227a234cc1388b10b02428490e856723ee42da13bc277204a0d8445188ab24da487c94f8a210c0e17840fe864684ef1c9c02d8bdd116223fc13b853b253d1cce85683f520860a4c39953778b560d9a9bac2b91e814dce8128bdd127517562ea9226a6df115c3f94ead847608e432c8eaca6d7147c29093698b22162c9b0c5ed0ce9190e33a86170d92190a9aac011001a07729a7c03528f14c1e394960a8ce70d3c33993071fd94d363cd91e71bc5) (ReplayFast.packedGroup 6 0xc10280d700863d0400180411c82390c2fd883f0a421b640808545215a52d429e4101800601042fd9553217a20fc0218f41009a1c6c00e8e411c86297c03285950b1616440aa8fa90c864b2c85688a3067a054482140d780060054032c0410bf639fc41f819507be16542c882288087000c211820120e6009c3ac9082803b000c148801d2126010c83082b105323d04211907280871c3c3e1401d8522000c02082b9055e0a8c7a0906120e64d3c38794bb031209a2001c01d216e000c84180432126019406b829105720abc1518f4120c241cc01b931f269e1c3ca5d826704d201841908cf12a5e50ea06bc0d7215a01940809043027a010c84980032106007485b9025028643144c889771e8241cc01b81491acd050e03280d7215a010c849801d216e409498f85f91e8252ec2a287f92c124182032c0d7215a010c849801d216e409429f85651e820ae402780648203040409ec01d216e1bbc37590611b224312080c0432126007485b902501ae42b4001908313223d0401b810081af3904721854b01ae4184a5d892f0bda169c91340d78a96010c84980032106007485b902500560abc06b8f41006e4c7c8628101208625dc0f39073241a1cec162980482030524a3b40d781ae010c849801d216e0404839824b069504060219093204a007485b926111562174157854b1c82390c76095df1d0e410c308895902461684c10840d0b95035e02190930006420c00e90b7204a390438c871b0e2a42b483990c10a960aec7608e870e9e0d6483090430c0e3d048f89261009607940a783f701ad010e0019083003a42dc02180838e32020c85640438006420c00e90b7204a3904721810120e60b0c0b88f410286007c83080430e1e3b1415d92cd26a6099c856806700d63ea418c85451fc6410c74c812503ca04f20a1c10120e6000c84182c302e23d0400e90b70562050c7d481610aba090a0b0c01d216e000c84182c302e23d04158902502c221f490e8595107a4a1c86242438006420c0809073058605c47a0824325e6430400e90b70562050c7d4936d217a1d8c3779025005650fc49d921d126220f412687a7218a0efc38595fc8487007485b82b1204a01bc03590ad2086151475288570aba48749a0824282e300dc2b2820728f1050e0019083020241cc16190250286431498f8f4102e20a4c75293c120863f8cb19835682e3000c841801d216e40940b0828110f9050e0019083020241cc161801d216e409441e88a310f6050c0b081711e81058629f82c30a8a42b49e691e91d0e4dc48214143a04a20f490e893b003a50fc85b4101803a42dc812810120c20a6413a81431e82058401e8fa90552431441e88a3115621749e08fe3281e159a154c161007a3ea40809061003a42dc14c827502863d048128e411c860a4c7528e8920850a4e42b8281a43a0aa20b0c10120c2007485b829904ea050c7a08161218a1c2c2fc922882c3013400e90b70532409441e88a30aba0a4c1404143a04a00ac0019083006e159498f82db27c6081c9a180a7028643147f19043008e3ea441e80af02c109d608090610006420c1258f4105b605c2125c53f003a42dc14c826d009a15148568293007a16a47d482a91146464c12582748553409441e92cb218a1edc85e42938006420c7208e431aee42f414982fd061a3ea49f68595028e1b64a6a96dd0b1a17d430b853c8527007485b8299204a00ac13691f71146464c13a85a9049716ac6c441018006420c00e90b71c82390c16781010a7e52ec2fa85ed02e23d042a290ad1d2252da0b8c53f0ea104060019083003a42dc08082a51e8215949a385bd125d0406001908300861c3c16782671c8209a497493531f5252f4862801d216e40940808f410aca1d42080c6eb009a00943a585ff127225041fb919310ba09d4044808727820cec0f181e502463f8c82182372d51020e38d871520e6430403782c325e501969e187f88007000c7f1808300ca4184021801d216e40942b2931f218a3a3409f82d5057e51dc849907312ee410a03bc291056a01da064d2a120e5020e0018fe30ace3d0400e90b7204a007c0329061010642f41a3812b29c63ea2041c0431bad01960018fe3003a42dc812802b0556019406490bd010624ec90e930f23ee3ea417e803d0b3a3a5a041cf41216e0aac04140c99e8242dc155802b101a487449d80838ace15147104065a16e0aac032921d127630a404181712159020e85e90b70b6a020a032c2ab261e47dc4068fa905fa42f42ce93108007019400185611e81000e032853f0006418400e90b7055640940158049025221a4945810110ae21747d490bd243a2504383859d23ee0bf404690c10e2a50fa032c00320c2009c839801d216e0aac812802b00ca0cec1a490c1019242f4406921d1276092c7a081290201092e812802b003a42dc7208e43251e50d484983f702e242b4aef8ec10be2410c86281e7241905c637787190e8d040600e90b700064184155902500562034455885d004e41cc4ac89e520863b0485640c9800641840139073003a42dc812802b00ca0d24860873506760aac377836f0e0e4db47d48127015e4c3c1838d351156160442e851f001a00dc145828f1e820bb44ac84192085031e2d490ac81272034184895a80cb0aac6fc8fa926da019485e90ad101a487449d85a90107))) (q (ReplayFast.packedGroup 6 0x47a4a3e80c920c200d4c11934f02224cf46ea82628193010c839806101ba4e64812947d23d23a1c30e808d210603247d480311c6a424ca35949681bb0234841804320e60afc83080c91f520b248498061003a42dc00190a10b5205148609389276639a481240c9803a42dc8f683f4818f00743a690b6811b010c014907280f30edcac14029ab8e0b14a3e811706aa0cec8f483f70e760ce47f18e870c0e018400e90b71cfa18748129043029e0144014909300f2079c1db81b3003221f401a921d24c24182014d5c71f5202bc00190a100524d1c09188408087007485b8043053e420c1519093010f05249a340438086418404390bd1ac6420c04690ad018e4c647f140c7810e42f400e90b700064284376804320c2358c841808d215a4e4c13b408d8086418404390bd1ac6420c063808d1fc5031e00190a1003a42dc376805310a502360219061010e42f46b19083003a42dc38d800321421bb42da90c112ea4ecc1a280571272410c8c9827307ee1562043c04320c200d400e90b70e36000c85086ed0e9224ec49c91eb2326096c7d48087215a305416882d52106424c75d93c71fc6410c09b9476810f000c850801d216e1c6c37692ce8087010c856801d216e0a640438939232609b42d485ab1fc6014c0804087803a42dc001943d2141010e00190a1003a42dc14c8043120a250420f4043803a42dc02d93bc804f50a4860401d804e3d04ae880271e82010c00e907280cb0b843ae4027808641cc00190a100ca424c0438543215a57fc841802720c21c0c2ab408780ca424c0219073010e418401395ff2105021e043904300ca424c0219073009a000c850802329460b5c81281e5018e420c14e808910ae21548f591931dca3ac486290c12dce506c7d482612179021e0329093008641cc043808d20c21c0c16b80c721063ac493990c0818f0194238408d808641cc98190ad00ca424c0ff80032142008c01386fb052e420c9ab82dd07ee11941df945c810f4c0c856804326fa41ca032c04320e6013400190a100460a840328087116e2174482808903d2410c981813c80cb019483080032142008c02190730a7e150c856872d260616acb05904321064a8c7f14087810e42b402190730542013404685a9020102362b3808780ca418402190730542013400190a10046247c7f6935720860cec1fb808d120e217c0638089010e40940f18123007e054406492dd2d5103260329061008641cc150804d1fc604040948569260e420a046c0430191019602190730542013400190a100461bec03280dd10ae21548f5921d24da154c126949907820f2404685ab027b4a84856408da18a1bfc17e800321423fc42c08a2124da464c02190730df638fc7f18101011a42f418187750b5242b43938fed253e463c1a685cf11c61eaa080d07321823624a4840dd808641cc0268003214201942c290250542008c1359043260642b402190730006428437d856928b60934a4c83bf218a52742fe95b080cb010c83982a1009a000c85080230a7e150c856872d260616ac821949d07fa4314a4c88a3232609c42d48d888087000c850872f29120a4416682c1058e0b2c7a090612106424c01180430a7e150c85693030b56410c7f181e929e6215c90e9499293a4312021c065204a000c85094890582418437d82cd1e820b2c84982c721060a4408090ad009e4b6c7d4804310ae487406e404380064284011886904d6010a06ec0032142522416090610df60b1c84182cd1e820404856804f25b63ea401182cb21260a4406e8553217a0bf41f2410180064284a4482cd1e82008c1659093058e420c16090610522040442b91eb243a288406e85532932178485e82fd26524312080c003214252241668f4100460b1c841829101af21a429d406580064284a4482cd1e82008c1659093058e420c1609061052207ac03288ab10ba53cc7f18567018f150c3fc4065855a0d8200ec2df05b2420c01390608007000c00e88d9216d010e82180b31fc500762ae80030082180c86286eb003a010c0328f4101ae41840109499243a24ec0809553217a1d94860813d25ce031a09ec545018d04062fd800281af3b34001406580ca000c30190c50086007437580410bf639f441f94bb2aa6420c2c09061217a0c241e68249114e48744a5893b0ef61b4c3a340658006180c86280430dd641cc2fd94bb20c201942e2834b20863d040fa80d680cb000c2fd94bb20c241cc021801d0c0643140328f410a8a008485694991d16228c8219193278d019683980030bf6010c10180d720864f1c458921d00c9035e020815100be040400c4065800617eca5d90610082554c85e883f003a4b2c2ca8fa88087000c0218ecd20c1010e849801d0006180c86286eb0082010c06b806520e60b0c16490831e8200842fd883f2aa6160485e880d0612229c90e894b12761dec36987488203010441f878b24b901968498043004e420c16d8f41009a1c6c06b801d000601047208e43040a17ec41f9553217a01942ca858b0b2205540a88fa90c86410c965894f215a0cf445140d78086000c7208e4301ae41cc013908305b63d042a290ad040a17ec032883f02aa162c2c8864281af000c7208e43059204f47a040438006390472180431e82035c8398101027b151485685fb2bbe3a1c308840d107d040600e8bca81af) (q (ReplayFast.packedGroup 6 0x5b3ca0143cb89760f2a2e3c6b50b8d17fe26886b30bfe220a368c0d101c20062332d24f1269195693f822685a710dc169464f8d66174c34982110476462c75795bb090e4ed2149c1150525190e25a95308c07062c96e4601afbe13aa2ffc0b3249917c6b3192dc8b8f20dc40d44e7aad60dcc27345c58bb6072c0bc93f4838706e40e18df48b6b3ab42d3c10727c9167626895d28b37136c08c82388587161426b86930472462c0e486651bea0b0c2ad4585820e569a2b3d2270bae4b7229bc5372529158633e88290d81156e8fe937e8a6f041c29b4559895e1344773455789a2050c9fe4555904e13a22a6c6c90d1e4ff410887fb1a3e168c2f7454b873645f22a4c07d111114ee94a85b52f0d14de08191fd12a9147eadd93f0892739ec33a4471907e5354bf44423833e3bda1ecc80907ee0f6220fc7f30005103628e851b001a5eca1fac03700c6028a1f2c1732d250f7e21f91b087bb1a3c25a9173016613ba1ecc7f30fba000a0e3c3b108a6071a1e5c37b03610f262bf8018878312ac94d419d833a20a41aa819c848304641204357910e04d21aac82319d10d3625f82ef093243e21a5d1351efa0a848814347868e44ec2a19148868f151c2a29138867324746f7432ba30a263c7ef43218b161804918430b84e2479c91043078d0e0c0e4118e0885db1354ac642db9e16261c4c5864f121a3a7a169c49d236a57c2167c2cf087610fc64142cf950210dc54742c39bea504c05d42c1852a4a9a15dc38b1b390ad63938e851ce10ac62c9977e855f1a7434f8b8085531b0c34e869f171d0a660df95ad0412040c08391fa819320a406442938d6e15dc34a92dd0502121c23f924d231a13ba140c2111c1619d213bd7991cb509d61bd925084e319ec704426b8932485a133cf67054243da130c5cb0282595a12dc019032606640679748849712d411442438d0610e41d69568843312048de42018cfa1b0a0cac1950402291c0b68a928403058c0b38afe832b2b8c53f8165190d05c63b396e282c30514018805d2562381470941518686014c13841438cb2493209ec1452e0104de24b9216822f17bc3234101896635c206ec4850cd2207206dc0db0d2a1adc0878eae81af20a45da40c98d3e3e3a021c98f230a1a940218232818f19f442640a789623d2a046c0f71fc1020e0cf96b480ef4a542d88de880df137490440498cfa20a47694043aaa2398a014cfe521b23eaa013d54727a6205a00ec051015e2102001c0032142007485b80270a7e15042a390ad1e82010c024908300521f2c71b40498086007485b80032142009c2a38f410a8242b4031853f01b9010e00e90b7000642840138541215a020c3768943003a42dc00190a1004e151c7a08541215a010c83087cb210600d42d480630a7e012430e9043216641cc39d9823057e16ac32a947d014e375499e944c8093007485b80032142009c2a090ad0a7e3a1c83985ab17b9010e0249093004e14fc00190a1003a42dc2a090ad0106151c7a08e411c8600bc03781fd0406410c812814f24c20f2c45188a9232621e49bd980b20e6086474380290b5616848418fe30c2e010c0288fa9107200c40a28599015a039a037c0492126009c29f80032142007485b8541215a020c2a38f4100c6384c7d48043210600a40a490732712028c812801124c2228c8c9937b208618742d592528087007485b80032142009c2a090ad0b52430437680428093007485b80032142009c2a38f410a8242b42d490c100c614fc37682071c2a384c8418fa92a224184021d475060e229c4638be30a75009e0218551000642840248f41004e007406490b6809b1e0c9264027804e42f4037807720e60a4400e90b71c82390c15b82b90562420c849804d20c101de00e90b7054a0a6414f8f4120c2358c8414027803a42dc0139083056e01be7a080498ad6010a013c043003a42dc0139073054a0122013c043003a42dc0139061056201262b58f40804f010c02482910006428400e90b70dda390401392f321821c54966803b1f52475c12d4049803a42dc849856b26e9009e148801d216e000c8508e411c86004c006806700c201bc7f18f41215a0ae48498ec500920c8c18c8fa91d32009c12d40499d8a098c13383d90db21b6c90a828905f6103a021c0032142007485b86ed1c82390c0218f410046012414882b705720a941589083212641cc8308077009a42f43a2893b23d636c412d85811f5200ec19181472dba4b32026c709064a4914132800f001a0f741ec919d242a1b7c17d840f050d012606380431e8224e48c980d7215a01240469083009a16ac2d4810105862f22046c94110ba035c8568003011a428206bc0032142010c7a0801d2f3642da064d79b2159012684980032142010c7a0801d216e031c49c89410e1a464c856885d0e6e410c2d485ab1fc60124080861d1d0d02360218f410046035a041c01d216e1c541fa404d809a012c83993cd208501de00e8083216d010e02180771795010e03b801d216e02348568719008641cc00190a1057e0b2483090930192107ca2593728193410c02c801d216e000c93b90a080ef007485b829100ee418415582af21061d448494077808641cc030801d216e00d441d807721050236021907300c2007485b808d2106032406ec2ab00ee00d483040c9808641cc743861d01ba) (ReplayFast.packedGroup 6 0x8c416d411981e2074433e811913ea0b6ebe286c1124246144e583172be6287a118c46f17c6428c5168a330a16289208cc11901e21aec0e8867d0c96174c3e582db04621f546be42db947a3b0c50e411981e245d40e8862f0c6e289c301823102320b6c60986af10a6287208cc0f103a245d43178a270c0608c406f80cf0a7e1aec41884b50c0e261427781190cb61964b5a423183a2067c54d8230823327cc08c880e930b02cca7390af208a01740338f4320ea1c9c94f8985120e425442f83e11c9a418a301c4b50c06088a16dc9ab1466281c0b382da8c0718bc30181d102ba0b6c69dca051d9228c216dca3305b6281a301c4b5044607448ba862f144e03c4125865b0cb2180c40787d50c56067c118c2311395203ebe286c11242203c51e84cb1d86271a301c1790c0510ce1d8843293e728f476196d913e51df63bf877d0dc92cd659a801899e312fc763480fa30a263c11a880f1399221e443834a826704cc326446f896a11bc7b14ced874e0cba675c0052c6d32b625f84c92fb12a6e0678a9a992b3c2c5514c878d76172a120c4db048130ce21f844518f521d60b382da826b193443a8134868f0d1c69d4b35a5564f4254dc0df2b7522b632e80ba86db214c1b6866290a718ac3ea8ec28c9f24b447796a71ba22cd213ac49704e9152624b8e64837707140dd436d8f1a352a0e8cd2103a20db442985490cfa3b5c26586bb062e59c446b864f21b915262659175096a22b433b86790cf613bc0ae8d010c5e2a6c6488ced088a125c2a448f7a64218aa429c36d03a2132c35d917511ee3b5cbcf885291ef19f4456c4cb096a1aec4568693256a399c277825b0c5e1abc29c967121ba1f540cf95b8915b132c35d8853ace2235c86e83890c9f1f543c6819f01e24c849eb436d83a20db433e84cb11590db633e836c8c231e349eb436d83a20db4265869f0c0e1b0446b8921124624b48c488ef14410db68ba84b5044e5e7c48084cb0c9e3b54af996db11ee03c40cf82f110a61abcb3888d70faa1e349eb85390c2200640b984ef02b6197424083b7240a0db2609c4b50cb6176c12584ef01be066257fc0632e2928864c78e6316565cc4bc787a90de2392c4b748f78cfa30cc57f8c4c8c9f22648c29189124209c46668f0b18f907460e88b8f03a223dc5b8864f1dae45d45ba8e0f125a23bc10886bb14b224d45b288311c8e4ee44708b508c9f2dc48ba84bf16f2256452c8daf16b507463278c1311ee28840e895b308c61aec4189095150210fc63c4a21982656cc47b86bb077e118c1df88310f9a425486384451441304e6748c130c9f12d495a8e6725ba193a609cc1303a2320a609cec919b12fc624e921697df028ca3b805d0475046635984db231649340e5811896eb19e433d8b7497c719f4ad484b72b560704359890117c523de25a822722ea27d45b88b8f16f22dfc33d8e09124624b48c488ef097e127478588032d5615545ad87b9070610d447b8b3497c717148d095750cb6033c00c80692d6a59c25eec7c116e92bfe785891b1c112b8eaa393d31bfd2a863e08b5a837706ec00c4a9590462e3a549d2ab092922b6357869d120246840ba95750cb6033c00c81c50a7222b43154a7f904628ea523c823155528863e08aa08c9f399c32741d18b8a598cb3792dd03a256ec95588528be317142f849f592022796ad484812b56070408a969307ca560a4aec39712b92646553879b192925de00a800d033125d6234950892d7059c0f747b18f6205642ef495b80f6111c0f84959a49e09c24a7c21308a209441d88f4b1bfa553cb1a82f32905252ea3995652e55229617888a4927312741af95e0884310843d996c891ef060447b459b86be14ba183d67323ce0c1a026c4db05e212d4480804d0b3604649f39677231501360db8173009924ae250821e923b199c6114905895a0e5c8e14901896a5d0228ac7fb0d72489c2eb85d509be145246fc77f0f9122b63ea88ac91a71b448f248c788c20e5c63a48ab819e196cb4993e702b522a64608674914f1a7c5c24865871a2192452c7a30af6363244dc87323011d6e35b8e490d2a0a4c9db875b1d5d222694495ae910f0ae4b69487b91be21ecb1d487daad6309243dc7032ca121e60bf80df303d21b625f84b9197d14b6378852c90d71ff491b47618ec21482434c43f1979219e03e8dc4900f1a0c3e088068437030410d486380fa04d2430c3970ee904beaf99047025d20fea6a883f2611216636790a290af12d477548538afe59d2426d4c311c20772420c49d0cfa20ee1bd921684d70e0413540d1a3ca244495a80d12d8e166a289c5130c9120e6a3d8e928ff3324c3cd8b188fb30e5cb4247cb8d26092a064c49d01911ede7038bc5024e0c5a3d5c0f11de11e9e8e4892286bb09ec1ae431fa3720cbc75f83b9063d0d761ae80f119591e0e07b84c700f60de46e2477baafe0a1c03593fa8a9b545c34782110ff61aac68f8ebd0b46153490886748287598c8d095750302196c06793e7028612040ad96928eeb133422a8c748ecb226c92b47618022177a3adc0d127cd1d6625d92508ea320ac8f9474d87621144aaf474b924239e23a4ca951cf11d1e2278dbe8e8b37d4b9f473389b21fb42e3470d9cf6275a385c70b0a351bae3cb92848da71f54acb456789b21f9440f45158a2a145c75985672cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1df42cc86e704be3eac98d9063015e0a4469a48f5934a091c0e886bb258239144eb925900121bbc4f885770d5e12c42e38eb70902120c3ce8d8911ea32243be859724c536260ba86af04be097475989b70bb214e40e2862a991312c48bd88f506de1ee48cb46ef8d7616e4325436d81e25dc20e8ca2500d2002412397e10d762694643853f0c5e1abc99090af151223fc90e8249074e074484295b324b2270cbe284bd062e437436080f1033e248c1b68873135626f4b488a3284930efc17e829104a2418c12485530dde428c2b190b893e312e425d89f083a3119c84a976d03a2276a48fc813123d091e1238c891ac31aec41b8d2b9c8e39144eb4c8993ea091a582c37b07062ea24b7c6bb1bed237e25f84b916cd091e46f82470f6f19fc3db8b8a927356ecac148dfa3ea1004ad997d5048e126c46f8d6309d5237e1238d210d3a604a200c6bb00ed091e03488df048e193449688ef1242002435d92c1230a25246fb88351c8a23842dc8b210c9610046e8909508be2b0a46fc64d125a23bc03491f51271193e08a811b096205d4a92801904ba038ca8383eb264e0ed446f4247990e14cc29f86bb00d2091c960864d1242461400483bf05fa181c4b788351c8a42bc4a488e1035e23fc483921d10be5ac42ae856b0ad2428c7a190b907a2418c128864f08ce1b1439bc737212925be35d8df712932b7476a8ab888032bbc7258ab8848f321c299853f0d7601a48fa8009077e0bf43038949080220d4ad99085215e0e9c1488251035e418c47f921d048e09241e8801b0dce48a4851494986f62b6a49cd3b915b51006034949b0801247e9928eda92070dec69548f98cfe1eda440c541215d1c4e64e87131a29214e38187548e875fac655472399a2030457c47138d0a2c8a378c923125a23bc49c452996aa2dac43a8a56849f2e045ae887514b5002600489a5049d100651c8ce51a122c7c1e58c6e849f391c7228d88835f14ac950852900aa41d438f8fe529d2430a0a6c6bb1cf639144eb85ca801300243268a31124621cc03489bb0d0a2812004c24f0d5e01a431b8e7b1c0e15dc00489a51c8a19f43e690c7130a05348648ec30c26186c33a90af0b32165c2c881af2146425420085430a823d0c85c875d265e0b64199440199124964582414d8f9a431c31b8607080242bc37895a102991bc60ff8205040e41148138f4319f2151403f90b925f21d74165907488031f3486387a91c8a15dc73d86070c3a185c82281af212a10042d48597218642fc378896e835f1934496859911de06bc7d541f983f2146628c85411291146685285471e7107e684b90990a8a3cda0a6d0950e461ea40a6904511f21d0a0d7c435040e5c4c276414d833e07e40ff86c5204e42541e78b5a8013093c31b81e30d5e01a430386bb045a550c0e08df9001220dc33e87cd12ae4934ad5966f208a431c8578481023605342ed8059130a056c0d7862b10a6080c10288811ac22c147a19095116e41d403f891e8013093c0e095430426381c2bb8e7b0d5e038c00486130cea49342cb8de8801337e412781c1045a381c0f186af0c0e1aec31585d90a321c4c41b8003208a42bc02c853112064bdc0d78009029e100481382052129381e512824e9bf3093c2d595aa8a331df40718df92ab616c428c4df9aa8637a492d4519a64a14643724de988ee120c19a833704a60e9a10ac2152d85375607784df2e09269635d8836849f18442dc89a50d76184441a806905fa14fc0cb90270a6642bc54488ff049e1f348634a898c0e14a4295872300b22a22127d1eb243a3b9412790a30a46418a6e2cfd91f42049479c4b3588c60b3caf249f38b5256e24dbcb3501a600624d2c6bb13e50c4e18989b7134a058c5004dbf9f2a3f1c0928f269b633f1478d81251f2136463fd82f120fd36264eb89f4807f0cd4199803f255531e626f85c693eb1aec31785ca80d327d4318806913ea1aec76b89f3906e496463c82cf93e60b3c6544d8381922dfa6becaa116fd35de1bd8b4e9acf2dc434f86c31242461476a8c529ac70dec6374d3b98a619344909185144f3b545b849f5944e34ec4fa49f3859e27ca69dc6bb0c9614fc41b8607264215a42ae856b215e42e48518f430dda0ae49f44a898006187c82249f593ea01a435d883724b22a2263cd2591ff127d64fa87cd0d7626145f1c837218d2a2666084b90c9a24b44778a2d893a13a24fac9f5144f45d4512c6bb2d6127d603483bf0d760bf441b9259212a119c32593210ad615a42ae8251215e3d0c85c90a320c61c6493280210dda597a4f9ca89088a31e2219d2eb0865261664187c119b1203e21b8b068c0712fc490892d1c9623bc2aa41d1887a2682034c6030c62180c03481d10cfa203c6ef97c51dae1b0449688ef143a272c4d4934b1409203e33e846e8c07180c03481d10cfa181c30895ab0f975f143608921124624b48c488ef139628f44c7957d14422872308c6bb0c95180e317806903a2084431b86bb0cfa11bc9608a3d0c06238469d46038cfa11bc6ef97c50d82272c490898f147a46144f987d50a665b6cabe819f0c2111be51e869d0d8224b44778a1d135208c649a8a1080d312d4034822700d203c435d883103a211bc11887cd218e046651887c1140901a608c8069096a39ac35d864b08df14cc08c42318d7620c40e891750cfa) (ReplayFast.packedGroup 6 0x36fc6d8852b0fc2377447f87a923d63e9c84f90b512c23cfa3bec6af0ad621ea3b7c06717ad0e16410888307091d7ebb38d808de719f4631977516f91766bba8a5884ef2c9c8e38ba082671bf4b7740e38d6257ba069c6bb105a038c2d885ab0d5e0024033864f0266208473d86bb2bde37fc3ae85cb10be1f8c3f4891f22ea37643be867d04ee034c2ec833303f2097c46642779cf6084c74089d704ed16665619673179d0c9636e875e81c7002425680670266038c05486bb040e5f8c27e40e38266208473d80671dfa034e3578009095a1aec3ae85cb0aee038c06985990b2a085400c853903f22f246ec885f00d61334a1995b9083613f2099c06700120c94099864fac8a3a0405441338d7620b400483250b6203c435780670eba13ec1b788211bfe57bc6b9963b0cfa04cc74085968bb32e94bba8b2e82675fc409943258d7620b435d80090b961abc4108067064a02a431880732d4a1d7427d836f0cfa07f4101866f0c9a04d4b298923017a1d3c409879d231218ac32d85d90efa1dbc99388870f850c9600486bb0b96019c327882d0d5e208431896a50eba13d427d866f2ca6204c3ce838510f64bc4a788325064652ecaad862a8cdf186c2d48dfe8c9f002435796a50d76172c033875d09f6208473d82fd0c9617844eb8e231a6238bc15c88c90cfa0c8cb02864f1c2e389c03e91ba870b19f42cb42eb86860ff41c2815080cf00241cb84ad00ce13f42698e6c85cf0b9cadc8d7305d61cac0eb450996a25fb462444f380620034129920b06665d0c45a43d18c9a2484491918510e62a4c495894885cf47c4173435590e635ec5814079839a01e2154c333066a094412a848925560aa40ad42e783ae1cb4175423da5f64eba0ebc2eb10a60b8a06fc1291fad019e41080670c5e39ec2e9800909e60e5c14884ad0d76172c357858122ea1a449138577042a085c2478085084a581471397190ee21bcc95480190662372429c82bd05ae00b4af18e2b1c3638bc39391d880cf142400484610d76192c2b485510ad613cc22d8455072e12b435785b901be16c42d281d700ce4b1c21294390d2e566a033c3d12e7a5aa41088c13044608f4315882d00ce1fdc3f487e305ce54dc12a86e483af1abc35d84f3249a187ca1c40df8012118435d864b0b721abc28485690aa215ac279845b08aa0e5c25688831dfa037c44881d7120e4f5c315866f06aa0c74147c2e7303a0a3a483c891257e4cd417397032dc9037e77e86af0422304c06f8a89063a125448396572ae5241e10888210c9a248c8c485a3266a19d43158677033e241c7858a9295673f8484081291e7d2a4e61c87b516b5241e48387b516fd2a2635782e71512595c277897725924afc3154a89a66a6074ba2862a94f70b5495941d7a60222440eb4743800a19d20e5c6af249a072c96e42af855e1d0a53ac4830a0529ce4118cfa83af5c3c0eb4a5da58e5e24a9e4887ad1a221c1519638910f416c14a906c86970d2c4438f6f054a43f2529c1e91e350eee1dd86e484ef2b0c530827717a129464418008944f1b64a1243bd895a134411c81cb077a2a4a4fac2f12d16029401a962c93e34614490919e936f19f459997752f4e0e22483cb4d2fd6310247acb492fd630fa282c4cf05e212b445082db0a0a1e0245ad50d0665225e12894cd23652206448964c90bf47c4abf9547050e4f4cb0b42af8c9a24848c282af0d3e495c618887518810abe1578b4c8f9745b446b47c38f861ed45988f0b16511f0e5d38f0b173d1ed634f88971da91d0e53a8a731d9229ea39bc2db066a05c43c046638f4a198a336c29b1ebd193e52e977514a1165e5d49775166511be19782db0f850f46b9e978903310b6e19a8709065d093e33e82db049d0d5633687b509290b6e6a38cc0817700647f580ba855f2d1443a8a52855317643da95370dc9092633e8249049e382449188b516b1092615786c31242461476a8b7c83a330e4632816d15b906be4148ce4825720a41aa400999ca20a40044069908a5a6a004c0091ac227d40044043910242e2004c043143a04ac17889a5008600248fa91f316e601a433e86c1124246142bb8e450d764b043578ce916e216e4af9959f0c9603c4a59853902ea165c05789b680d3002409586bb00d247d496089a51c8a23848f980430c0e5e4c64382a90a7e14cc4908923215e461443981af11fe241c90e885f0c6e15ac2b4855d049207447a190b92146119c39b82da8257010c50e8043025634ea1b6ca2718a104ae021812b00d200241b6846e8257269400483bf00d20bf4643853f0a6642bc2b5855d15123d0c85188ff243a09241e883a720c6421412e812b02523eac9588fe488df1934491887315ee335c72d8a8c85b75b6c3a142479d3e479c72d41d196d62acc52b8cf516d1010e4d28043048e01a4bf0860723ea47cc3e540af896246b2021c9a51c8a074435d92c100d2091cbf0800909621abc2bb89d7015e11bc1d895b32f8a0b6c36080f1124216e4308817508a6272c51e84bd2b3e010c29c947d253226da237c0af0d764b044d28e4503a2275c03482472fc20024303846f0f960db60ba84b12b5256ac241864f25ba117c12e80e319d902be35d8069048e5f8403b836d03a215dc35789a51c8a1aec9608581048e002425882fd1fca23d4309861b0fc61fa433a96531d66)) (q (ReplayFast.packedGroup 6 0x5fb4509429b85360baa033c0671bb10a7601a829c80c3094497a829d05ca0184bc880cf112d0a760198dfd2d01099e133911521fa0a747b7426784ce0acc336440f899a274a1e8c6b124b2009a1ddc4ad09a65ba497485008637217c357947d27aa1064315424f934e283cbf689c88493217c357947d2bde1cd4a78842c82bf54e444d4009801228e2098c7ff0af9011e129882d281a13cc17140098012011ca8c8130829b5234072846e826304c42dc81310012092418d864f029a011c256875d17ae31bc1bc815f049e55fc6ec431b826216e40048249063602a4740807317ae31bc5c583792ff10c6e0a68249008e04c400484ad17ae31bc1bc875d02be3a041278b8b10be03dc4cd415f8aee1abc35d831b1a7e34f40af414d829a16e4098414d80120dbc124814d1d020f441dd8bd714e62e2c637807f2ff10eee09885770d5e092400483bb0c9e103c3a7947d0b6d103e20783bb029a09243ae80470c0e080c0fe90b9212a41d4813904505463962207c3bb040e05321ddc009008e09240a6867d1d0212b41dd840f29fe217a207c67d0eba0d2c2cb43bb9d021d7422b90b91e86217c1dd91dc87a3002402384d3095a14040048047029a09245eb925915c61d7410386af09a6207437591630e1e338c1dec1f919f10eee1528596829b092402386bb07760ef427a814c877b04c412480a90636084c3088d3313ad0eee12480a90d5e00243ae8047095a134c92c881d0dd62b8c280846504be0eea1add10b1b2d09260048249008e588a124c6bb0012011c09885b90aee1abc25683970a061214243815fa45a192a0a6c14d0c9504c6004804702620924256850309a2057cabd8a950cfa1ed41ad42498012011c09880ab04921174b11815f218642142568503099a134425b84832c3241d41a283bd01e22974113977d07122d421decfe50252081c7a14249808e04c48428009095a140c26684d1096e02ac0af82492186586483a8345077a03c4b218f43053a19f41c48b26877b3f94094960f1e8509260048131008e12b428184d1099a02ac0af845b2af6321c317824886b7208c63942af88ca217c7a942498cfa0abc3da8248864732746a18b2283974c3c38a834518b904c6004832302620e5c2b5864e826300241cb81cb026218dc3ae4131864600240e58e812e7a5e24023839706de12b45eb94ff2afe458cb1d800506321174278826902621b74108973a865f3d0c1529074839700241cb948906de0cbc09883230012011c1cb84ad09a256cc0e585012afe119412e83ba865f0c8c004815f008e227c1cb84ad04220cbc27a80f11c8e3d0c85c89b7054a0ae483a90952afe0d6c207432faaf256cc2f88464864700241cb94890d765ac41918009072e583a191c6f3001215b40af86bb2dca19740238397095a53fc114885f06460eea18dcaa905eb01f467c42d78e4e14c20afc5b102bd09565318bb30f362b12127c4cd08ae13fa0afca250636011c00484ad049e02ac0af971d08ca0954a0d8b2524e509560af960f04a90a3e2568a75065d095618d804700121c440af831b10be37645eb415f8d760c6c0238009095a02ac2e5815f0e520b5c3a986eb0f4a0bd4a67415f8012011c12a92bb02bd095635d85cb049e202444880bd0012011c256895d06365be405582bd19ee211c147803b04aa1bac99983bd0c5e5e4c3e183d08dd7134c3754847806229ea404c0090636011c0558efd095a0b5495e832e8fc7106cadc47e1899a21aa3b7c6bb2b72067c74d452b895a1dba127c24f00120c6c02397270a551c46256971c849f1c44004831b008e5c9c25696f9049e1f0e5c58a470d3e19f435f87b51242311cb0d8c72849f002418d80472e4e1c4425696f9057a057c67b87c304a21e342d1972f0cfa093cbba82ae8f870c6c00484ad008e1dbe95e83308e230c6c02396e900110c6e18d86f380121bcc2b6431b80120e5c18d92d524e64ccc2b68047095a21e411394ff0f92217c911826917ae458c103888686371abc004856d0636011c3fd84d324b2206c3cb87e31db61dbc1cb84ad042221e411384952b0253ac3e68637303e1d7428e832306521c4218dc00906de011c241831b0ada3a0409884ad303e1df610285008edf0024379ce8106de04c65c58d0918de04c458f44f597ae13d454a456d80120e5c528852b97ae2e2c27ac69f15521e0c63743bba2c62f5a13ec2f111e25c6413e83bb277510b635888130c550e161c68847050642ea023c0471cd90af6042842505171dc4b0140478012011c1c682f1104212b4b7d8ef124061e8c45280f11b1a221477782bd2d2e1dc433e864d12464624069c80508d6128c1c48b5a808f034c31b8046814343341974067814249aa023c0670d761abc14585b1008e55fcaf7882c808f034c023842d0edd0a2e35d882d01a616e429986af008e019c00484ad09a613f41c2885f27aa45f420c95ef0c5618bc947879d18263bf4448828a870b011c004806701a60e14216c56b0ad237621dcc7ed1b35011e35d800909ea13ec06980670d5e1dbc02385b1105a37fcaf78d7310f601742b680a1110d011e736876f01a616e429986af001213d427d853f00ce2084404877d10be0fdc3f695ef00061d3c97981d5085a524c31585690aba0ee49788de50c5e011c00680130012220c30389770f9a304c07386f31b8a) (q (ReplayFast.packedGroup 6 0x232c3268921099a13fc23c9509028b0c8c556413b80920e7404c813b028a1ac4269881b23de5ba487880ed0c9a248c8c482a882fb19344919189095a0aa40764145813204ec024839d1cf61aec72290850156258c32585d302fa12bc34988f1256a4ff411494b30b46169473f8145215e430c7f290a31e860d242a18c5882fb01246cf8b8b0cf626dc263838901e24efc0cf8099009205f43ea962f2db20d6c55597ed063505f635784c7071203c435d876f05d647c41ad413b80920e7442440d3924e253a04cc0490d7620b473d809901a604ec25784d301c605f40e6c14704521a4c325417d895e13f409fc4651dae192a069c6bb105a034c73d86bb0277168c098c8f10c95034e024839d0eea134c8bf84af0d6239ec35d881f0c9608443499763256a23c409887f7133502660248d9f01a6193435d882d00920264409813b073613ec09f804915c6134c358867b0d760524175887b033e2ccc9df817c827f1ac433d813f136e03b49df876f033e4a020bec921230a09dc53b413f89a60ee209dc6bb105a026440980d30eba18442e986b10cf601242d885a905d6092409d87ed03aa07344db876f01da2ccc25695590e6e4aacbc2814a8277067c35d882d0d621d7433d9301262a04ec3b78dd9166504ee3268925108a24848c2867b14ee23d413b80811ea610d40f8409981a61d74308864d124621cc02486bb105a134c35880e3103e2b8c1f0809909f60524b1d861f04aa05f426986b1103e174c0a081491b3219bc30f82610b6e01c409883e281331aec416804901a6038c571875d0c9a248c43984d30132095423282a7055e13f4256944c81330f8435d882d01a61d74308867b0092038c57185d30d6239ec1998b91027604fc08585ab0b4a026433a85f503f22cbc52f97ed176d0f8e76d857f0f8e5f4400c43e18d7620b407183558cf6241c53b43338956174c26984fd1bb249ac09f866f125e0f8c1f096570c09034e0248d9f01a50aa65148a5081a701241ce86110ba61934492884512461aec41684d30d6219ec33789f301a6204c2d8842d0ede067c07684ad09fa10d415480bd029601cc16a81f12a2a28fa154c8731af62ae2076c91f0c99034e024861112ca27cc35d882d0cde0e7432689232312134c3588e7b0cf6038c40f87e90c3e03b427c8a5d06aa03c409d810b0b4a5f742f782a90ee2034a154d7dd0666094c1544355903e193449189090cf616dc5c885710596587c0a580bd0b0e14641aa4a5d8c9a248c1738a6f14522d02173d1892ad503b626986b101c60e7417391c509a60e7407642e7827e0b9a076c81f1722587c90580ed0295259635d896510592946ab58a6c945319ec512d7ed198127ce35d882d073a134c8bf89b693a72b547398bde936f29dc56e8d43186d1fb626987ed01c60ee61dc844f29261e74a7849a5873a45fa4cdc57f2991262655d8d4316b91dbe263876e92c32bc47398c0486370c6c22a845b15e2350c63d494f968639cc55d4083931e4614357959f2db6398c3358082924f19ec34e86c3123f248c43997ca92172d4c5f58adf0d3e1d22483cb4f11ff5fb462243d183ce36d2124c24907a1053625a814c81774aac05d48a5871a22923a2c4b1129d155625f855487cb00443a2416182c24c421ebc17f07c90cf622283d680b3016419e446faed611ba478c2112e5d1bae375889e87cf0f9c67545158426145219cc4e106710f0626683c091bf1bf48e743d98c0e0f622eac7fd0ba923364138db8919306bc68e48b5897a237a2a7c0091a2d0fd62a783f485770bc415d48ad89aa28a244dc38d2549105637b8414857b048c15e40a1910a0bc4267838d2fba12b4050488f897a223a19ec72706790a169dd8284912f136c485489380565112441c8231af121c63518b9690df19fc35f486b897612f45a54863897612fc25e8b5290a712ec25e8b4e908f12ec25f89fc901319f43ffc49d160d199633f849b160d15b621f856c809306bc637867d19ca0124332869d0d8624845c5832b09e519963328d208f8701e46fa46658cfa19943e1869f0d8624848c28aa91bda1aec41b925919811f0e0248b8a8e9f10d449e464f8976193a38ac8ef0af9199635d87330cca1c5239ad56b17f1199633e86648e2b01245b8471189625454388815e8ccb1a7c3618921230a2a3c1a0d25719510bae2e089f2809306bc024834105d627ea024cce509760d0400482eb1b2a2454024434199ca043c6ef83410cfa5d643328a788e230944233466598e2311434e8d8f12690d060878ddf19ca5d641a0867d0cc90d06bac810f1bbe339433e83408ccb348434e86c30cca33021a0c49d09761aec4198aab150e1a746a58eb509e61b0c1a08349124224b46e088ef10fe0fec2744651a4aa55ac3bc865113111c3e19f887e8de70dcc536453185de14c2336c4992c29193e1b98779009117c649a8cc08b8b10d41b7815e8b130ddc996457d89760dccb5f456d89365bb2273c49d09cd062e35985c50316035406585a72b7608ea0c5c6b30b8a062c2da95bb0b4e1062298c4a5041a0eb4449418b8966062c11144f590c619ec43788711212249c2c486510d7d13ce33e8bf085d70024175846f09e10bae00482eb09e30e944d281af210911be6288375181910668c58483115a3aba175cd952ed10a2e042828b2fb9057e8c4815e85cb) (ReplayFast.packedGroup 6 0x462c11c865903910b0e08696891de907262c282c3039237d44be814b0066089239bd7630c891c4e66f866f16e11bae4918693a31221f2337c4cb1df519467298b648c972b7458d84ff157118466cf8cde8b0f32fcbf68b868a0b14145c745719b3e2be2299cd9f19d114166398d1b09ff131c77d43d1893619fc34f84bd0d822c1c1e890dc89eb01ec22081f087c7009c68443e1887625aa03cd67313d5009e01391f500f10f7e4d791d313bd0abe5698c05184212e41ef42838d76573203cc07914b2009c141943700f20abc33d869f0d86248c8c4800914a10abe03c8283004e50dc34f82af2aba009a141c28300f2291a141c079155601e41f0807915561aec03c83e30cf61a7c361828312410f8e55683e31242009c4919189099e0e54b8682f114a1111e41691ee87c319ec30384cb0d3e1b0c490892d11de248c8c488d714422a3a157d25514dd01e603c8821004e47cc157434188b635ba18fc82318590abe03c82499046348209fc779167d01e6157824900f2002409f8b40855f0abc09fc13f004e19ec34f86c32df613e209fc13f05b70f8c282413f827e2e2a157c079139504fe03c8d21027e2482141c98f230a57ccabe80f10f1a020c2d096e4827f04fc643425389aa4a6a03cc6bb055e232403c864c81db0bc46c3407984a6248c8c4807901da009c33d977904b712d406c838f21a246e2129c079055e2dc203cc69f1cf201e434f84f882571a7c4909185068101e61f18027055e03b403c869f097a24848c2823501e208ac49688ef1246462435d883724b213fc095836f2d5508ae26a8211096a0bc406c838f063e36ca0c7c4b505e203641c78e671b0e46e416d953b0f021d9cb8b407981da0abc35d883724b20f8c4908ce90d7620dc03c9321010501e601386bb02564614b6d819f131e55f43c68e630faa57cc07891bf05060e4c26a8079031e094a03cc69300f237d411593e108f225d2095c98f1cc61f54abe878d230a5b6c0cf95f301e2468c26a812b2de20a0c13d970d2b6a11a423d94e700f237d4115865b0cb223da095c4d50d2646144c7970d234611ec17b828323fa1f0c11540ed855e009c076882123e604aa076c2af088e096c1f080ec84b7111c013825b2df6247c282425b804e5bec01384d5088e0abc35d867b106a0f8c4908923125a46144c7887311de096c1d889210f0e42fc27a84352a121de461644f5925a23bc27a87792f1e2b2227ac92d11de248c43984a91ce65784606425b84a6096c13d83932345111e1578027088e28a4aae838f09ea248c282d7d71cf113d635d8b350e222ada223c027055e1aec9608733106a3914470825305e24bfa1f0c69f0cf61b0c34f892109ea461457c8ded15dd0aa624c8aae84b70f8457d934b15cd094e234909502a737bc22387d282132d6443a8b7c8143133c1ca91ef105a12bc108839505e203640508d911b0e0aa4282981f02a6094c084825a8a330e548be877505e20aa227fd56b185d028606c80a089f324848c29257198113d64908923230a21cc92b8e73180510b64908923230a21cc92b896087c71a7c73c43e1a3a639cc5fb43b99242248c8c2887324ae0d568e98c7a8697199c61542eb889e226a157c027099e0abc41088232a3612ac6908b8b0d62496440d87d505d50abe01382af2aba0e54267811127561e8c1b5836908f655dc9ed814b017a0754615431b817a0282157c0270d7620b4a8c8787217e1de46154027804e31ba024d7ef1ce5009e33e8d090092009c18d82af147220840048c2b25c62aa45c5834b06aa055cb93974d07450d56410925925c62e2ca0680090f0e0dd406186070d7603ac577877909ea3ec47da85cb19c609bc1d186eb1f761d4c37393e91f790d2e9718b8b06ea134c358895f14d10abe1578d20866721cc389431b80920c6c191cd9f17150c6e01382af1a422aa4263882124b233040d18e9a85d71a7c660876519310abe4118026855312bc06c8d872eaa607a152c4c92ea109de06180c115a10986bcc959c804f009c68442498186075633d8650804f07a40ea802700122fa20eac02703aa56140048c2a83ab07540f4d56b1316243432641d5801227b20e6d56b17d105f69648222829349544f04147aad62d0a0a2cc370f362b6a09fc533010504ee33d81d4804f170401340d39312296a04ccaf12fda293a013c14502761d7435d80490132367c06986b1004e04fc0e6817d09a6048c28091dd21721c6c6718149028e42bc7a18fab0a8a0a94a65413f81a6012426980990276051435d8d9f027e05f428140d38c9a248c439814502761d7435d80490132367c33d8249073607340698261098e4efc1c4819f04ee1abc42f91dd069e07a4861427780924254bfa885f1e860d2c12a42618cf629dcbf689d28493051409d86bb009202646cf867b17160d5426393bf0712067c07886af10be0d6c0f4d62f05d504fe09f80aa83ab23fc53b414582761d7435d80490132367c33d92590c9a24844918873028a0e6c0e680d303aa4efc0cf81e9217205243578f43049241d41528bd683d3133484a85012fea11e47a1950903d22ab212ac1e914c1073625781cc83ab193449188731242133406989b70e8e242a0a2c0490cf6026492c84cd02761aec6cf88cb23de2e2c4db84c7277e0e240cf80f10d5e075412487cb02890926a3e87e283ab)))) (q (q (ReplayFast.packedGroup 6 0x12d4b31824b0446161432f817925564d92173cb530b122cda13fcd190cf61a6c3608921230a5f0413f8a3b045604345c6427f9a3219ec34d86c112424614be0892d11de09fc50388471b5d09fe13f8daf09765d8c19e8c6684ff5d6c5ae409181b20e642288251236637f417994e7012209fcaab40d3807e0264069864d124621ccadb8b2081a700fc591803f01320f8c0698d1b0cf61a6c360892310e600fc7398c2e81a719ec2f182e71a361a6c3608921125a461446788ef2f821a4c06989bd15762b7c57882f109b604341c7843f0972069c1b196ed04da11b2069c49b0d82248c258831d09725f540698a12863b1b0449688ef124613a49288449087e0dbc18e46938d361a4c24d8b228d271b0449688ef097613a41aac43f19890b9e61982e70d361b0449188730d2612e41aa8af08d271b0449688ef1b5e2c1c24d8ae685cf21b417345e38bc6346c33d869b0d8224848c297c10e26248c8c483b10d2626f455d8adf071e46a424e88050ee233da349c67b0d361b0449091852f821c4c49183b10962138435d876f0d7a1a4c96091a88d270ec43498bac8edf126c33d869b0d82248c439821f017a24848c297c10e2624b447783b109621124276836f0ede1dcc25882f11aca46a23b9c67b0d361c4c639476fa3922d4a389c6c1125a23bc25d858916461b044918873076212c424d86c7160e057421a83eb04a22f6a35ec3b115762cdc349c4511cbd178e68c867b0d361b04491887319361e6c59042e7992e43bc58e403f87c6178c01f82718d76052201fc099007e09c449188732b6e19ec13582e715a115562248dd085cf026401f8271124621ccadb83e31a2e19ec76187dd15de026401f8271124621ccadb85e305ce138435d88331c8e39144708ada85cf09c449688ef277100fe2f180990cf600fc1738ec30fba1554508867b1c1e24b44778ec30faa12fc4f6857d2d7e0df44fd88ad13b5155604c867b05ce383c4919189007e1554ab5867b1d861f746014555813219ec7078923231255ac01f82e70cf619bcbad8b4088f7122423d83ee85cf00fc04c83e305ce1a7433d8d8f184a1264434855485cf178c04c83e305ce1a4c47442e7897e1c4c6348c252d7e0df435e87d5115e0b9c4c947138afa309235ec8ad17a90cd63898996807f02641f1803f066918a63ee8a0e866b19ec19a83879d861f7466043358d3a19ec65d843f1b1e1af201fc0990bc619ec1f186291a2e0cd4707892d11de248c8c48ec30faa19bc25f869d070e00fa314c5e30d7602641f186290e6e0cd633d8e0f125a23bc49191891d861f6c3eb84bf0d3a1274b55833511062cac583836f0b121dc43dc84352f7e24f4561462992b218a2389c90d1cf118a634e86bd089218a491f431da31212745958805160e1ee43b88435127a5efc55f403f8762383c49688ef1246462425f88d70f1a3b0c3ea866f09621a7424e96ab16562c1c1b787b9086a112401f921b1dbe5b7c1f6831d13a2225c4df438786760ec425884e1093a48ac5958805160e0dbc3dc8771086a00fc90d83ed19ee0c749b289c2866b19ec707892d11de248c25f869d093a2c1c2248386807f12c424e8b2b100a2c1c3dc8771086a555476f8335007e120c9f5806b29250e1e8c482fd0cf61274b558805070e1dcc3bb893111891af625f8a2c8c5346241d884b117aa094422883ed0f722caa2f1c09904e224b44778cf11931155e1d884512d825b1c72a450589ae215a0a4ced70c8902661f1809902921aec41a8c870c8a14fc2f085690aa215742b590b9215e428c7a187890dda4cec9ae41498292348227ac1a709e90526282814883e7155c0f945058bc613441f184af0a09155e0f8815d033e155a2f1c3e31a2e19ec3378b8a8a0b1aec775864482930264216867b0d3a1b04490898f1ca614140a483070d3a142692a8ad087bf561456841498cf61b044918873029249541ef8629135d1416216869d0cf61af4490898f1ca633042828307163d1416256869d0cf61af449189b90bc61a744dd8a15140910b61f18d16813302642168ce71b3e0f8c25786bb19e619ec282442d81320f8c34e842d0a12330466e8e530fba05a40d389951902213c76b91af19ad19465b697ed1949142621683e32eb619ec389444789a20364770839b303e196463a9665240e4932216c0991b3e1a7433d842d1cf224848c2898f088e19bc328444787c62e1434e9257197910b635d842d07c61a7433d86bb0f0e111c33786c112365de2223cc230ef2259a216c4cd0736111a1dccc81181a12c4069c38f2391026604c80d30a650c6eb62884c81a7034c04c8d9f0d3619ec3608921131e394cbad8ca681a70f8c66e8d9f01330f8c3b787d319ce5f240698b8f0cf61b0449188731df613fc04c842d077211ac284831b043d034e33d97c90d82248c43987e3129e0e6c8be80d28fc719ec360892310e613fc6388b21072a474c8be8c9a8fa75f2433d8ce1163a2e1c73c87491242248c613918510e60e6c92b91d3197e45f464b476f87c65f2433d876f0cde2dbc33d866f0d8224844c78e5316c619ec360892310e619bc55b97cb23a60e6c8be8b588edf33743b787cb970a1f0e33d97ed19751dd648e8b188edf5f2433d86c11242248c4398b83131e4614b6d8e63033e1f546c087f88e8f08ec4d8814a84735e5465441c989ae) (q (ReplayFast.packedGroup 6 0x5c33d80690d361b04491918901420e54abb87a302224eac1b3841b09f25de2050c67b0d361b0449191892ef213fc0e6406987c6229c33d86eb0d81019e01f867b07c61dd434d86c1124646244398b1f23a6322c74e4047aad62aba01fc03f00d2011c0338a1d0962005c1f180d901424d1494a935525ae088a050c3e301a619ec34d86c102562dc2033c03f00d2011c0338a1a81330c646fe4067802e019c35c84df0cf60f8c04c838f073250342338cdf0d361b044928ca9108a069c5e18399088207c4039887a8133005c03384df04261fec1f1809905e2043418d8d6a8133019c00b940d07c619ec35d88371b2603bcab294730e621b943c0810f0f5a1ecc6b5819f19be1a6c3608923124a211404c8251127a549c21a91a4813312c4233809907de26c413340998e222b02033c01707c6557433d80d302fa5fb45b8404787c61aec0a4801701420264a4d83e3002e028404c867b146a1a6c3608921119e1aec50781a7008e25746c989d90faa1104084840a808f503435c84d3008e0e5c27d89d9268a58c443d4047a81a1ae426984b100ce116c128804725664bec3c0823d028f5594a01406793b21ae426981472cca019a0a3c4b12c9e50645928756821309bc4fd40a19b3e005caae80a104be2e2a050cd9f07c61f2a034c03f002e19ec1f18069014212d40a3869b0d8224944228109141227fc0d397ed07c2271c50c84df0d723b9a084c1092aba073a0becc3d09fe2d7a0a3c0a1146a034c084c0d9096a4d14bb1935502f9034e33d86508143051c66f4069807e005c35d80d300d20284a4d80998cf6093a034c0690496005c61a867b144a0262034c01707c601a2069c03f002e0f8c17b8109147219ec34d86c1124a211425684d301a6111c06c84350446057423a8b8a85ef0f8c01f810904960f8c084825f1b3e026212fc67b09fe04ea084ca350f86367c5c1403f802e1fec35d803f0212238472282eb106d042601f810904be287406c93e107c609fe35d864484bf042401f83e319be005c33d869b0d82248c1d884b1039e044c57c825ba31221cc9d3418f89fe2dba089c2510ff612c49b282f309b20ec4109953704be09743f596c7280610cc6b54109807e0ec4258801709b21fec227811304b608440699635092a0bcc084818f1391096e01f81130a9612c4227867b0d361b0449183b10457397c4dc418f8cf609fa089c03f07c6152c51a403f802e19ec1f1803f0226096c17b869b0d8224848c28a1d0456063c078810d248e14a217bc3e3146a31fc0c7887519a9096e3fd8519070a28d4078869b0d8224848c292472936272a089c03f002e19ec1f182f700d21a6c360892310e6096c33d869b0d82248c43982fd02260ee457042f7807e005c256838d2aba0a2c6c8888508264eaa034d55d146900fe1f18069007e0bdc00b84d9086a28e4069c39b18e900fe034803f01a6051a084d6c72689034e21a801709b212b4374824a807f0f8c069803e80d30f8c034810905ef287435d8736839f19ec5b884ff18a504261f18017039e042451c427f89fe27ea084c67b0d361b04492884501b25fecc0f815d08ea07bc0cf93450211073e35d8a3501b25fec322406987c601a406981cf0495096e4da91d313fd092e33d869b0d82248c4398a030f3626ea0e7c0691b3e051e33d869b0d82248c4398c8302271e6c57c40d38c2228d2034c03f00d2026633d869b0d82248c43980919572474c5ad40698cf61a6c3608925108a13fc23a8c3902c6192a01fc03f114e39e201fc92310e6264458d4017813200fc034864d125a23bc048801706aa09fa00bc091013201a41f18d170c9a24b447785551246462433d887101a6084401f824b09aa096c1d884b3028e0c7421a81cf17b6155c45696c1002e044c17b873910710c7625984d5042213b41b78381173a155c456811305ee56d4173c73110710afe17b825284b7026401f825b013200fc034864d125a23bc048827f89da0e04617424b81220264326892d11de00fc617857d18e506d61c084ec81230264326892d11de17c404c806907c6345c326892d11de155433d8871007e02445c681b517b1024606984b5013201a41f18d170c9a24b447785551246244c33d803f01223b5c9dc8bad0496319a048c099007e024412dc4451939024604c803f07c601a468b867b10e2193449688ef0122034c276837b18760cf42828c6681232d744318dae80d3034c01f80990cf60f8c04880691a361a6c3608921125a461447797c104b647d45a1866d16cd096e34d86c1125a23bcbea81c9087e096a0e4cc050afa3122076c499092e2fda034c67b039203b451e84b501b201a434d8efb0d822494496884511de09fcb318ee1044619640ae81790b4e16d43a3819f06de0e640f7916508922eea13fc93516cd01a606c84b5197e161c21f9663044624d40ae817911d601a42da41c981da30cc0e440ed896e12e4bea88b514260bc41c7810d01b20b0c1b180ed057e052a0e4c67b0392096e34d87fe839328d464b9763067a343a048c3e3013200fc06980910cf6346c34d86c1124224b48c288ef2f8228f412d8b8f021a07241b7839309da11245ec425baeb62d0c2be8b52812319ec68c869b0d822484491892d230a462447797c104fe024451d424b8762114412883eb0bd6486a048c0910496096c173424b81b2) (ReplayFast.packedGroup 6 0xf8c35d85770b7239ec098407789c21aec157884100ee2c8a204c8372815101635d8648855f138435d8405055e153c464869b093619fc1bd8758855f138435d88c9093619fc1bd84bb09d645c4476890d055e378c68b42af89c2084c1f195b3055e137c35986bb21e2171a157ca710e1a0aba202c49b0cfe20ea200c7dd1ca62464937433986ee10f419c43ef8cfe209c25f8ece866b0cd472943159466394c50642218cfe5ed20a3c7fb042610440a38494818b1a2c24f80c5062a55ac4c0898b10fe45bc110433dab1e060c19e43158ef2031418a956a87c312bcba743df875a09bc9a481ad08090eee008800d03c1064e0068192849f5dfc12743b9873650ca0add5ab02ea169a083d3e70cb61964926823b0902041c2d394bf02b50e66104809d2da90e4e44c83c32e510e3e23c90ca82ef0edc0bb9540870b113c1d897970eae4d643958d9a86db0a944c942ff85fe21fa196c6af042905ae0a7816b00390bde196809705ed0d8e30f82088207040c04e953304110a6604e845905310d76a39945086ab084c94a84df1b2603bc9b382e685e70e4c179410d871e0bc4086431d813a0c7205dc0d90b4e16d40de80ba869b042c00c433d83860822196cda31dee120c0db81bd065a4f9a19cc4bf23210c761cc82f79dee043c0db81bd2ab2052a161c37d2eb9043677a8dc309b604340db81bd0586556417b431b9ab641f217dc5c10c810bde04e839302950bce22c92b8820b0bcc08242eb8de62a32133c7eb1ca105e6259931702f237d411441f18d0e07c2024c4bb086e0eb471c804884bf0dcc21b83ad0699096e1d883f2849f148c19b424b8f421cec9bb423d948a2a2c0b68a7c84630ce4547420b9d7a1aac68f87fb04221a3c2a685a32b3507ce0a78b9483e30dcc25d8ef283df1a6c50a4091887602448e94147828e0bea0e7c67d160d073633e9730831b11540844113802e3422024c4990976139200bc049035e005a053c88b122e49ba033c3972df101260c6801707c601244108067049212bc268821301de364c94a81570e6202e441c4067904255e4b9384d1042636a41cb8d170d36019c35c80ef1b264d140ab96650e621074053935524720eecbed4067904255e421a867b14fe2f5c35f807b124a21140f9404987c6019c68b869b0cf630ac0248b1e80cf0f8c68b869b0cf61afc4928845124621cc1f1818d002e20846d48d17095a019c0778d930e621344109867b039a28e44ae88390b32122417884f519824fe4949813b0226113c214979704163d1a0c6c06707c6005c68b8b8b034a208433d818d1d3507364398b1f23a632620c6c4c7029347cc637409182c6469a033c249002d011e4118b22807f1a6c36040178cf60f8c01f84e1002e0524bac8d170d361b0449688ef1246462435d80470f0e20dc8f98145074a449448a93b90399011e01f8017029219ec1f180472eb2345c34d86c1125a23bca4d8c6f097616240488daf00cd052601f842d0cf61a6c3608921230a5f045c5414588de27e2069c4512cd102469dc823080cf019c3a293b91409019e9dc89da808f019c01f867b07c6011c1a58b1b0d361b04491892d231223bc05091f5012102862be8ad0808f19ec0508b1b0d361b044908923230a4624be0804681430f44050891f1bc502861e8866716790246ab58ac680cf005c01f867b085a1a6c3608921124624b48c288ef2f82019c258867b23125cc43b88b2b0f7224d427086bb106e47cc0488b4f15b6311408983b104b5024624e84bb0b1248ac2748bd706de1d3a033c67b0d361b04491892d11de24848c297c110e60244a4d8145097636bc64c403f82920f8c01f80a11a2d00fe00b80670d720f8c35d80d300ce47d401f8149085a1a6c33d86bf1246462443981cd2ce60f7a0a4c14900ce100400b417d89821022053c2f3014e51620a4c01700ce1ae41f186bb01a62c7c33d803f0246153c34d86bf124621ccb39413b895a044c095c44f286101a62568113089e4ffa033c03f00ce005c21686bb1bee19ec34d86bf124246141b640678cf60f8c68b869b0d7e248c8c48067002e5de435a867b0d361afc491918910e6248448b918502464e0477d81a5248e11ac0788d6d039a1e8c9d587d50c1e14942db96570afe1424257948080cf019c1f186bb0292019c10884ad002e1fec1f1806905e236443d193ab08423632034cb8b0cf6048c2a7869b0d7e24944228921230a4e040d2813b10c2165c4ad8c3680cf005c091854f09a6019cb12806905d62292034c67b0d361afc491887312424614b39894880cf048c33d854f0d361afc490918517164e0492387ab136d00fe01f801707c6019c0958068814319ec34d86c112464624ab58c0c80cf019c01f806907c61aec0a4801701421a6c1f1817d00f319ec360892310e6495403c89ae82fb1ae410984ab09a61fec61a9295268a5994081817d26aa2e4c9b381478172051a0bed295028245f2050c3e31b3e28d2034c03f014201a2084c4d307220d746b740a18cf61a6c3608923231255ac6154069807e01a2033c03f002e0f8c03380a1021204ae0be812a82f705740c6817b03de067c120417d8cf61a6c360892323125d64bb7412baeb228d2084c109007e019c05080170d7637dc0e74109807e019c05083e319bd028600b83e30d76028435c80d38ab21912050ca39095e))) (q (ReplayFast.packedGroup 6 0x24b421a88ef2f1d0ade35d8837060205d40c0957501aa032c6fa86370376023c1048f4308be2f0c1d0875d210a0adc85c42939bf60a4a180c5bd07c50a4e08083e284bb2dbc1b98b3e84af1d2450b41439a2e00240a141cd8eba4bc20e1c3b109660604aba81c3073106ae25e849d0d3e083c33e8ee325da202486e892112460df40d681ab2312112c59581cd11aa1eec18083ae82d719fc25e869f1242248c8c288730d8a08d4363816b2f41089e34f95a483e7014411a41a98962127425e869f0cfa1b0497686650b8a248a028c05103e6087200ec69f230a392c36282351a823ae40d48025003906460d697ea81c708443fd83c101c6508c8f2415b81e212ac26683b107823604494831d0fce189cb5e92d50eda4a5a0a1c6bb028a1022033c4ad00cd01a60348c6e826331a43f9800318e61f746234103a2ea044a034c069193102be16f80aa80ef1adc257891105265a92034c10309be368c034810312ae04c403b84df252a4704a77940d08ba050cb1284b10d721aec2ce952504ba541c04c83eb015e1f1cb28825d110e2f5a057c6b9261a51cc3829403015e16cc113407780ee33920a3c9231dc504c608180690d72137c09884ab08ba53bc8e09295281a0e8c2ce952504ae026c94c95bd05d20ed4b2796cd293a18f43e44131820601a403b8131028a4a54078814682631aec4ab8af90d72137c25991990261051e50e8a69181d01a6081975900d104ee8ee9064817319ac1cf40698206056c05c8aa900121aec0898577028e04ec9208068828f044c35c84df0ff61aec99186910c8902e651c8aa90426040c35c815b252a4d1408a80b909be0f9441084052cca12ac33e83b31a2e4d540a3803f2bd63d5458f40b989561fec1d8844f078245f42fb96df01724d9c1d185670db6095c3e4819128610ece08987fb0426275c1d98b1e87cb12ac1f28502880b4a5408a84df0d72599425587fb045256fca73842d089e10421d9d7992b5e396c60f439f8d22144c302424786ea30aa116c9b9048e28ba113c6970765056e03b815b001206740898a8e833b16e4202415b828a13c2081c07702b606746cf8ce902065d84113419d82b601dc116819c83830f64508419d943a33a40e086bb09920e7c0048433033a102a219c7d51b8e08e2205c67f2ce10e7e35d819d03821a74ad28c0e83830704116c4d11cda56020e0c6bb033a2be4674814303024c5c32c91990d7620c40e082278fe608e400141c1aaea5104b6e8181262e19648cc84b3044e08b430381c12b5256ac4f2848126223da494c803b073e275414390db1ece40b4b41904b2236216c5df850b1779077e39a8ca082b701dc0ad840b1b3e077c089810115f1102e03b815b08163392216c4d118ea12ac35b96a5249a599408a94e7303e1f44a18960c8817102c554422984520f8a205c1130d7620b42058b1e883b1c3458a42298d2a4ff42ff82288837084c386440b89a245d4b9383e591760e8a18ec6710af106f68c48873095235ecb368805017a05743b88eaa82b7056c03b81bd06390ce67298a82863b044c0efcd9f151d06f62de815b8492056c0c5c113155105e646e88db0ba215d432b415b80ee056c0bc867f1a2e378c491892510e64624422818b1556339c51d8c2d095235ecb368803100a02f40ae87b90ee224dca328cc309ea2f620c5d5af147505e60bc869d0cfe1b044918aa910e6396c68841798bc2132434e867f1a2e235cb6c86c10f1e1e443eb8923231212a4441852d1005056e109870d020f3484004869d020e30741238a6c820f1a7433f86c12b4a248c4398a2f1b0a269a03bc107187201dcbac807702b6041c0bc97fd03162b940dbc10f0d6e368c77b8477036e06f46fa83e508325a4a0c5cc9b2ebe5d8424d8c8f192631dc7e9833917e60c745d840bb8c863b8448081730cba02ea0adc10702f2044c5404107820e01dc0bc815b03be040c6348c4707b25d64639415b83160f8c0ad89570382025c0c28c7315ba102c10444118d72137cb32934526aa525494a84b31dae5dec0a394ec8207135c1d895ad08a606fc6c585850205102e21a88cc820f01dcbac8106866b0dcc56742f7aec2345a175ccc11ca62c62083c4e10d760674083807705d6348417b836f09e50bae175817902262ab2175c07702f2044c1f1869d2eb62a645438335154905e62de8076820f138435d819d00ee05e417591a12aea0354065810685d701dc0bc97612ebe16f41758c2f0d3a308c6008335182d0bae2de867d093a0dcc90b82eb0c9e2c3a175cfd31a1905e603b84e10d760bac2598d7108161e34087975b1dee20cc7f2834f20ea47c4035965702f1102e089867d0976102c46b8a708817044c25d857d11ce263c40881f115390bae03b82eb0b7a044c52481f114810bae2de867f093a12ec270811305d613ac474887314965e821f7cc8d039901de03b8c6e83bf044c53c4077905201dc502840b00ee13840ef97df12050d5660e8b1307de344a098c5c7106e55941aa40779472138435d8077026223241bd84108827182c857441189c21aec0a184088263138435d88c90262102e2a7827189760dec4bf413186f612ec03b813112fe345a098c37b0976127427588e910e613840e088410c621aec09888371ba904c668a8b231c9e30ba03bc07709c21aec464813104e10abe33c92508263) (q (ReplayFast.packedGroup 6 0x63c035845d086a47d44e08185004a55d4a2080bd04562cec0ea8b68845719f427688ed121a25bc16d8e0f16f50616318818e804b063c035845d23ea270421a80250d3a05bc4b78b7282df47d433e84ed11d2012e439896f045500964e080250d8224b447784ed0541007e1df818f00d6117468b845323ea0cec35d896f10621fcc7a18003086a078c8ef8205208a409c0a7804b0c16007c85791e920ea100c3928279116221dc0b7867f03090ab67548b4085432cec4ee89c6851b328c655867904725ef2116c383045907860c7845d12dd071634f84bd0ffd06760d6888e830b1a6c0c286c1124246149a48ca9097a20220c2c9c10cfa1b0449688ef03c22dc2081c04f11fa4992035c18523ea063c08181890c6218f41048d170eba01ac15041038d76040c25584cf0a0220b4b2e818f238206148fa82b3055a1ac40ce863710f60a343ae8353038a4bc4104964b07cd0ab60c786bb0c820ae42b492f12c7652c41ed835928e60ab215cc20900d60eec7ac42b38d76040c25584cf0a0220b40c291f5031e0a8468b86370f464eac1b1861b17465af42e54103830a47d435d883723e6040a150c69b0cfa1b04490918517164d245dc4185831e0ec4b4384d523ea1aec0c284ab23820e14280965d105a0afc0e39533041217a4a1896b71d1e0a8431e87c52ace1e640fc8bcb2c76109c156d2150cd2188a150c3b109565adc26a976729da48ccb7986e30fc20d6433490ce830b1aec41b83a91e86425484289c1056619f45e0831702522762081c18f0d7620c47a190952d4e0614104819f055a0a8415c9075020642e2156c67d21ba132c2618bba830b1a7c0c7815d030a060433e86c1124624b443988ef06020ae415690b928c6418a180cbc317361b1c172cdcf13750afe10b82be856f24b447782b71bb6332a15bcb6117f6327c6e78a0a83c30adc276406ba5e258ec03581e1051a0044a3442b7976a5a9a154c389062e130c0ef425586fe0e0c607422d86fa27b2058c20f0d8224848c284cb11ae59c4af996db0ec61c743eb860911b6195c058857484572aec4e6959d1685063e0c7818a843b1a7c92a418f877e009c0c7882123e609220c7c5bd031d06763cf87e91bfd063e0c7819d077e009c10e86ef0d7620dc777822b09f61aec31780a90eba1c349d58e231a62461cb0882551be508ae1df80271dde087437792a509ba1c343d193ab091e4d7c1b2421d9cda063e3778d2b0339057e2678572829b0bc40a6415b87022e62081c06b247904060f38a5281f70ce454840e3894a19fc10e407989560d02013c0271551011e34d8200804f009c41080470956103c03c40cb8956103a03cc00b18de01a402380270492044c3038b8b034a01e434884d30ff6044c0ed88211be61ad42bb889f0f3a1e5c1ae881a80f3134c26388211a221b4c2834027801631bc03480271715011e0058c6f00d2011c55486bb119201e40819283097619f401f892d11de48ac55b836f01f501e633e818e808f002c6378069155206bc33e84ff04ba00fc49688ef24562dba013c4c71b41002e68b800b008e1604013807910425604269824880f331bc149800b008e1604013845d0d7601e406582a90011032e2c0802708ba038c065810081c716043c3867b2eea1aec48a896680f331bc023867b05265dd434f800b0b02009c26980e300f247041cd810186962c7a03cc00900f1038e00580470b02009c080957523421974034845d019653dc35d96e528465b7432c8181042212ac0ad404781c60a4c0058c6f02be2084023958109a616f41154047808e0c74115c8231a1506ee1ba897a808f002434f9441063a29fca87831f113221ccad7804682bf057c06ac5bd1a11032e0ba81812aea032c06a8df50376023c104415f80d231bc005829301c6057c115869f13e23b5451c422b8cfa5dd44dd415f80121aec8d094410cba55d4a7b96e502be4ccc96a8e95105a1f24911415f801255d4a1194412dba468432c81810422117425586bb02b7134c0e3920b09fa0e8c3ce879728f61b94b66825905d2027c2e540e385260c0400580e318dd041e1ba92e481c7038c00483e3098e1a7c0838a4714fe03dc18f83750459041e07183e30d76057c33e80e307c6041c2bb86af0012131c34f977507121b0486e8921033e39ec4dc82110d2a47940ad82150da208ac29c959e845b16e44338a7284570b944d540e387c6134c004869f09560c741f280e31dae19f4386848b2eea1b041158923089e13ec43982b7010a387c64689b8845719f434f97750d8208ac49140e3863a131c33e80e3063a19f434f9775045a269a071c3e30aee134c00483e50d621aec34a878b01c64c7429c85b921ba0e240cf80f12b724cd4ac8431d8012131c34f8821147230acabd950f01ee0bbc1ba8350856f2674bf689e085530e6cb3541b3afae56920afc82d1a55050e254869f0712437436091e700a104066fd854e81f712c424e8923125a49ec0af40f9a4a2088415440258cfe19e455a400b835e345c637829300d2050c0808ce5098e1a7c1078b1f0cfe126c1108665062e4374360833f01f203ec491892d10e65e843638025029e16f41f1800b07f2238a005c1e3001606ca149c0691715040615b8293020237ec0898aa6856f2e2c68b869f056e0c040ba81812aea19f406a80cb1bea06ec04786c10412) (ReplayFast.packedGroup 6 0x248c70480690d0a21cc474816d093606244818c728313138442389ef24bd061625f849b041a2484491892d131e21cc47788af043e14bcb5f83fb05fd05d63428a071c9e2fda024d6a1009205d47408af882eb19e40ba40498d6e46648fa8069030a194c34e8ad315e2012456f4185a3ea01a40c2849709c2025c4dc8ad7055d061625d84bf15bd025ebac975b031247d40c28d9f2ec2083403485bd012e343c65a8c1b18c2097c66a4097841a071404b8cda838b07140e48bfd18823f4c65741c99ca645dc2a44189a3ea01a40c28b172eb62bac0c4976116210626729899911de15240c441c5984232e468184b9038710dc73741858cf247d403481c30d0a21cc47489230b7a061477180690cf207240e291990d321b020e4d5b300d2152470781c8838b1524621857d17fd070e33c97612eb605d60ba8b1a836710dc57741ad85de13040624097a3ea5d6c6268ca3012e576a0c4cd9f15e506166cf8007030a06248fa8da32ec25d6c25b8ccf1816313c2988ca4831301a4aa18c7e830b1a6c674801f2eb63bdc0cf840119422fe4ad186808097012c59141758d362c8c0b7d20f0c0e263c1754143ad4228cc506836d0629025e60482a5194501e619a8ada80971f74577401fa3ea01a2003c007077e007c14940078cfa01e40c78db7077e007c005869b0d8224b4477892310e631bc26390dd1242001c03c85e1031e078c04b857d00962be204bc4c7077e063c0f18ad1009712a402540078cfa063c22e84ab00f2007c63784c7031243740cf8143004a0e6473d8097011e1204244848b1726001c27e4143877e007c005869b0d82248c8c48c6f098e5dd40c784ab00f23a542f081e302de54bc3dc84a7028626ba0b7c4c70286061203cc3bf031e007c034800b0d3605bc03c8ab928822d0492a8b7880f319f40d98175077e007c63784c702de002c34d818f03c61b0486e8923125a06b48c488ef00f22c5456881ab15f101e60c0895500f2077c2be8c02836719f41df801f18de002c0ba869b0d825dd44968a1d11de15f44f6417583660efc00f8174836719f41df818f08ba007c63784c702de002c30386bb2eea26ec0c09441303e5b740128641013e60320c2c4c721ba5dd40d689b282df0efc00f816f02eb002c30386bb05f505be1df801f00161a6c034817502de06120bac67f077e007c0058c6f031e131c0ba83b108a606cc0e18de321ba248c496819f10e623bcbd8857d02ba2874255875e838722249c041b38cfe5dd44f64185877e007c0348b4082eb19fc2638175030a089c50841858cfe06b486e4175898e5dd486e81ad13c105bead289ca80d75afc1be8ac2809746140f9401f803e012a012d78d0411007e0c7802500d6009400f8eef12dd01e622981c2804b063c01286bb185620b403c8ce51a4254fc0b5c4bd09321a7c36092ed160e05ac6e9892082d7126434f86c10c063302084c8731ce62de2028d5a51439007633f88f9097a0072012d1f502122d040848acf004a19f419d83bf031e078c0b784bd09521a7c360831721ba248c439816b00a105be0848025031e27b4ab68c0e82132c7c0128a3901ab199c06a4079831e55b403c801e80d755b44b740258246012c012869f03890096568867d00961a7c3608923231221cc4909185004a133c255818f003e117c0358d1702ea12a472f8d7b2cda466c4028489076a02f40ae87b90ee256f41f882f9050a0964372406b803e12ac0c7845f269201ac617874d180501ae34f81091805009633e806b0d3e1b0449688ef004a373c0c2406ba3ea01ac34e816f036625bc55d41b392de06ca0b7c96f168501ae0de8b40804b2b4447c8c0e803f009400f806b02de28740c781812882607cb6e80310ad602920b7c06b2fc200940c78a1d095611740b7869f0d82248c49689bb10e635ec8c4820f0952397c74e83ab076227b418288e3098628420b7d1f5139601ae0358ed700d6009400f91f502de012c34f818f031212ac22e96d5076219f43608921230a18c468b81d5a69233020e3c6311a2d06f6ad28ab882df19f45b7869f02de1a7c3608923231221cc2f083bf031e078c56481432ce6466c2618c070f722ba422981bc80d7007c0e381d5031e0604039806a83ab012c34f867d0d82248c8c48921230a063c00f81c703aa00944b78c0f094e1ee40f08175040e07540c084b32daa565423d8481006a4eec1d4962883c3345c9a4828c83ab060425983b108a65b520e3c04b0d3e30ac0e2d5a5163d0616607816fab4a2be2035c4cf2382607c1b780bd0269012e8fa8b8a804b47d401289cb093a27b44ed867d06fa4bb2012c0252c02035a012c4e123ea012c0c794410049012e24e804b2fc201ac34f92ed0d82248c4399189045a26b41f789ce80d713848fa89c109e625bc4e6404b80961a7c25e88f900d62f32025c04b0d3a13848fa89c1030a345c0c7816f2d4e071c55d81b31685061624e869b009623e403580f98cfa4bb2035c38307022af2025c4e123ea270433e80f90d8212fc0258922804b2de45b88b4108e6272a00fc01f031e01ac229845d086a47d435d80250d3e07548d094410cee1b044919189055207145e181e110623d0c31b8185056e01fcbdd41d5804a1a7c0c7806b08a6117421a86bb0cfa1b0449688ef2f1e2ba40f084c310620e247a19407030b04a450e4025803e))))) (q (q (q (ReplayFast.packedGroup 6 0x442035cd1700a204240f1821d00d63402084c01f170a001c00f805116ea1a6c084411180a21aec4188787217e1de468441098d82248c8c4956b16562f745ab405199ca30ac02881090702035a084c5bd147101e6016898306c101ae02481aa80a3001c00f85bd003a01ac4e583810932084435d883723e60e9403c8d170e1a19f43e6912900a22a844c68715169901e600f85bd00d61aec41b91f313960e04429897e80d7272c33e826b171d01460038d7d1005009666d970b1909007600e801f004a01e4028806b02222dbc34f80f10212131c33f83888213312c3a48be080a301e4012801f181a2dbc34f85bd00a103e6104863d033501e657c8025821203e403c867f0d3e007407884bd046a46144739271086a226443986c702ba009424d84eb11f2001c0a298191406026c3428549277628bc0508a0e8213007c07c80790f6e272a07cc0790cfe00740788317012e007c03c85bd003a04440c2810911d102860dc817680f3007407880a100f21a7c25e8235230a239c1728ad08143007403c869f01e212f411a918511ce0444050406b800e01ac59d89e3180e2fb434f9243244101ae5b7869f2b4a095a00ec01d181e03e400e806b02da1a7c028416d803a067207ccaf9003b03e400e801f0f6d007603589eb00d603e40d6801d02da06cc1b7814506fa0dac9d589d904da1f5413d8407141d06ce07c8bc5035905b60038a02803b27ac0038a03147600745e2836f028a0df44ec8a0f08b205b20d6c01f00d6272a07cc01f035a2adc5678499070203e20d6c06b137503b618b92ed0692352a035c1b301da1a7c03585bd036e06b460341b78d3e1d2466841b380d62be20d6d7831cf103b600f806b16e103160038c98812f007c5a0406b8b7a025c06281ad0d3e01ac360892310e6038e0768c2a818b007c0718007003e2d6424b80c5167212ec30040c5803e5f7c0c240978b7a031404b81ad8cfe19ec5854097835a12f434f86c121ba248c496819f10e623bc0359271012e152422180ed18020bcc5cc40ed9ce6342204bc007012d01ae03580ec835b007c03c8b3f16ee39cc43989231bc618c45c1419d803e2dc20c4c00717e90076107825f0a9200744734187886e06720b6d55f091236720a1c01f1715038e12e8b4e818b007c00385bd2f2603140a18b710d3e1b04491887301c630243428bec81c739cc0718ccd02da31f20a1c0c515f102860508adc818b16f4bc980c50d3e1b044918873028601ac3428d1082875e4c360892310e6001c0768097812e2fca062c01f018a050a0c2c57d169d050e0038b58818b01e4326892310e61a145bf4079803e2ae2035c4bd0d3e125c97686c121ba2c1c496819f086e110c47784bd00f201ac1798cc080d701ac55e4045808a54140fc401f818a007c0a186bb0c7a172a0bacb0d2bb9050e0c28143003e001c2ce8187252a04547408d170d364d142d8940302ea213c4928200830b007c109870d003e050c35c82130d76175426f85c7106e03bc3ce91671ba905d63ea8691033e06fc9f3860d28e6145c2e692df0c09050e00f81c702865a84660414387b23482076c00715c90316bac801f2ec219542de80ed028647d4034975b196232fc5ff8aed18d2083426480c4828703b48fa8143030a06b40c4975b00d2367c0ba8bf8831316f40768188835b5d6c6cf8caa830b050c8fa869b01da16f400f8185097e06240d9822118062fa41bb8299173506166398d0d03e230ba0bac20d195a031461e4143830a03b62de801f2ec219540ba91f500d2050c076820d184e341c0d68c6a82872b345848ad91b3e050c57a40c585de03120d9d76105863f4c5d5829902610626bad8cb2830b007c32a975b15dd03b6308976101da30920bac175030a13147298993031208348fa8069075a12844218d9f18a60bbc607418982ea007c32a8570830b14cc0bac1750fba394c4ca88d123ea01a4211890e82eb12e42de800702ea343464e81c3185d05d600f8655164503b633f869d030a1b0a04bce73191d007e00f809712ae1d6c0768d170d3634040ba898b121a08020bad56b183d050e21b84e681db025c4ab8142812f025c0768189146205d46809585183d05d607691f50312025c51881750d3a2f9492a8c5a82eb3084681958518cd03b607691f500d21a7406340ed812e062407681431d02550c6698a1f1822561462a40ed812e001c07681751a2e56a4aa195b3096e01a40d997af127e13aa0d9c4e1036505d604b91f50d36138433c80692d425f540ba81b393fa27bcb9c8a1283131d6c00f4175800e03b4bd79250812f06dc00fc01f02ea025c7408cd8812f025c00f8a311a2e2c540e28c1e82eb47d400f80971462307c58a867f22e2319200fc01f23ea5c2c034401f82863a0457c809702863a0400f91f500d226ec56b86bb0e6606cc49f84ec828747d40348d170093230c771401f803e012433f81431d0247d40ba81890d3a0d54ad28c088313062466d41438092007c0a181df0d3a0784ad28c1a83c35a840f083d917f90786ad7888b131e394c65b41df9a1e30840e2c69b2b49050e8fa80690092083400f809713ee28d40a189e8831330848b88c6682eb007c04b8a3080932c5400fc0970cf201240c481750d3a007cad1868482eb001c0ba887312463b8c68b8e8119d106260248679012e47d4034868510e6) (q (ReplayFast.packedGroup 6 0x47600586c282230bc41c684ad09a61fec35a8ef127561e8c08e8d8d264a04442bd90cf2e961dfc7014107820e044c2de800b020e044c09d821300d201dc43a81571a2e10740afc00b1a85055e0058107027601a40898077029b4d3458f413b8cfa002c51c8c6f2eea2e2a083caa918de041c07c80690016007ca77940d120a002c51c8cc117ae53f413783790275041e0838a79020e19f40a6800b0bb1053608381499352050e005810a820f31bc0838b8b0cfa1ed2083c00b003e28e207cc00b003a2aa2076c00b2ade03b2005c6bb00162322053c0c70431002e12484d300162084ac0818e812324848c281d48017002c64c408f8e5e10ba005c00b0491004e048817307ae023c0098fea81232404ae98481096a088c45584ee811f1adc0bf817307ae4b7420c404b80962c6a028d59d0d0a3082022c6291479002e35d88c9104247cc41083bf008a055c58f800b1472364c07787310d72084c26987fb18de0144660940d011e30ac00484ad0a9e51cc3fa80910f662414b3f84952dd22f5c40c96fd0632458a047c4a1041a56bc177971a80a320841df804502ae2c7ca779259155207bc68b4045971601140288aa9001628e4089869f1042285458f948d02ba5aec660808f17ae1e0c6379331071a0532047c39725a501460058a39171601142a7869f09a620848f98c6f1daa014458f9747118e115c0c14051a30a24844374045971620846158149001628e44108ed501ee131c44e88bf2c7e041a005c821008a06bc0058c99049206bc028839d1042134c8f79513011e03e45548b1f0d6233043cd881b075a10ec44587d5119e4b0c5c586d5268a31bc0cf817c8017002c1ca815f001501460538bd701f233040d7882100a202aa053c3bf014e119407cc8210492496404740a7835e115c21a882104922f5c66084d3075a0144b7491ef18562c7c122808f031218c4688408f808a345a028c1af04920e6c1ca8c2b2eb231bc24f8b8b041e023a022c249286e06bc022802700a22aa458f8c6f193219fc4f3832281232aa46608b1f0cfe0242047c3710359011612481af1042134cac08c99035e20840d994ff18de367c5c581431856544c5eb8051163e11e422b84d32b021a6c12280452a0641540ce819f1cea0054006808f01f20732022c143104253fca898bd700a22c7c23c84572b0210ac21487d5033e029c688863d19f21d740228886836706bc6cf8c6f1042134cac095131932060e5eb8b8b030633020d6c24505de13041d68439061e20041ea41ab8cfe1a6c5d741a988f25f32053c0a70d09060e21c8182833b131c106823307265f9a0c1c4c707bd052e0c18ce88123069c048405180a255bc0d74051831609242de8821035e134cbab8e952a2656043c38c2b0f9a0f840288c98821b111425d8808821716f407640db81b603b600f818a819b009c0348a5481770f0c066409d8942248cb83892c803f007c00e955d003e0074076839b09a6470464c80bb013a007c076801d0736134c8fc814318de131c33f869f094208346608bd7075a09bc35a85bd28a6342483283890e1e1d2a076c0bb003a027407681a919c903b667280bb013a326434f867f0215027600f97591715007e690801d003e1aec04e84ad19e5027600f80bb003a043434e867f19ca2e2c24d86c3124202741e38cc0803f348400e801f073602ec33f86bb0d3a367c637882d17164214195920e803f348405d801f19ca03b45c5401f803a007c672975b1982072417b410b8de21b0a076cc6f0cfe126c07640d98b362dc2066c4c922f102ee00e80bb073612b458f92d901b2088c43c814b02e603341a640bb99ca2c7c00e80d9096a088c0b98ee10cee240496c80bb093a033400c810b02960dbc97640bb963e007405d8b8a833719f425e869f041e125c18b92ed0d860cfc491892d1086462447795f1078a57820c4c4a107a50616a6a824e8307181c11c40c78e2e031a0bbc4af045105b62579576828712b41dc410583c6063a013c3bf004d002e1df800a802f160400b40cd819a0412089c1e3022504461c5827c8213150c15a40d58b220c82063c489084102764138602812f15749b5401f821a01a200ecc2b003e007404b869f2b4a28e204bc0d500390116977950b1d06098c132944d008a003436c94da803b007404b8e95163d007e04e801d012e3a5400f867d156e09844e440a1971e1a740de89ca813b007404b8e95003e2ae42de866716f1025e68881430d3e001c0638c9880a334246888bd70ef209143e090e8803b00740288c0e80d733642858cca80a3007400f8b71043a00740288cd0803b01440358c19003a025c34f806b0cf6028404e86c3092e19ec25e869f124224b48c288ef0d8a08d4af084eb033e03c44f68c03086a110c1b7977517364ae45f4409d8cf61a7c6c78548803b025c0358051003a30640c4809d0c6219ec00386bb0f9a307c3e082d3218e300c3998830813b19ec34f8d8f031212742a495e11806309421a844300922e6c60f809d067902860358188812f025c035c1e900d618c400380510d761f346488d010f822f8a035c01f00d604245c2869f01410426035869b014355ac4c5890d0ac101ae0288d0500d61264028801d003e001c34d810910d62de46488187196602845158f8f18bd0286050818309324dfc6fa808f067a10d40e7410992de) (ReplayFast.packedGroup 6 0x5e251800b009a21d433e80c719ca039434e811304221b0444189232312200c3df87bd0176345c08680170e1a2df200bc69d00161b04490898f230a078c00b820f2be65b6cabe8e6301e6068438e876302f102ee05d804d01ca002c0b48cc08177002c072804d19ca21d434e800b0cfa1b04490804d017619bc0418d168177013408980691a2202ec5c540838d5e013408985770d2a002c0418e7b0a72085446940c7818e339407680e5009a044c034800b01a2043405d8d1702d22842068c0c719ca03b405cc04d02260844005870d1a2e272c07280b90099031e67280ed009a002c43a8a2e818b031402640bb895e0342026c04d155102468fa8068809b024405d80c701ae01dc026867d070d013608e80d7097e01a4005801d009a19f417884b5021613cc1c188d72e462ca2085c2110215047606b807700d2002c00e804d0cfa07245b284bf00d2002c46b81370f1a0e0cb8b8b32821706042299431000a094a06dc3d916c9035e034800b003a013406d8b6e818f02ec034800b003a013406340bb8cfa01dc072800b2306330405d80e500d21354005801d05e2352c18b878d01e20da41b780d6817701dc072800b23063304034800b003a02ec67240e580123482070c1911955036e005801d00120a0a05dc38d1ae9024651c800b003e2aa203bc00b003a007c2a7406998de0244034867d060501a608580bb0226036c03b8069124621cc3cd8b1e81b7002c32680bb02160244034892d11de33c467240bb9552002c00e810b01760244b5081230a9e0f6466040bb8176042c6cf89a90176042c6cf809100160074b5081c10a9d02ee05d80910d3a042c034867d0242339205dc0db0292002c00f8091021601a4bf08a1d0d3a26ec361820d092e13244908923125a21cc477964909d602ec27440db8216036c0868d17095e1344034800b01c23bac07240db8216038406d809100d21a7433e8121151d036e08580db01c226a2086ce8102ed036e00580da8123002c0858069012221d400481130426043468b870d1a290436004809102160434034800b269a2c82086c10b0122044c03b811d021601a400480910226084c005870d1a2e1a6c0868ce8823b042c034800b012221d408e40cd8666248a048c0f90122002435d882d0216002c00e890500122f6c25684d129fe507c2808cc50ef609bc8ee40918016007c00e854f019a09c4005801f0121048600584bb04e904760048d1482230024591410b828604ea083c00b14ae4d345aa40f980122ab2066c00919d10326004867f0cf22c5a063c009171d02e60058da4814f085c0904091801228f2013d3bb004d00260638008804f4eac3d180a68013050c0048069012204145ad8091020a009c00480b918dd02460048c6f004e12ec0348091019a272c6bb800b003a25fc2a740918012024401340b981922812048cc6f0122153c0838c6f0122153c4909185270228e2048c69f0016001c00e8a652496267a013c0090122002c05c801f004e320a05cc00900d2024433e80b881cb012454f40e18016004c00e40b98016359c50d404780162a3c57c8cd9003a1a142a78873028d00fe005801d14ce569452240098016011c089800910ea042c01f85371a2100fe0238009021600fc08996d1001621d408882110172319451897df277102e635c81130ff62b2a01fc10b0d72002c0238875094619f4004811303c602443fd86bb01f2345c34d803f1242248c492892d122e462442288ef100a200c3b887b901ca111408684ed023a31e43ea8d110d2a08440f1817b017219d42e685d70c1a067c12080e1293e192208ecd6313f5039604881e3022603e466c96d10122287400581130d2a15dc28a85b90b3e332c05e80e500fa051409a410b808e002400588750216044422281e3077e024435d873308c6584a088c2110016044c048870d19b1042e023867d0012044c08585bd088a002c0898d17178e272c01f9175125a2d0447781b4821719f400580910d76337c5b884ff1bee314a07cc53704fd00260048047018b16f4089400982161ac402380f9088a002c43a867d02261fec00480c504262b2c60f8b151d5228c2062c10b0012011c0f180910d7603e4222800b10ea19f408983bf0e66118c71180c502ae2c5400583d10559042e023800b029a345a07cc00b0122350c57c40c58122002c35d87330e1a118c711404781f2011c06291750315011e005810b018a03e41df809100161aec2a789a9149a2a3c47c8a59008e4d1463c89231f720d7cb0941078d3619f408e40c5818a031e048896e818b03e40638013018a002c00f80f90012345c083827118dd041e005869b0cfa26ec4fd84bb013a1b0a063c0c50016007c07c80091a2e0124063920118ca360c51840c7818a002c00f80c7020e002c5a888f915b9041e0648b8a818f002c4e5819b13f5031667280918016042c0488107293602440838009071a12b49d587a30222363414580c71b210246048800b0189024604891f5020d055e3868a308123057c0ab81071472024468b8b8b0d3e4eacb7d87d50eca3302048c00b0c9a2e2c0d2869b095e041c490892501224614422818d12b62f5a0afc15702be2c7a0abc0f902e6055c0c58107071a134c4638d75114905ce0ab917501f1055e554810700160074256838d0cfa153c0ab89230016472458f41578d36))) (q (ReplayFast.packedGroup 6 0x13c7ea855f294e01447ce82b10ce617b42fa908f0b461daa027ce231c4a157c0a080510b4a16bc2c982b10b961a349b040258e4e150c012873d1fe1009614880591faa1c9c36b85430df6013c0108855114623cc72680890aa6093428780c305fa059c7ce8025203501662a186fb009e008402c850f0a1a160403488551146393404493c10aa6093409181e31f3a0bf40b397ab203600e49ee40698a86503a02cc7270e79009601c8543027202cc2c090371fe2009402c88f280a3415484686f5294e3e7496588a300a24244380875512a21cac84780030ec61ea4c004051a93a17e45a34007800e170c68e4027804e3392026c59529a9012631a8008808f002401ec013007718d468b40138026562c00440138026326200ec5bf0011004e004800b0026208400e84af099e1df4a8b401d803a004c00fc03d19c90076009882123e6002a009c01d1d2a002c257800923aa007c105951702ba00ec68884a30f821a0c0098cc08077331468a824317b5007e00e8e9500160024a8b815d095e47546a78d7506de011c01d8a3117a60914188801e808f307c01dc5cf130d0076005801d19ca47d45c584a30d46061c6604027870230aa00ec009003a18ec41787cd1a221f04863401d801218ec6728a39001254ac00e8b8b1a2230ac25e87c10d060e04596401f8b76340200ec00b0c0e084425a8e051202364400a8026803709ecb5c400b8012562c0058c9880275984401400b80160024009801d0076006c00f8ed90eb6011a00dc63b0035011e41783a5028a1e1c31d8cff224900ee00e801f001600240098ed9007600f64128d20807717841df87cd0f8220bc1d281452251007600580092a563b6430380130039006e4128d1480273b64a9581e3252a137ca068013074a05143ad85bf2ba614ec00d817f26124c4401d803d008e18ec6884047877e17843e087cd007f3d9487a911f128e446439385430205009614b8108803f004c00540178a7e0222005c00b0c76002c1df87cd1a221f0468885bf0b7633e4684883f0a16427a005c0071712005c00580070d4613842518c6d11923e3a00bcc6f171628e40048ce51d2a34442dd951702ba478c05e84af01ee173c3e086831a1216fc67c850b130e179c410889929fe08bc660400b800e28da004cd1d000f01a48fa801f002e063c03b800701b6002c00b818f000e007c03b91831981001e034800b002e001c178818f10ca12c400486bb106639147238252803f00245c6800b002e001c0c7806910ca1aec00f80091066391472388e1008e19f401288f91475009600b818f00ee002c003806910ca00240704017802e326200ec14b083d005e0a1800b00a20074041869d004a19fc360892310e61e6c00b80bb016226a200bc69d001619fc360892310e61e6c49688ef1242263c00b800900920d7c466803f01f6153a012c083004a0144048869d001619f4360854f1242007400b8aef009a2932048c051010619f4005869d0d8224844c7801d002e4744521866f01222ac2041c051003a0284023401d80d2002400586bb003a573400580770106378c490898f013a394c491835f119a32a204ec00b003a01a400486bb2b9a020c00580771bc624b44778009001633142a48ce8810701dc34d800b002e011c33e816e80a3027404180b900a102ee034800b018e153a05cc4a10cfe01a400580a10d3a220c3608771124621cc3cd892b017a26a445080b1ab4a29ba050c00b1a8603e2041c083013b002c072869d0142014433f86c1013a19fc34e800b0d82248c439879b2312005c2518069134600fc44183072336153c3df80b123ea041a050c00b00a20394050830b0cfe01dc6f18923125a23bc8c480690d3a128c441919b0f7e02c4a6980d88143002c03b8de30016027450e4051802e2c7a026c0090226002c8c291c715a22c6c20d80a08093268c2a489a0808f005c088402580d2002c33e8047004a1a743608921124624b44c7887311de012425080c50f3624ac3428e53017a2a1400e888306be1dc429788a11945012600b80251d922c52012c0470016012401280b92f320142012c0490012002c03b80c9009a0092023c0170cfa01a400580bb0d3a1b04491892d10e623bc06684a10f3624acb248685017a011c189888306be4cfc3b8852f14d6228411e40478cfa002c05d869d0d8203340418047013b12fc04e40478016005c33e80bb0d3a1b044918873019a1e6c02340cd802e2c5476480bb802e00240058049017601dc0668de28177012403480b91a2e0314028869f112a263406881d301750346004800b1929032602480690016007403b80c7871a12b43d38de28093005c004800b162e21d40248077149d03162a78077002e002c33f86c1124621cc3cd96490d0a0c4cad28a6a809b125c00b80c900161a6c02684b9101d02e6004800b269a02e2028c54f00ee005c06480090f3601444d540b983562a8a041c00b00d2353c00e404d802e002457881ab1971005e0628091002e013408280090226020c8ba80b917e60e042798c9a817302e40684083802e013408280c701060134082801716b1020e33e8017009a0414005866f1a2e320434e867d00161b0c041892081a301340828017022645d406380690016271450089df0cf205aa063c009193502ee004800b10ea2e0200bc00b009a039400b97df19e1) (q (ReplayFast.packedGroup 6 0x3e048a6816b227d06363f9800322c6061e0c28bd482fb05f440d4165a112421c0b4908a8257446c890816b1ecd049e05f94fa80d302a403440ff8b1617ca07ac61328e503967e58fc902d63c0a056d11f223a200489040a585ea3d0a03cc1011e6d01a63ae83bc8037006c027c63f0011006e004801b06de013c36780aa809f18d400d863b06de115c103804f1a3e3af4a8f86ab0e6251ccab2847d0d96168c93a404f88ba118422b8d1726de000c0c2807f0f9a041c79f40138026345a00dc0090c6a01a400d836f031e01e422c827b2b82013c395872905d901e636791f3031101ae7ec816f1fb501a65eb838319c9006e091836f0406081c00d80090c6a058c034808302b60a74052806b0b762242035c36f084a0634258812306de23844fa84dd030d01a6004863b00361f34035818d00f23f8436785b100d2431a03cc1271f4e013460a875d00ad01ae08683831309015e84f90ab02d242d200dc0090136025410381fd0406048c1b7863b0c6a058c68b801b0d961b3c36480e50b760af407a8057024e3f547f284e30e45015e148806b21aa4fbc16c906b203e40ec8448fa120b2015c0a780e7015a01e2035c06b1f423e747d18e870dda3e640958f9480d70dbc0739711016e01ac74390710e8603fa035d089215e138c0358cd081eb0dbc15e812302d2064409380f51f4640f471880e72e22182c05b88a9000503d609382910246435416c80f51f2a40cc81880eb05fa609a07ac1650c16000c46f80f5211a419c3c9905481eb049c091819301ea408c3c9901881eb053c07a4193a0c63e5c82884e301d60bf414d40f5824601e41b080ad01ea228cb8091931fda3e620c8c16905223f1c7e28fd51fb6435416c8fd11f9e50848ca836081cb025400d86c90d9618d468b81630c76026c0fe85bb02460dbc15e8e771c523f5c81c81271f3e039cb8880b70cea0394460894c803707f431a818f0d9e47cc1b781890b62006a01dd3df007503163f9813100060dec062418f9ac633920c6c123160a05020c5c24718dd06263f9818082b709540ad8bc0830f345c3f98003018a0e0c0c2cbb90fba2f6a0c1cfa102de3e8a01dce87085d002e005803a82bf12b4a7f40efa68a03bc6c9929502be4ab20c0c11b000505fe7d288011f4d05f6173881c82f736aca3941419782050451c41798bbe5dca0bbc53f0a1d05ce2a38cf880ff01fc67c416f8a8a33e20b5c54319f105a62a08cf882cb149c67c412b8e3604aa000c2950001050e2b1814281130a44044415383c6054a070c05301c1002e19d800a82c7048c023415f8c4a1ec2041c47f0105055e3479309006625f20a6c0150325052600383a6828f326449e8c0c82872aa431d844c82830e0c1bc8c50827f2e44098413b9a22059458f41398ade019209bc0630b42044c29e404399f2010c8514045808a28d2040c08119f104062858cf8817337c408080b8826b52ecbe9412ba78e0a8c4a1401b89aa006a090c4ab0255047e34291cb100d0176347930909de593402e823e823b170c08c411b9a4254a4660410f8dba3832086cbd30f822eca083cc990f823442082cd090ef22e62070c721279501f600485bb021a11dc082800f00fa595c2e193b701c216fc0248aa90c5a33e451c8d091a22086c58f40e1aa022a6ca40407d820a043426b84df09a2136c23b8481001216ec2df811b0012043c0248cf90d9618b40788a3909de2aa4083807d086a0b3cae580e080fb01f46b1801f10a1046e004810d020a00cc2df810f09be13440248cf90d9e28e4554807d022b007c7a14105821a120408d81050229046e00486b30b6e15fc28f4105821a121c00486b325ba041434785a505010416359810d046e4b742ed862b09be135c004811b09b616fc2dd94ab0c5a012408780a309a21b3c19285bb003e473c1a38104822b045449c92dc821b084c004810d08fe0472088c16302ce2c52082caa919de288c0888cc715fa315c3458165020904361098009021a124408ed30b0b4a0424a7241138d1a4b12088cb0119920f2c62c410d801216ec359810d0ce216dc00485bf1cf6208408f81150b861fec0248aa90d6656cc926801f0c5a04442818501249257fc08980eb0f0e30ac1d1845b032e0474090807d122a0c4c6f341219a6e34941868d50823b065c0ca8dca822700140c2839707d2217c8b18bc882231a3c1ee9480821b002498586b3249a084c2d2810880031c94000410b804a4222084c6cb0c31041e6688a1d15f2086c66c41058936223448141038ff6007c73d40fd8962096a07dc4772b8903ce81f80f31e7903e629c85350c8d03ce0f2902281db03b482f86f720ad03b637d86f9213d039630b907081c3112421f8bb881b30fcc1d8846681af2f6c5ea83d9177103463708760819b170c51c40c9800e28e2063c5d30bb60662062c23902963382061c6a50996599c11940a78426029a05dc39118dd02e66f88f2703d6405a059cc2d0ef2342a058c13f16ed02865678779161502766ab88011ab902462dd8008811348bc044800d01f9022691796f52736353469c829f1a79020e246800507d501de76c800880df423479e81eb204500061ff87a912da1f7c000897911720b02034c821119201bc00f4059857616c4b8b40519e860794813404f83ae1d72012cf3520aa0a447118e2520ce0b8c1748025210e) (ReplayFast.packedGroup 6 0x41d20e9cfe92432074a09bc0e1026e418a06fcf1901be3d7a0e9c137021641d209bc8b1243a5264863410b8e4203849bd8fcc81f704fc01f90950ea6040c09f803f0e061c0437e86ff0db200242dd85c3003e47cc07d8e33226e44b486f810b05be0b3488890fb028a0bf449e8133020e058409b8ff7304e44c2085d12d1c661aa47b5816b226216a42d098211b5651cc40b40fb8012170c51c803f0ea603ec554810b05be0bd479a410b83a61bfc01f810a81f7074c37f803f01f6042e400911281f700242e18047027e1bf437f801f23e616ec3a9803f0e061c0416f82c7074a03ec448810b037318d491a40fb803e03eca8e85a9100206e489941d3827e073e004801f23e6170c0c741cd823203dc6be41c987e2041a0e3cd09020234420e2c3972a45070e81590528383160c1868c18837f11dca9041bd8dfa1bfc8a58f0f02d63dfa0dccf6d02d644ba072c0e51f1506be880816b1ebd03968a2816b22a5037e7b78f871f163dc47a880e1005e1a82066c1fd1bc251da045c3fd198100fe37e82e1007e022c06680df02523cf206fc0cd0116039401f82cb0dfa16a406f83490686441206fc0e50b560b2c16e85a906ce001c4fd40cd8116037c072803f05960b843818291019a3cbc79887f1232a06ba066c08b019a00fa0d7c6d90dba44f40a8872507ee476c001408b81ca06f40dc81af0b5600fc16587031f9e3f44184808b152d06f62d586fd1fb906e606f80e50b5600fc16582e10e061bf41488f091e0e3c443f888a312a616a40d68f12835f03942d582e11e0a1d4c17a803f00362aa206fc0e50b5600fc38081af01be06bc072803f05961c0c38086fd2136415c8348309011616a484e41af85c21c0479b40e5827e039417087011e6e425c37e870101ca426c07287030e02415c37f8701007e03940d782910042203445191931d6235140db88011ffe16c48a141b79ffa16c48a041af859641a2072c75301ca05ac165906b0ea603940b5803f0dfa06bc8548eb111664e7c0d690a6835f16c40d788b1116e487442e80e500461d4c0b5803f0e061bf437f86e7052200240db8e332296400476890e329e6348c41e8553049a078c7dd902f05fa0efc0a741b78fe241620dad0e70fe245320d7c75301ca05ac01f82dd0dfa1bfc148813f001216c40d781b50b4616b436585c30b7606dc71990011da219d40a8861307ee51ca0dbcfd90db21b740948151122a0fdc67b828b2b361fd20dad005019b002409480cc835f1c94499900320022004803413f8d9e0022072c2e11e7204fc07282e105963cc209fc13f05c21c0c4518f2f007e0b8437e86e7052200bc2a987f1049a51d417e8e1d1c660efc77f8205033f00240a7c0390b8616ec354858d01d217bcb9240e585221d4c170803f027e1c048c9935707ee1c9c89e805b265649b407280ad0c0e192432386a9029e3c4c6aa8d530b4a17ba0a7c5b10b4634a469385ee827f00fc16582e10e061bf437f87530522053c016813f033e3ddc7ae8f7f101a1e4c94e88a31e2a464c99585b11f05053e7908f1f1e3a3c8c02d802f101a1e4c4518f0123264cac2d88f24827f00fc16582e10e061c043a982910bca06bc09f81e308b206d40728f4503fe224c0a78f28836b117c3a988f3082a160400385cb036718ec08340e58e4e016c8c9926d26ae4cac89e80ad0c0e51cc07285b11f0a07fc2018f2c81cb3c5c0ff840301c906be01f82cb05c21c0c37e86dd05223d247ab8f73107a228c8c98953035a3dd42d88f0d02a244f41fb87251ef2200495b8f7a835b1d8c1a287210f2904fe2f2802d007e0b2c17087030dce0a4409f851111e623ec8c9884b107a3d1402d8727227a4cac78385b11e9904fe1488aa9035a20f409f88a3232649b416582e11e5600fc38086fd0ea60a4407983091e62609c9ab932b015a069c79685b101c906b617087031e5d04fe2c08753000e172c148883d1146464c93682cb05c21c0437e86ff0ea61b6c36c82910d961b3c09f86470c0a175c7988fed26ae0cec1fb935528e6076c6c992dd0cc504fe30380ad1ebe20047ad40ad80b60b5a038c63528e500fe00487530e021c0c17082dd007e16ac2d885a50b5e1bf42e186cb0d9e04ac038801f01ba06b46d6407188c201c201fc70305ba0b8437e8753007e118400480718b762aa42e186cf0a5641f448a82f51e6500fe00482dd05c21c043a986cf027e04ac00f85c30dfa1bfc367813f0b761aa43a9870305ba414c16582e10e0201c440d847709060cc40568aa908be011c31d820501d63e4c01f8efd023102b679982f5122a02b40b5911680e3170c94a86fd0d9e04fc36585bb0d520b2c16e82e10e064de4038969d035a168c2bf881d08ee120c198948101d63bf451c41ad8ea6040c16e82e10db21b7433a86130fea11645548f3303570bd451c413f85ba1c040d5813f20ed06ae2dd8d08827f1b2c3a980070b0206ac2d582cb05ba16a41b3875302061aa4003858105c21bf43679303035a051407581af1552116431a9473102e04fa0d7c1e3035e387c08bc5a12966045a0d7c0f30b063e6a0d6c28b026652cc44892348357168408186a90422011ca5992350c8e17bc11284ef096a5b720c7c18f1471068641086cd0925067e872816b1e9d036606c8468833b3cf484d816b214d066e7a18195a146064e0b590ae8323)))) (q (q (ReplayFast.packedGroup 6 0x4b4af94093a2d635ea047c58d0c3102360ad8a3881171d7422c800100fb01c4047875480e31d7400091ce80b71fcc022800280ab02047978f3b05563cca029d03b207a05a481c403fac9a38f2017c75d0002499a016c82b2c5500a648a87872179009634686390bf617b42fc94f4804712ac22d962504a25eb44a281c480430844255917d099a0ec41e08327016a520200bc1870005002e016893b128247ac90e885d02ee09340b3801680031bf4381803f027e00043ec86fd004a38cc0118021027e1bfc381803f0002001c00485bb0e021d4c05597f305be02ec0058aa900de00bc0cb814d005218b47b5912d246a05ac898402fa3c655c4243814e805303ac014400b8012002c075908d005300a48b48fad079a3272014cc99099230ac177849f079a0f140ba8e5711790096011813f0dfe1c0c01f8001000e00242dd875301560b7c1cb89152fe6322c01281b31551009617a8f2f079a3cd2011c13f007e00040558023004204fc37f8001000e00242dd87010ea61b6c36c86dd06de0b7c1cb80bb0722245405987a5099200940728c2b005200bc03b807d01d602843f780bf1f86202c7df402f81e2245405894f70d4a478c09380a080533a9c05880f72006014c7fe40258db2008436d800107221e9437f813f000e00242dd8023072e02cc48a80bb0dba16ac2d08ea7016203dc6de90131b764034c10880b0fde4042011c021027e1bfc01f80010dfa1d4c36d86d901560b7c16380bb072206f488387a50b5645641a79008804304fc01f80010ea6338c0108023015e06f2011c021000204fc44f85b10dfe00fc00380091d4e1e3467185bb0e021d4c05582df072e02ec02a891501ee02c2010c13f0002338c01f80070e021bf43a98021004602bc0c84023913e16c400485bb041602ac16f839701d600a448a4021827e000444f85a30b62338c35a91f30dfe1bf401f87030012170c010908901560b7c163802480431fecbf988011c66008408c8a05079a0f3c2f79028804300247538c6f1716326407b83cd1fcd000609f803f01f6000401088010dfe002400f86a90e06008c00486ff0b8628e400f91f30b624a540178b8a80ab400c0db805382d63c52017c08d18dd008609f80010dfa002400f91f30b8603ec3a9803f004200bc16f82cd00a642f4728818f19820ffc87940538dfe1bf4381803f027e03ec00080210ea6002400f802f05be014c16691f30b86205402a805b011610a423c8489066205148299123079a01c2045ce11031e070c038c31b1905016e1f88e1101a5015638186fd0dfe51cc02a83f11afe38440a29049011643ca02ac0090c6a0b3a029c009003e47cc2e186a92a3a36ac40b97ad037e51cc0a2862d020e448a017c0f10d521c0c37f802f0b521684a8e8dab102e5eb416794732b2206e2017c7010dfa0672010c13f00021bf437f8009003e03ec3a98103007e1c0c38081cf00420b7c01785a90b623c44800816b1ff500be3548023aa3a36ac40b97ad00e20b3a010ce330d523fcc2d885a51b56205c36580f50ce9000607d8753020604fc38187010dfa1bfc1488001227e4574875802f2932228c8c98021201616ac2d88191229a456c16f82cd224a517c88440218522008489280230322453416691090e4e44f2011ce33052216a42d0915b01c244240858e8680430a4416f82c7032244242d480e122b5000607d813f007e1c0c38086fd0dfe1d4c14880230002024c010805320a60654890812b11460154166919324da43dc16080ad2255014e049813f01f61bf437f87530e021c0c01f80230002014c0c98f4280a70084049813f01f600242e186fd0dfe1d4c3808703007e008c0008291059a41d483180530fe21e4c45191532326054416083f707fa455482694731c2218b40e44021812604fc07d80090b761d4c37f86fd0e021c0c01f802300020a4406f8d090b0604cc451919312a6016c2d88021059a05847d981ad1f8100863a9813f00461bfc37e87010e0600fc07d8001001216ec04980df1a12160c14881331146464c02d8129061216c44a980e5026e0f3401090ae8253439c7d7816b025104ce0da87f102d63fa47d7812982c23d4206fc7030e02414c7fa812b02c204cc0e08fb680b704fc38187530522401c7f4816b0fe23c6445182cd24da3fbc02d82c1015a4052049c02301f604fc38086ff228a1c0c87083cd223600fc0048c990b8635fc0138a38804300fc37e86ff0ec61c7c0048c99028e1e542e18d7f1b29000614885ab0b5200041668e8701be3dc488d90e11ffe450c09480210692024a085d8210011037e00485bb0c5a071a000c29105c60d9c1ad93ef0c0e037c00090d321ee44341e6830917ce24f464c4001835e000439080e1021609cc4b883ff20290006893915f21da403c000815122c20ff44b8904e835f22c4459921d273e06543f881ad21d9065682998032251037e87f911b1ffe450c0d6939101c1008e07d813f007e1c0c38086ff0ea60a4416f82c700463dc48a290ff21c20084a4c88a3232649b43a09147015a44e42d585a912e2042c8a140ad8db21b749ab93510159008e37f87030e02008c0d780e5032a3d447bd802f2932016c06f4137a29e05ac7c340df9146464c93682c126ae02b47c683f70c0e51ca011c6ff0e061c042d585a901be008c86185ab0dfe1c0c36c81d3026e) (q (ReplayFast.packedGroup 6 0x2fba036c0ab058a009202ac091250d00961c795e88043032405b875d017a02dc00380a900aa0bd46988021004a1fec05f83bd0a7601b40374055817a2aa2012c007017a02dc0128055017a02fc55480b7000e02a46988d33004201a4036944700df03cc7934055816e02f400380a9027e0452012c105004a26a2010c13f0041009603f8a62804302f455485f9016e001c0548083000a00842c99369007a06ac04e4021817a02fc0128aa90bf602dc00380a90042015426684d108ca076c05c4055816e001c05e80a9004a17e4497808d086a020c05f8d171552522402a850300de5464040803d1bae1c1c513800d0f0214f43b48171014e051a040c0a9015e0204bf840af9e86200479f406f87461e1c8fa91f3007a02c40598915034a0bd4061405589ee12b402a806e811b14043ae84ad25e201be3c3806e804302dc49780bf004a17ec2fc812109560084bbb8f6109160ed409480cb030100962fd85f9017a02dc0038005015e2aa4497802508d2119c06c9777076203f4082847d015246ac0468f32815f001404185f9017a02dc00380a90b264da401e81510139009604185fb0bda02f403d8025015e05540568e230266001c05b85fb017a02a455480b9017e16940738011001a494a073c007016e15fc2d280bd015217e48488dd701ce00f451c880103ed055604185ed00f611dc23e81330b46207400f909482a32f5c0408aa8825301d40be410581020bd44ed40f39a2e03460d28b8a80df041401ec1291e7a00f40374041800a00a404194ab008217ec2ca858b012e04cc36e815102aa01242ef406fa14e05bc858403d825206743808e33010600a403781e3009202f4089858b007a0344099406f800a236404187011c66025c008800d0122044c22680f300de051c05f81dd1bc2105c2d291cc82b7024428d41598052020c33a814723c21b7428d41579552006c51c40bb817602aa0a8c04102aa25f4bd4412982a2048c0ab8f3c80db00a4036808702a6078c094415782e642c20a8ce3321360544048840d00f617b40a9c0830b4204ca0a8c1510c3a0244a5580f282a3024409ccaa9017a012420640878052020c98285a102662aa405e92908057408c07981e3016e02fc81f81e7211a021c83e80070272345c05490b1034e0a4416482d520de417497e802b1162487498791f71f4a0bf4b96414f8aca39da0a6c8c12c5e1fec33a414780f6020c2f68132828b1c241478786826f04dc81041439fb205a47ed4137a03e05a480e412da15e04b40b4816f1ee104ce33a800588fe0012096cf7d02d644ea042c085090a47fc8e0846101120412094c159025104ae00381aa825316ac9129252824f339451c8d0903622c7a091c72d0079047e24d9736823b33046888c99086e047c57c402d89365e2a004c02d0011009601280088227050c004411182ae0022084c1090011017602e8008821720fc00440fb8416002207ac859001103b63a8800881d33af400440e599fa0022070d5170011037ea80800881a7478c00440cfa6120022065d3390011031e68f8008817f18b400440bd8c76002205bc639001102d6319800881071aa4004407b8d1a002203ac6ab00110116356800880531b2c004400b801236ac3b38266800b002400580b70106001436784870206140c0038501268e34ca005c009016e020c00286cf0ffa121c3fd800b0c6a18ec3e681030a0234bca7f8461000e00a403f8119008a3be2014c7cd0ff604340c38ef880172aa400480b70106001436782f50102002c31681030b76001c4ed8009090e140c00387fd0ff657a41cb9339008a00a2005c0b70106001417a81970016001c189400b80121f3417a811d1bd50016004863f0ad618e42a885690b9215743e68aa9032e02d46e58005062601ec03a8e291c3238b471880ed00161c64b1040b59a5a044464c408380121b3c3fe8487010618fc319856b0aa215a42e4855d155202d406588bb267234cc68b87fb0006011403d8184816b0efc3fd801f017a3982041c00901061b3c2438103117656040038aa9017e02d44ed40bf810234ca041c0090d9e121c06780bf018e020a067c0b7000a123400a80cf01060fb410185fd2d59033e00484870d9e031e1038e150a06040a05fc48704064e1c9cc89a5020502f66af8edd1dda239476540b780121b3c24380070206140c00c8a38816b0bd469940af82a608c2056d5450011028600484b52a89023e8b98008807b1d740008754804312ac1f9400f801e0034018855a80330dbc01e800923c6545c05e815d02c62aa400c8d17015a06941ab81ec80330074004816300ee023c0508b8b024602a4554951723c600e4347803d042234cc79381a3004245d406780190b4252ac03440198d4e0854089801929aa14e40344021824602a401e8d332a2e478c01c868f042202bc07480b700423302057c0a9015e34cc2c68616815f165403440a1803a00240b191e3017a082c1b7803d02460e5c05d80ad01ee02842dd87872e5a02cc79e40ad80ee2e2a047c00902c602b41cb81232a2e478c35380390d1e084431686152592116c04784870ce20684ab8408f8422023a056c123003a0024a8b8e1123c6058c01e84af1a661a3c108862d0c3a1864034858f08e100f60048123015a00f455440ad8b7e0bd2010c6a723c6545c01c868f042219d401080c68143) (ReplayFast.packedGroup 6 0x33481f4003802a191c03d8103008a17b40038083027e345c72280250266033401b8081012e168c001817b021d013e003818e808b01141de404d827e573a022c007002a013c02e8045006202e4048804c809f001c68b8015019a014c0688aa8809b342451c80c1163d012e09d8aa88093001c0544047adc24e1a01dc005000e0074059819f022e116c034402f83f6003200bc1f50019005609f801503fe013c0048103007602f402480170052020c048802f003e004c07383bd2976147497883bb17ae56646d582e9278a4b82017c04f002e00ec0f1802f0076013c0cd4017802a013c02481e31d0e19840434015809e005401d80470026208400b4047809e005403880030092013c00a808b02350056027803b008e012c0268049005202f400d8153002a000c08d804f009202f402380290076012c0268153002a006c2d485ab1d0e0024003813f237e10bc00f845308b242e41978149021901366988e2f02e6389a00dc5a9010604fc00d404b809e02f402480910819011e09f803b009e02f41de82b1007a009402a804190020552012c0251e8500ee0fe800c802b188400a88c0803736ac03a813f005216842d4801a805f02447a181130272009685c816f215d006e40b80dd1295005e02781e3027e02447a18013217205bc0b990af0272428a006c13f003a0244004800d23e6006c01280bd029e005a012c049001a47cc743843100c64c4c9c685ab049646fc1b780070012011c00f8120803701249f7800d000e47cc038808b265e006a006c007001200340a48049004a01d42b595d1017a00ec40b8dab27be51cc017403b817a00240a482070b5202240b2804301e6138c0a04025801200340a48049017a013c3ae802527be043c017d279009e078c0ab80f2804b0034027875d040602f41038049004a00ec0d4842f251a608c37086d928621f3c93c8040804b0034027875d0012052410380492876035c15394170037036468b400d80920032009c071005e513a006c0091a2e011c039800d2d424d143f9805b018a000c0a5804b023e0244093400d840e002468b809f008e01cc00680910b5200ec989944f0006016c062814b0096047c093400d810600a404f80090206081c10180bd1a2e011c0068013004a513cacb959900060224240847709061214040813702ca006c1d282d10b62443c07e81d10122168c33a804d0f5e073402b404d817a00242ef9711066e1dc408e40258026027c0068083005200240818207040602f404a809b008e0094a39956524f204dc0b2804300360e94168804d00d6037403680850f9e03f402b81cd03a101b637085dd079249d2035c7310fea168c2ee95d50299013688780990962120424581288037002407984e300362872012c013013e003404180bd001213646d587e5004a02240c780f2808302f40838056804b020c0148207017a0b14c048429076e177c2d181328027027c00680bd0012004c0879279002f007c0214013840e345c03980031472006c05382c5085e0092006c0091a2e01c4017932f0116513c07780c500b50026006813f01560dbc0038013009200a4041801700e607f4a23800902be01b2004c025018e03a400487970e62168ca39847d24e90096098805b004a25cc35186a51a3500965c280db171d005e026800d009e012402083bd1d0e58ec09f80ab000e004c67180250746057c4b48016804b013c020804d077a16a409f8ce3009216ac743800d03c602ec6cc8087004a25a40c0404d801a04fc055804f009201c43ae82c701d2000c0a1811a8083078c02080910225010602780410426511c03f941c808302f402782b1001a04fc0a380cb0f9a001c05b803d009a52ec0f180eb08fa0104104808700d601fe048807e81d702f402782b1001a04fc0a380cb0f9a001c05b803d009a52ec009804903c61404a7f8485008208240ec808700d5032e255813480d702bc0aa97f3030601ac0928118816f02f4044c091029d01b603683a2810b5cf40418178801b115c024800d01d20602006c00d09f6013c230875d040e115c05e804926de51cc0488ce30a360ef2006c0bd009e004c2308457040e00340248029010602249b79565019651cc06380e50dc2168c048808524e90226074804f08c21d74103845708ba02f40248151016e1b6436e80070092020c0148005017a013c009845d08c2115c103800d0b5614f408685a1002a0224b2040b78092020c01480bd009e004c22e846108ae081c006875d01d60ef40ac80b704d105663ae818c821b1f344ed810d156503ae02780bd02b500363ae947d05120a1c36c800d0a420ef2009c04901d6004c070820502d903ae04880ea82ab42d4855816f015d02ee23080ba82a31fcc3e6811b020e455c7c4816f22a103ae00380eb027e5462075c0bd099e04fcac087cd01d61e1c0ba817f1f55051e23c967a82871334215847929fd049e65987dd1a1904866608ce50972049a02ec05d00663844c0393b6808b0114c0380a3047600549d44115827e3d0a082c0bf1ced03f60a18fd681e741dc83d816920f103be053800281cf084c07740d980b6000c00d80a681733e7c7d081691f4502de2d08091000e004400690710a7a04cc36c86df2d3a0a2c3c240b39c760102053cda7206902764bb9388811b001c16f80a88103104c822407f800a16940ac406f806e))) (q (ReplayFast.packedGroup 5 0x4c00780b5056200540148d090012028404784b50072008c700804f01e5002601980090171004e05a80911a9100460008821003e010c8f9804e8013002458f400f817e024400e8013006204ac0078d0901da03ec58f8009006e0dbc072802c801f0004410801d002600c4095801b008e31bc6908d09163e1a24004800f171650740c480f10042019c01f8c2a801f003c00840478062000441080771a2e00640708045171602ac0ae84b7086a5d4a00dd1f50035011600c91ee8037133c018812b000220845c58d211a2e06946ac80c3113210d443993312ae2038c58f40138002208400e801f0026013400d4043963e342400480368017020c005403b810600ea003c007008d010604180e680330064064403f8376032201cc007007d00de04980c88067001c440402d83160322013c2770191009615e80c8802304bc064400f81ee0322004c0c10191000e064800702c6004493440018122342406480010122000c004800f018204fc00380c915523eac00e88810149000e0008b1f004a0054554800319ca03241e595b710e623a45c580c90ada15540168bd718de330402c8026804b02446844003800e024400091f5031e000cb50812080070244684801d155200048fa8b1f000e032417a818f0005003e58f8001803a00cc00380c902c6009400780a300be04fc00040338192058c55482f5022900960038033003a02440858005042204fc0178001004a066a011c00701520274011972c80670074006402f805252ca015c005021100460078010802f02b406f80390331003600a8646800703040494001801a00040038003008241140f180a9002e385401582c903c602a414880430b52018c70990b920ea421483190c303963eaa00bc1e30002001c0018041002e00cc57f8042802f00dc8224001800e01048228001001a078c05482e1006d0036020800d15510006020801715520104003801701520b84000808d0156425403e802e806f42540f39026805f60fc6604003800e000a015c02f05aa02a2001c041185200dc8228015010602a41fa80b300de02440828aa9280224bc28e8d17000600ac0d280b1072e14aa020c015008a005455480412172048c0cd4041808200a404180151cf61cfc028812d1aba045a028c17301e901160598aa900830144822403180122aa2008c01100620442012d4771c2200c4067400b8016042a00dc01b0005002e108859501be033c25980ff01a9000e02280150c8e17e40018821000e345c0058aa91716069401280cd0081009640090408017005441080071a2e020c5548b8b003e0694012803d0b261c1c9d7878100165594a2740259852) (q (ReplayFast.packedGroup 3 0x1240038013009604da009c2df00ca02aa008c0911a1202d400a8aa90256003c03c8d108017024401480150422006406980e1008a02ac01d8023037e37341de40038122000468480b5002a2aa409580050052003c410801f0022344492c8041001601e40808cc11716000c8db4009816a00540488aa9025600241b787870652023c02140098026003c05a82b101220014012802f077a00140488025005e004c00780b505620054554802900921e1c00485b10b4600ac19693b7128a006c25a801700c211445c58cc10346014a00dc0b501221e1c00493af002a2aa40958001104200cc0a28010801300140488025005e) (ReplayFast.packedGroup 2 0xe800f001a002405a801501222aa40958005001e000407c802f2baa085c108847d091e34c401a813d066e35a40138d088003002405a801501222aa4095800f00022084001814f0e1602bc01e40038006000400480b5002a003c410800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38867 : (runProg 6 (evenMask 217) (s38867,get4 s38867 0) p38867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h80 h103 h104 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u62 := (R (R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124) u126 126)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 Z3169 62),Z7140,(R u1 Z3 1)⟩,⟨Z605,Z4831,Z605,Z605⟩,⟨Z1370,(R (R Z5450 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2180,Z6254,Z2180,Z2180⟩⟩,⟨⟨Z161,Z3428,(R (R Z7431 u16 16) u80 80),Z161⟩,⟨Z972,(R (R Z4988 u60 60) u124 124),Z972,Z972⟩,⟨(R u93 Z1489 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6446,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3645,Z7604,(R Z323 u39 39)⟩,⟨Z1099,(R (R Z5153 u56 56) u120 120),Z1099,Z1099⟩,⟨(R Z1655 u80 80),(R (R Z5799 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),Z6731,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z497,Z3873,Z497,Z497⟩,⟨Z1215,Z5297,Z1215,Z1215⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨(R (R Z2781 u120 120) u126 126),Z6877,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3264,(R (R Z7196 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z696,Z4862,Z696,Z696⟩,⟨Z1401,Z5493,Z1401,Z1401⟩,⟨Z2229,(R (R Z6304 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨Z188,Z3467,(R (R Z7451 u16 16) u80 80),Z188⟩,⟨Z997,(R (R Z5039 u60 60) u124 124),Z997,Z997⟩,⟨(R u29 Z1506 29),Z5654,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),Z6496,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z347,Z3758,Z7659,Z347⟩,⟨Z1132,(R (R Z5189 u56 56) u120 120),Z1132,Z1132⟩,⟨(R Z1762 u97 97),(R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2588 49),Z6755,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z513,Z4739,Z513,Z513⟩,⟨(R Z1249 u120 120),Z5328,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6120,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u103 Z2832 103),(R (R Z6937 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3321,(R (R Z7304 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z776,Z4906,Z776,Z776⟩,⟨Z1421,Z5525,Z1421,Z1421⟩,⟨(R (R u108 Z2289 108) u124 124),(R (R Z6342 u16 16) u80 80),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩⟩,⟨⟨Z262,Z3542,(R (R Z7484 u16 16) u80 80),Z262⟩,⟨Z1019,Z5077,Z1019,Z1019⟩,⟨(R u29 Z1564 29),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6554,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R u104 Z389 104),Z3799,Z7763,(R u104 Z389 104)⟩,⟨Z1152,(R (R Z5219 u60 60) u124 124),Z1152,Z1152⟩,⟨Z1821,Z5986,Z1821,Z1821⟩,⟨Z2638,(R (R Z6791 u16 16) u80 80),Z2638,Z2638⟩⟩,⟨⟨Z545,Z4769,Z545,Z545⟩,⟨Z1309,(R (R Z5369 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6165,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u62 Z2965 62),Z7033,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,(R (R Z7409 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z929,(R (R Z4948 u56 56) u120 120),Z929,Z929⟩,⟨Z1456,Z5566,Z1456,Z1456⟩,⟨(R u109 Z2317 109),Z6400,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z291,Z3595,Z7530,Z291⟩,⟨Z1035,Z5116,Z1035,Z1035⟩,⟨Z1606,Z5742,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z465,Z3841,Z7851,Z465⟩,⟨Z1193,Z5248,Z1193,Z1193⟩,⟨(R u104 Z1857 104),Z6030,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2681,Z6818,Z2681,Z2681⟩⟩,⟨⟨Z564,Z4801,Z564,Z564⟩,⟨Z1347,Z5420,Z1347,Z1347⟩,⟨Z2136,Z6200,Z2136,Z2136⟩,⟨Z3025,(R (R Z7079 u16 16) u80 80),Z3025,Z3025⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3211,Z7164,(R u1 Z9 1)⟩,⟨(R Z612 u80 80),Z4838,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1383,Z5457,Z1383,Z1383⟩,⟨Z2205,Z6270,Z2205,Z2205⟩⟩,⟨⟨Z165,Z3437,(R (R Z7435 u16 16) u80 80),Z165⟩,⟨(R Z984 u81 81),(R (R Z4999 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u93 Z1493 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6456,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z332,Z3665,Z7626,Z332⟩,⟨Z1108,Z5159,Z1108,Z1108⟩,⟨Z1712,(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6735,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z501,Z3877,Z501,Z501⟩,⟨(R Z1227 u56 56),(R (R Z5304 u60 60) u124 124),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z1948 u40 40),Z6088,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2785 u126 126),Z6881,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u62 Z3280 62),Z7210,(R u1 Z42 1)⟩,⟨(R Z721 u80 80),(R (R Z4872 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1407,(R (R Z5499 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2235,(R (R Z6312 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z192,Z3493,(R (R Z7457 u16 16) u80 80),Z192⟩,⟨Z1001,(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),Z1001,Z1001⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5660 u60 60) u124 124),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6512,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z359,Z3762,Z7686,Z359⟩,⟨Z1137,Z5195,Z1137,Z1137⟩,⟨(R (R Z1786 u33 33) u39 39),Z5960,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),Z6766,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z524,(R (R Z4748 u60 60) u124 124),Z524,Z524⟩,⟨(R Z1253 u120 120),(R (R Z5336 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6130,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u49 Z2895 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3327,Z7338,(R u1 Z89 1)⟩,⟨(R Z905 u17 17),Z4912,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1430,Z5531,Z1430,Z1430⟩,⟨(R (R u108 Z2293 108) u124 124),Z6350,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩⟩,⟨⟨Z270,Z3550,(R (R Z7488 u16 16) u80 80),Z270⟩,⟨Z1023,Z5091,Z1023,Z1023⟩,⟨(R u29 Z1568 29),(R (R Z5713 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6564,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩⟩,⟨⟨(R u104 Z398 104),Z3811,Z7786,(R u104 Z398 104)⟩,⟨Z1158,Z5225,Z1158,Z1158⟩,⟨(R u104 Z1845 104),Z5994,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2651 u56 56),Z6797,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z550,(R (R Z4780 u56 56) u120 120),Z550,Z550⟩,⟨Z1318,(R (R Z5378 u56 56) u120 120),Z1318,Z1318⟩,⟨(R u104 Z2074 104),(R (R Z6174 u16 16) u80 80),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7058,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,(R (R Z7413 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z933 u81 81),Z4957,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1465 u124 124),(R (R Z5574 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2321 109),Z6408,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z296,Z3615,Z7558,Z296⟩,⟨Z1039,Z5127,Z1039,Z1039⟩,⟨(R Z1629 u16 16),(R (R Z5751 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2523 49),Z6666,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z476,Z3848,Z476,Z476⟩,⟨Z1198,Z5259,Z1198,Z1198⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z6042 u16 16) u80 80),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u113 Z2713 113),Z6833,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z573,Z4806,Z573,Z573⟩,⟨Z1353,(R (R Z5428 u60 60) u124 124),Z1353,Z1353⟩,⟨(R Z2158 u44 44),Z6218,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3042,Z7094,Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3235 u61 61),Z7170,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4846 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1389,Z5463,Z1389,Z1389⟩,⟨(R u108 Z2217 108),Z6280,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨Z173,Z3455,(R (R Z7441 u16 16) u80 80),Z173⟩,⟨Z989,Z5011,Z989,Z989⟩,⟨(R u93 Z1497 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6472,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3703,Z7638,(R u103 Z336 103)⟩,⟨Z1118,Z5172,Z1118,Z1118⟩,⟨(R Z1737 u33 33),(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2574,Z6743,Z2574,Z2574⟩⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,⟨Z1232,Z5313,Z1232,Z1232⟩,⟨(R u104 Z1961 104),Z6096,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2805,(R (R Z6902 u16 16) u80 80),Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3313 u124 124) u126 126),(R (R Z7293 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),(R (R Z4886 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1411,Z5509,Z1411,Z1411⟩,⟨(R u108 Z2272 108),(R (R Z6328 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3500,(R (R Z7474 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1005,Z5061,Z1005,Z1005⟩,⟨(R u93 Z1531 93),Z5674,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6524,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3767,Z7700,(R (R Z377 u16 16) u40 40)⟩,⟨Z1143,Z5201,Z1143,Z1143⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z5970 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z535,Z4755,Z535,Z535⟩,⟨(R u93 Z1281 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6146,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u113 Z2933 113),Z6966,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3337,(R (R Z7398 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z920,Z4921,Z920,Z920⟩,⟨Z1441,(R (R Z5538 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u45 Z2303 45),Z6366,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z282,Z3575,Z7498,Z282⟩,⟨Z1027,(R (R Z5099 u60 60) u124 124),Z1027,Z1027⟩,⟨(R u93 Z1582 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6584,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3817,Z7794,(R u65 Z434 65)⟩,⟨Z1172,(R (R Z5232 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6012,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2664,Z6805,Z2664,Z2664⟩⟩,⟨⟨Z556,Z4785,Z556,Z556⟩,⟨Z1327,(R (R Z5399 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2107 u33 33),Z6184,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2997 u126 126),(R (R Z7069 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3395,(R (R Z7419 u16 16) u80 80),Z139⟩,⟨(R Z957 u17 17),Z4965,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1473 29),(R (R Z5583 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6416,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z300,Z3620,Z7572,Z300⟩,⟨(R u93 Z1070 93),Z5137,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1637,Z5773,Z1637,Z1637⟩,⟨(R u49 Z2527 49),Z6680,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z483,Z3853,Z483,Z483⟩,⟨Z1202,(R (R Z5265 u60 60) u124 124),Z1202,Z1202⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨Z2734,Z6847,Z2734,Z2734⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4814,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1357,Z5436,Z1357,Z1357⟩,⟨Z2170,Z6232,Z2170,Z2170⟩,⟨(R Z3047 u124 124),Z7112,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3259,(R (R Z7189 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z671,Z4852,Z671,Z671⟩,⟨Z1394,(R (R Z5478 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u108 Z2222 108),(R (R Z6296 u16 16) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨Z179,Z3462,(R (R Z7447 u16 16) u80 80),Z179⟩,⟨Z993,(R (R Z5025 u56 56) u120 120),Z993,Z993⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z6484,Z2382,Z2382⟩⟩,⟨⟨Z343,Z3719,Z7649,Z343⟩,⟨Z1122,(R (R Z5179 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1757,(R (R Z5859 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u49 Z2578 49),Z6747,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z509,Z3886,Z509,Z509⟩,⟨Z1239,(R (R Z5323 u56 56) u120 120),Z1239,Z1239⟩,⟨(R u104 Z1965 104),(R (R Z6110 u16 16) u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2828,(R (R Z6933 u16 16) u80 80),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,(R (R Z7297 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z771 u80 80),(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1415,(R (R Z5518 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u108 Z2279 108),(R (R Z6336 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,(R (R Z7478 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1009,(R (R Z5070 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u29 Z1554 29),Z5692,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),Z6536,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z382,Z3793,Z7740,Z382⟩,⟨Z1147,Z5208,Z1147,Z1147⟩,⟨(R u103 Z1809 103),Z5978,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z541,(R (R Z4764 u56 56) u120 120),Z541,Z541⟩,⟨(R u93 Z1293 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6156,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2946,Z6991,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3353,(R (R Z7402 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z924,(R (R Z4934 u60 60) u124 124),Z924,Z924⟩,⟨Z1447,(R (R Z5547 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u109 Z2313 109),Z6382,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z287,Z3589,Z7509,Z287⟩,⟨Z1031,Z5109,Z1031,Z1031⟩,⟨(R u93 Z1592 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z6592,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,Z7843,(R u65 Z447 65)⟩,⟨Z1181,(R (R Z5243 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u108 Z1853 108),Z6020,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2677 u120 120),Z6812,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z560,(R (R Z4795 u56 56) u120 120),Z560,Z560⟩,⟨Z1335,(R (R Z5414 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z6192,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3012,(R (R Z7073 u16 16) u80 80),Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z148,Z3417,(R (R Z7425 u16 16) u80 80),Z148⟩,⟨(R Z962 u17 17),(R (R Z4976 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1485 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6434,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z314,Z3639,Z7582,Z314⟩,⟨(R u93 Z1083 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1645,(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2531 49),Z6704,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z491,Z3857,Z491,Z491⟩,⟨Z1207,(R (R Z5282 u60 60) u124 124),Z1207,Z1207⟩,⟨(R u109 Z1905 109),Z6064,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2754 62),Z6854,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4822 u56 56) u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1363,Z5443,Z1363,Z1363⟩,⟨(R u108 Z2176 108),Z6244,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3051,Z7127,Z3051,Z3051⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 (R Z3181 u61 61) 62),Z7142,(R u1 Z4 1)⟩,⟨(R u108 Z606 108),(R (R Z4834 u56 56) u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1380,(R (R Z5451 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2182,Z6256,Z2182,Z2182⟩⟩,⟨⟨Z162,Z3430,(R (R Z7432 u16 16) u80 80),Z162⟩,⟨Z979,Z4991,Z979,Z979⟩,⟨(R u93 Z1490 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6450,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z328,Z3647,Z7622,Z328⟩,⟨Z1102,(R (R Z5154 u60 60) u124 124),Z1102,Z1102⟩,⟨(R Z1656 u80 80),Z5801,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2552 113),Z6732,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z498,Z3874,Z498,Z498⟩,⟨Z1218,(R (R Z5299 u56 56) u120 120),Z1218,Z1218⟩,⟨Z1943,Z6082,Z1943,Z1943⟩,⟨(R (R Z2782 u120 120) u126 126),Z6878,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 Z3267 62),(R (R Z7197 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z718 u80 80),(R (R Z4864 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1403,(R (R Z5495 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2230,(R (R Z6306 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨Z189,Z3488,(R (R Z7452 u16 16) u80 80),Z189⟩,⟨Z998,Z5041,Z998,Z998⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5656,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2395 45),Z6498,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z353,Z3759,Z7679,Z353⟩,⟨Z1133,(R (R Z5191 u60 60) u124 124),Z1133,Z1133⟩,⟨(R Z1763 u97 97),Z5954,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2589 49),Z6759,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z518,Z4740,Z518,Z518⟩,⟨(R Z1250 u120 120),Z5329,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6122,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u103 Z2833 103),(R (R Z6940 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3323,(R (R Z7305 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z883,Z4909,Z883,Z883⟩,⟨Z1424,Z5526,Z1424,Z1424⟩,⟨(R u108 Z2290 108),(R (R Z6344 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z263,Z3545,(R (R Z7485 u16 16) u80 80),Z263⟩,⟨Z1020,(R (R Z5084 u56 56) u120 120),Z1020,Z1020⟩,⟨(R u29 Z1565 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6556,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z391,Z3800,Z7765,Z391⟩,⟨Z1154,Z5221,Z1154,Z1154⟩,⟨Z1822,Z5988,Z1822,Z1822⟩,⟨Z2644,(R (R Z6792 u16 16) u80 80),Z2644,Z2644⟩⟩,⟨⟨Z546,Z4770,Z546,Z546⟩,⟨Z1310,(R (R Z5370 u60 60) u124 124),Z1310,Z1310⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6168,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R Z2970 u60 60),Z7034,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3373,(R (R Z7410 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z930 u81 81),(R (R Z4949 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1462 u124 124),(R (R Z5568 u56 56) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2318 109),Z6402,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z292,Z3596,Z7534,Z292⟩,⟨Z1036,Z5117,Z1036,Z1036⟩,⟨Z1624,(R (R Z5743 u56 56) u120 120),Z1624,Z1624⟩,⟨(R u113 Z2515 113),Z6660,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z471,Z3842,Z471,Z471⟩,⟨Z1195,(R (R Z5254 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u108 Z1858 108),Z6034,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2682 49),Z6823,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z565,Z4802,Z565,Z565⟩,⟨Z1348,Z5422,Z1348,Z1348⟩,⟨Z2153,Z6210,Z2153,Z2153⟩,⟨Z3037,(R (R Z7080 u16 16) u80 80),Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3216,Z7166,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z618,Z4839,Z618,Z618⟩,⟨Z1384,Z5458,Z1384,Z1384⟩,⟨Z2209,Z6272,Z2209,Z2209⟩⟩,⟨⟨Z166,Z3451,(R (R Z7438 u16 16) u80 80),Z166⟩,⟨(R Z985 u81 81),Z5005,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u93 Z1494 93),Z5616,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6458,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u103 Z333 103),Z3672,Z7629,(R u103 Z333 103)⟩,⟨Z1111,(R (R Z5161 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1723,(R (R Z5813 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z6736,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z502,Z3878,Z502,Z502⟩,⟨Z1228,(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z1228,Z1228⟩,⟨(R u104 Z1951 104),Z6090,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6882,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3300,Z7235,(R u1 Z43 1)⟩,⟨Z722,(R (R Z4873 u60 60) u124 124),Z722,Z722⟩,⟨Z1408,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z1408,Z1408⟩,⟨Z2241,(R (R Z6314 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨Z193,Z3495,(R (R Z7458 u16 16) u80 80),Z193⟩,⟨Z1002,(R (R Z5053 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u93 Z1527 93),Z5662,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),Z6516,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z365,Z3763,Z7687,Z365⟩,⟨Z1139,Z5196,Z1139,Z1139⟩,⟨(R (R Z1787 u33 33) u39 39),Z5962,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2603 113),Z6770,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z525,Z4750,Z525,Z525⟩,⟨Z1254,(R (R Z5337 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6132,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2916 u61 61),(R (R Z6945 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3328,Z7342,(R u1 Z90 1)⟩,⟨(R Z906 u17 17),(R (R Z4917 u56 56) u120 120),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1437 u60 60),Z5533,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R u108 Z2294 108) u124 124),Z6354,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩⟩,⟨⟨Z275,Z3555,Z7489,Z275⟩,⟨Z1024,Z5093,Z1024,Z1024⟩,⟨(R u29 Z1569 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6568,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩⟩,⟨⟨(R Z400 u80 80),Z3813,Z7788,(R Z400 u80 80)⟩,⟨Z1160,Z5226,Z1160,Z1160⟩,⟨(R u108 Z1846 108),Z5996,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2652 u60 60),Z6800,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z551,(R (R Z4781 u60 60) u124 124),Z551,Z551⟩,⟨Z1321,(R (R Z5379 u60 60) u124 124),Z1321,Z1321⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z6176 u16 16) u80 80),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7059,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3384,(R (R Z7414 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z934 u81 81),Z4959,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1468 29),Z5576,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6410,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z297,Z3616,Z7560,Z297⟩,⟨Z1040,Z5131,Z1040,Z1040⟩,⟨(R Z1630 u16 16),(R (R Z5757 u56 56) u120 120),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2524 49),Z6668,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z477,Z3849,Z477,Z477⟩,⟨Z1199,Z5261,Z1199,Z1199⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6046,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u113 Z2714 113),Z6834,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z579,(R (R Z4809 u56 56) u120 120),Z579,Z579⟩,⟨Z1354,Z5430,Z1354,Z1354⟩,⟨(R Z2159 u44 44),Z6224,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3043,Z7095,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3242,Z7171,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4848,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1390,(R (R Z5469 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u108 Z2218 108),Z6284,(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨Z174,Z3456,(R (R Z7442 u16 16) u80 80),Z174⟩,⟨Z990,Z5014,Z990,Z990⟩,⟨(R u93 Z1498 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z6476,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z340,Z3708,Z7640,Z340⟩,⟨Z1119,(R (R Z5174 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1749,(R (R Z5849 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2575,Z6744,Z2575,Z2575⟩⟩,⟨⟨Z506,Z3882,Z506,Z506⟩,⟨Z1233,Z5316,Z1233,Z1233⟩,⟨(R u104 Z1962 104),Z6102,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2809 u56 56),Z6907,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3314 u120 120) u126 126),(R (R Z7294 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z747 u16 16),Z4888,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1412,Z5510,Z1412,Z1412⟩,⟨(R u108 Z2273 108),(R (R Z6330 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3501,(R (R Z7475 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1006,Z5062,Z1006,Z1006⟩,⟨(R u93 Z1532 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z6528,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3769,Z7702,(R (R Z378 u16 16) u40 40)⟩,⟨Z1144,(R (R Z5204 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u103 Z1796 103),(R (R Z5972 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2613 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z536,Z4756,Z536,Z536⟩,⟨(R u93 Z1286 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),Z6148,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2934 113),Z6970,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3339,(R (R Z7399 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z921,Z4923,Z921,Z921⟩,⟨Z1442,(R (R Z5539 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u45 Z2305 45),Z6368,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z283,Z3581,Z7500,Z283⟩,⟨Z1028,Z5101,Z1028,Z1028⟩,⟨(R u93 Z1583 93),Z5724,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2495 49),Z6586,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3818,Z7795,(R u65 Z440 65)⟩,⟨Z1175,Z5234,Z1175,Z1175⟩,⟨(R u104 Z1850 104),Z6014,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2670,Z6806,Z2670,Z2670⟩⟩,⟨⟨Z557,Z4787,Z557,Z557⟩,⟨Z1328,(R (R Z5400 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6186,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7070 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3397,(R (R Z7421 u16 16) u80 80),Z141⟩,⟨(R Z958 u17 17),Z4966,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u29 Z1474 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6426,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z302,Z3632,Z7573,Z302⟩,⟨(R u93 Z1076 93),Z5141,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1639,(R (R Z5775 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u49 Z2528 49),Z6692,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,⟨Z1203,Z5267,Z1203,Z1203⟩,⟨(R u45 Z1879 45),Z6058,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u62 Z2742 62),Z6851,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4815,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1358,(R (R Z5439 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2171,(R (R Z6234 u16 16) u80 80),Z2171,Z2171⟩,⟨(R Z3048 u124 124),Z7113,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3260,(R (R Z7191 u16 16) u80 80),Z35⟩,⟨(R Z693 u16 16),(R (R Z4855 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1395,Z5488,Z1395,Z1395⟩,⟨(R u108 Z2223 108),(R (R Z6298 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z181,Z3463,(R (R Z7448 u16 16) u80 80),Z181⟩,⟨Z994,(R (R Z5026 u60 60) u124 124),Z994,Z994⟩,⟨(R u29 Z1503 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),Z6488,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u103 Z344 103),Z3722,Z7651,(R u103 Z344 103)⟩,⟨Z1124,(R (R Z5180 u60 60) u124 124),Z1124,Z1124⟩,⟨(R Z1759 u97 97),(R (R Z5861 u60 60) u124 124),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2579 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z510,Z4733,Z510,Z510⟩,⟨Z1241,(R (R Z5324 u60 60) u124 124),Z1241,Z1241⟩,⟨(R u104 Z1966 104),(R (R Z6112 u16 16) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u103 Z2829 103),(R (R Z6934 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3318,(R (R Z7298 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z772 u80 80),(R (R Z4900 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1416,Z5520,Z1416,Z1416⟩,⟨(R u108 Z2281 108),(R (R Z6338 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z244,Z3527,(R (R Z7480 u16 16) u80 80),Z244⟩,⟨Z1016,Z5072,Z1016,Z1016⟩,⟨(R u29 Z1555 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6546,Z2435,Z2435⟩⟩,⟨⟨(R u104 Z383 104),Z3794,Z7758,(R u104 Z383 104)⟩,⟨Z1148,Z5211,Z1148,Z1148⟩,⟨(R u103 Z1810 103),Z5980,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2617 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z542,(R (R Z4765 u60 60) u124 124),Z542,Z542⟩,⟨(R u93 Z1299 93),Z5362,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6158,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u62 Z2952 62),Z7004,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3355,(R (R Z7405 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z925,Z4936,Z925,Z925⟩,⟨Z1450,Z5552,Z1450,Z1450⟩,⟨(R u109 Z2314 109),Z6386,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z288,Z3591,Z7511,Z288⟩,⟨Z1032,(R (R Z5111 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u93 Z1593 93),Z5737,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z6596,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z455,Z3824,Z7845,Z455⟩,⟨Z1186,(R (R Z5244 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1854,Z6024,Z1854,Z1854⟩,⟨(R Z2678 u124 124),Z6813,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z561,(R (R Z4796 u60 60) u124 124),Z561,Z561⟩,⟨Z1341,(R (R Z5416 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z6194,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3016,(R (R Z7076 u16 16) u80 80),Z3016,Z3016⟩⟩⟩,⟨⟨⟨Z158,Z3422,(R (R Z7428 u16 16) u80 80),Z158⟩,⟨Z967,Z4978,Z967,Z967⟩,⟨(R u93 Z1486 93),Z5597,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6436,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z317,Z3641,Z7583,Z317⟩,⟨(R Z1091 u81 81),Z5147,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1650,(R (R Z5785 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u49 Z2532 49),Z6708,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z492,Z3861,Z492,Z492⟩,⟨Z1209,Z5284,Z1209,Z1209⟩,⟨(R u109 Z1906 109),Z6066,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2757 u56 56),Z6855,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z599,(R (R Z4823 u60 60) u124 124),Z599,Z599⟩,⟨Z1364,Z5444,Z1364,Z1364⟩,⟨(R u108 Z2177 108),Z6246,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7132,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u62 (R Z3182 u61 61) 62),Z7143,(R u1 Z5 1)⟩,⟨(R u108 Z607 108),(R (R Z4835 u60 60) u124 124),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1381,Z5453,Z1381,Z1381⟩,⟨Z2187,Z6258,Z2187,Z2187⟩⟩,⟨⟨Z163,Z3434,(R (R Z7433 u16 16) u80 80),Z163⟩,⟨Z981,Z4995,Z981,Z981⟩,⟨(R u93 Z1491 93),Z5607,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6452,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3649,Z7623,(R u103 Z330 103)⟩,⟨Z1105,Z5156,Z1105,Z1105⟩,⟨(R Z1657 u80 80),(R (R Z5804 u60 60) u124 124),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2553 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z499,Z3875,Z499,Z499⟩,⟨(R Z1223 u56 56),(R (R Z5300 u60 60) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1944,Z6084,Z1944,Z1944⟩,⟨(R Z2783 u120 120),Z6879,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u62 Z3268 62),(R (R Z7200 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z719 u80 80),Z4867,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1404,(R (R Z5496 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2231,(R (R Z6308 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨Z190,Z3489,(R (R Z7455 u16 16) u80 80),Z190⟩,⟨Z999,(R (R Z5043 u56 56) u120 120),Z999,Z999⟩,⟨(R u29 Z1508 29),Z5657,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),Z6500,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z354,Z3760,Z7681,Z354⟩,⟨Z1134,Z5193,Z1134,Z1134⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6760,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z519,Z4744,Z519,Z519⟩,⟨(R Z1251 u120 120),Z5330,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6124,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z2835 u120 120),(R (R Z6941 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨Z87,Z3324,(R (R Z7306 u16 16) u80 80),Z87⟩,⟨Z894,Z4910,Z894,Z894⟩,⟨Z1425,(R (R Z5528 u56 56) u120 120),Z1425,Z1425⟩,⟨(R (R u108 Z2291 108) u124 124),(R (R Z6346 u16 16) u80 80),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩⟩,⟨⟨Z267,Z3546,(R (R Z7486 u16 16) u80 80),Z267⟩,⟨Z1021,(R (R Z5085 u60 60) u124 124),Z1021,Z1021⟩,⟨(R u29 Z1566 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z6558,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R u104 Z392 104),Z3808,Z7767,(R u104 Z392 104)⟩,⟨Z1155,Z5222,Z1155,Z1155⟩,⟨Z1828,Z5990,Z1828,Z1828⟩,⟨(R (R Z2649 u56 56) u60 60),Z6793,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z547,Z4771,Z547,Z547⟩,⟨Z1311,Z5375,Z1311,Z1311⟩,⟨(R u104 Z2067 104),Z6170,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2982,(R (R Z7038 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3375,(R (R Z7411 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z931 u81 81),Z4953,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1463 u124 124),(R (R Z5569 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2319 109),Z6404,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z293,Z3613,Z7536,Z293⟩,⟨Z1037,(R (R Z5124 u60 60) u124 124),Z1037,Z1037⟩,⟨(R Z1627 u16 16),(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6662,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z472,Z3843,Z472,Z472⟩,⟨Z1196,(R (R Z5255 u60 60) u124 124),Z1196,Z1196⟩,⟨(R u108 Z1859 108),Z6036,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2705 u61 61),Z6826,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z567,Z4803,Z567,Z567⟩,⟨Z1349,Z5424,Z1349,Z1349⟩,⟨Z2156,Z6212,Z2156,Z2156⟩,⟨Z3038,(R (R Z7081 u16 16) u80 80),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3232 u61 61),Z7167,(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4842,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1385,(R (R Z5460 u56 56) u120 120),Z1385,Z1385⟩,⟨(R Z2212 u44 44),Z6276,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z167,Z3452,(R (R Z7439 u16 16) u80 80),Z167⟩,⟨(R Z986 u81 81),(R (R Z5008 u56 56) u120 120),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u93 Z1495 93),Z5618,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6460,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z334,Z3675,Z7631,Z334⟩,⟨Z1114,(R (R Z5162 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1735 u33 33),(R (R Z5815 u60 60) u124 124),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2557 113),Z6739,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z503,Z3879,Z503,Z503⟩,⟨Z1229,(R (R Z5309 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u104 Z1954 104),Z6092,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2787,Z6883,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3311 u120 120) u124 124) u126 126),Z7237,(R u1 Z44 1)⟩,⟨Z724,Z4875,Z724,Z724⟩,⟨Z1409,(R (R Z5505 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u108 Z2269 108),(R (R Z6316 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z194,Z3496,(R (R Z7459 u16 16) u80 80),Z194⟩,⟨Z1003,(R (R Z5055 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u93 Z1528 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),Z6518,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3764,Z7692,(R Z374 u16 16)⟩,⟨Z1140,Z5197,Z1140,Z1140⟩,⟨(R (R Z1788 u33 33) u39 39),Z5964,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2604 113),Z6775,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z531,Z4752,Z531,Z531⟩,⟨(R u29 Z1255 29),Z5339,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6134,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u113 Z2921 113),Z6954,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3331,Z7369,(R u1 Z91 1)⟩,⟨(R Z907 u17 17),(R (R Z4918 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1438 u60 60),Z5535,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2297 45),Z6358,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z276,Z3566,Z7490,Z276⟩,⟨Z1025,Z5096,Z1025,Z1025⟩,⟨(R u93 Z1580 93),Z5718,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 Z2475 104),Z6578,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z406,Z3814,Z7790,Z406⟩,⟨Z1165,Z5228,Z1165,Z1165⟩,⟨Z1847,Z6006,Z1847,Z1847⟩,⟨(R (R Z2653 u56 56) u60 60),Z6802,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z554,Z4783,Z554,Z554⟩,⟨Z1322,Z5381,Z1322,Z1322⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R (R Z2995 u124 124) u126 126),Z7067,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,(R (R Z7417 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z936,(R (R Z4962 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1469 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6412,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z298,Z3618,Z7563,Z298⟩,⟨Z1041,Z5132,Z1041,Z1041⟩,⟨(R Z1631 u16 16),(R (R Z5758 u60 60) u124 124),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2525 49),Z6672,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z478,Z3850,Z478,Z478⟩,⟨Z1200,Z5262,Z1200,Z1200⟩,⟨(R u104 Z1863 104),Z6050,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2720 113),Z6836,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4810 u60 60) u124 124),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1355,Z5432,Z1355,Z1355⟩,⟨(R u108 Z2164 108),Z6226,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3044,Z7101,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3255,Z7172,(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4849,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1391,Z5475,Z1391,Z1391⟩,⟨(R u108 Z2219 108),Z6288,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z175,Z3458,(R (R Z7443 u16 16) u80 80),Z175⟩,⟨Z991,(R (R Z5017 u56 56) u120 120),Z991,Z991⟩,⟨(R u93 Z1499 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6478,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3710,Z7642,(R u103 Z341 103)⟩,⟨Z1120,(R (R Z5175 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1755,(R (R Z5851 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6745,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z507,Z3883,Z507,Z507⟩,⟨Z1235,Z5317,Z1235,Z1235⟩,⟨(R u104 Z1963 104),Z6106,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6917 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3315 u120 120) u124 124),(R (R Z7295 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z748 u16 16),(R (R Z4891 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1413,Z5512,Z1413,Z1413⟩,⟨(R u108 Z2275 108),(R (R Z6332 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3503,(R (R Z7476 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1007,Z5066,Z1007,Z1007⟩,⟨(R u93 Z1534 93),Z5687,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6532,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3771,Z7722,(R (R Z379 u16 16) u40 40)⟩,⟨Z1145,(R (R Z5205 u60 60) u124 124),Z1145,Z1145⟩,⟨(R u103 Z1798 103),Z5974,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z537,Z4757,Z537,Z537⟩,⟨(R u93 Z1287 93),Z5352,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),Z6152,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2939 113),Z6977,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,(R (R Z7400 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z922,Z4924,Z922,Z922⟩,⟨Z1444,Z5541,Z1444,Z1444⟩,⟨(R u45 Z2306 45),Z6378,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z284,Z3582,Z7501,Z284⟩,⟨Z1029,Z5103,Z1029,Z1029⟩,⟨(R u93 Z1590 93),Z5732,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6588,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3820,Z7796,(R u65 Z441 65)⟩,⟨Z1179,Z5236,Z1179,Z1179⟩,⟨(R u104 Z1851 104),Z6016,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6807,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z558,Z4788,Z558,Z558⟩,⟨Z1329,(R (R Z5405 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z6188,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R (R Z7071 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z146,Z3399,(R (R Z7422 u16 16) u80 80),Z146⟩,⟨(R Z959 u17 17),Z4972,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5592,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2328 109),Z6428,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z303,Z3633,Z7575,Z303⟩,⟨(R u93 Z1077 93),Z5142,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1641,(R (R Z5779 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u49 Z2529 49),Z6696,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z488,Z3855,Z488,Z488⟩,⟨Z1204,Z5278,Z1204,Z1204⟩,⟨(R (R Z1894 u33 33) u39 39),Z6060,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2744,Z6852,Z2744,Z2744⟩⟩,⟨⟨Z593,Z4816,Z593,Z593⟩,⟨Z1359,(R (R Z5440 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u108 Z2173 108),(R (R Z6236 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3049 u124 124),Z7117,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3261,(R (R Z7192 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z694 u16 16),(R (R Z4856 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1396,(R (R Z5490 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u108 Z2224 108),(R (R Z6300 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z184,Z3464,(R (R Z7449 u16 16) u80 80),Z184⟩,⟨Z995,Z5028,Z995,Z995⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5651 u60 60) u124 124),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2385 45),Z6490,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3735,Z7655,(R u103 Z345 103)⟩,⟨Z1127,Z5182,Z1127,Z1127⟩,⟨(R Z1760 u97 97),(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2586 49),Z6750,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z511,Z4736,Z511,Z511⟩,⟨Z1244,Z5326,Z1244,Z1244⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R u103 Z2830 103),(R (R Z6935 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3319,(R (R Z7301 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z773 u80 80),(R (R Z4902 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1418,Z5521,Z1418,Z1418⟩,⟨(R u108 Z2283 108),(R (R Z6340 u16 16) u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z247,Z3531,(R (R Z7481 u16 16) u80 80),Z247⟩,⟨Z1017,Z5073,Z1017,Z1017⟩,⟨(R u29 Z1556 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2456 u40 40) u44 44),Z6548,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩⟩,⟨⟨Z385,Z3795,Z7760,Z385⟩,⟨Z1149,Z5216,Z1149,Z1149⟩,⟨(R Z1815 u97 97),Z5982,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2626,(R (R Z6788 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z543,Z4767,Z543,Z543⟩,⟨(R Z1304 u81 81),Z5364,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6160,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u62 Z2953 62),Z7022,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,(R (R Z7406 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z926,Z4938,Z926,Z926⟩,⟨Z1451,(R (R Z5555 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6390,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z289,Z3593,Z7516,Z289⟩,⟨Z1033,(R (R Z5112 u60 60) u124 124),Z1033,Z1033⟩,⟨(R u93 Z1594 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z6600,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z459,Z3825,Z7847,Z459⟩,⟨Z1187,Z5246,Z1187,Z1187⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6026,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6815,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z562,Z4799,Z562,Z562⟩,⟨Z1344,Z5418,Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6196,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,(R (R Z7077 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z159,Z3424,(R (R Z7429 u16 16) u80 80),Z159⟩,⟨Z969,Z4980,Z969,Z969⟩,⟨(R u93 Z1487 93),Z5599,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6440,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z321,Z3642,Z7587,Z321⟩,⟨Z1095,Z5148,Z1095,Z1095⟩,⟨(R Z1653 u80 80),(R (R Z5787 u60 60) u124 124),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,⟨Z1212,(R (R Z5294 u56 56) u120 120),Z1212,Z1212⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6068,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2770,Z6873,Z2770,Z2770⟩⟩,⟨⟨(R u108 Z600 108),Z4825,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1368,Z5447,Z1368,Z1368⟩,⟨(R u108 Z2178 108),Z6248,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7134,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u62 (R Z3183 u61 61) 62),Z7144,(R u1 Z8 1)⟩,⟨(R u108 Z611 108),Z4837,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1382,Z5455,Z1382,Z1382⟩,⟨Z2189,Z6260,Z2189,Z2189⟩⟩,⟨⟨Z164,Z3436,(R (R Z7434 u16 16) u80 80),Z164⟩,⟨(R Z983 u81 81),(R (R Z4998 u56 56) u120 120),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u93 Z1492 93),Z5610,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6454,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z331,Z3651,Z7624,Z331⟩,⟨Z1107,Z5158,Z1107,Z1107⟩,⟨(R Z1658 u80 80),Z5806,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2554 113),Z6734,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z500,Z3876,Z500,Z500⟩,⟨(R Z1224 u56 56),Z5302,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z1946 u40 40),Z6086,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6880,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3274,(R (R Z7201 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z720 u80 80),Z4869,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1406,Z5498,Z1406,Z1406⟩,⟨Z2232,(R (R Z6310 u16 16) u80 80),Z2232,Z2232⟩⟩,⟨⟨Z191,Z3491,(R (R Z7456 u16 16) u80 80),Z191⟩,⟨Z1000,(R (R Z5044 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5659 u56 56) u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2409 109),Z6510,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z356,Z3761,Z7684,Z356⟩,⟨Z1135,Z5194,Z1135,Z1135⟩,⟨Z1774,Z5958,Z1774,Z1774⟩,⟨(R u49 Z2591 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z522,(R (R Z4747 u56 56) u120 120),Z522,Z522⟩,⟨(R Z1252 u120 120),Z5333,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6128,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2893,(R (R Z6943 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z88,Z3326,Z7323,Z88⟩,⟨(R Z904 u17 17),Z4911,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1427,(R (R Z5529 u60 60) u124 124),Z1427,Z1427⟩,⟨(R (R u108 Z2292 108) u124 124),(R (R Z6348 u16 16) u80 80),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩⟩,⟨⟨Z268,Z3547,(R (R Z7487 u16 16) u80 80),Z268⟩,⟨Z1022,Z5088,Z1022,Z1022⟩,⟨(R u29 Z1567 29),Z5708,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z6560,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R u104 Z395 104),Z3810,Z7768,(R u104 Z395 104)⟩,⟨Z1157,Z5224,Z1157,Z1157⟩,⟨Z1834,Z5992,Z1834,Z1834⟩,⟨(R (R Z2650 u56 56) u60 60),Z6795,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z548,Z4773,Z548,Z548⟩,⟨Z1315,Z5376,Z1315,Z1315⟩,⟨(R u104 Z2069 104),Z6172,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2992,(R (R Z7053 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3378,(R (R Z7412 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z932 u81 81),Z4955,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1464 u124 124),Z5571,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2320 109),Z6406,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z295,Z3614,Z7538,Z295⟩,⟨Z1038,Z5126,Z1038,Z1038⟩,⟨Z1628,(R (R Z5749 u56 56) u120 120),Z1628,Z1628⟩,⟨Z2522,Z6664,Z2522,Z2522⟩⟩,⟨⟨Z475,Z3847,Z475,Z475⟩,⟨Z1197,Z5257,Z1197,Z1197⟩,⟨Z1860,Z6038,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z6828,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z568,Z4804,Z568,Z568⟩,⟨Z1350,(R (R Z5427 u56 56) u120 120),Z1350,Z1350⟩,⟨(R Z2157 u44 44),Z6216,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3041,Z7090,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3234 u61 61),Z7169,(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4845 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1388,(R (R Z5461 u60 60) u124 124),Z1388,Z1388⟩,⟨(R Z2214 u44 44),Z6278,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨Z172,Z3454,(R (R Z7440 u16 16) u80 80),Z172⟩,⟨(R Z988 u81 81),(R (R Z5009 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1496 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6470,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3677,Z7637,(R u103 Z335 103)⟩,⟨Z1117,Z5164,Z1117,Z1117⟩,⟨(R Z1736 u33 33),Z5842,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2558 113),Z6742,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z504,Z3880,Z504,Z504⟩,⟨Z1230,(R (R Z5311 u60 60) u124 124),Z1230,Z1230⟩,⟨Z1957,Z6094,Z1957,Z1957⟩,⟨Z2802,(R (R Z6886 u16 16) u80 80),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3312 u120 120) u124 124) u126 126),Z7260,(R u1 Z45 1)⟩,⟨(R Z745 u16 16),(R (R Z4885 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1410,(R (R Z5507 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u108 Z2270 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3498,(R (R Z7460 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1004,Z5058,Z1004,Z1004⟩,⟨(R u93 Z1529 93),Z5673,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6520,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3765,Z7694,(R (R Z375 u16 16) u40 40)⟩,⟨Z1142,Z5198,Z1142,Z1142⟩,⟨(R Z1789 u33 33),Z5968,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2605 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z534,Z4753,Z534,Z534⟩,⟨(R Z1278 u17 17),Z5342,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6136,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u113 Z2927 113),Z6958,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3333,Z7394,(R u1 Z92 1)⟩,⟨(R Z908 u17 17),Z4920,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1440,Z5536,Z1440,Z1440⟩,⟨(R u45 Z2302 45),Z6362,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z281,Z3572,Z7495,Z281⟩,⟨Z1026,(R (R Z5098 u56 56) u120 120),Z1026,Z1026⟩,⟨(R u93 Z1581 93),Z5719,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6580,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩⟩,⟨⟨(R u1 Z408 1),Z3816,Z7793,(R u1 Z408 1)⟩,⟨Z1167,(R (R Z5231 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1848,Z6008,Z1848,Z1848⟩,⟨(R (R Z2654 u56 56) u60 60),Z6803,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z555,Z4784,Z555,Z555⟩,⟨Z1323,(R (R Z5386 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z6182,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2996 u124 124),(R (R Z7068 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3393,(R (R Z7418 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z941,(R (R Z4963 u60 60) u124 124),Z941,Z941⟩,⟨(R u29 Z1470 29),(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6414,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z299,Z3619,Z7567,Z299⟩,⟨(R u29 Z1044 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1632 u16 16),(R (R Z5770 u56 56) u120 120),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2526 49),Z6676,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z480,Z3852,Z480,Z480⟩,⟨Z1201,(R (R Z5264 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u108 Z1864 108),Z6052,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2731,Z6838,Z2731,Z2731⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4812,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1356,Z5434,Z1356,Z1356⟩,⟨(R u108 Z2166 108),Z6228,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3046 u124 124),Z7106,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3258,(R (R Z7173 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4850,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1392,(R (R Z5477 u56 56) u120 120),Z1392,Z1392⟩,⟨(R u108 Z2220 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z178,Z3460,(R (R Z7444 u16 16) u80 80),Z178⟩,⟨Z992,(R (R Z5018 u60 60) u124 124),Z992,Z992⟩,⟨(R u29 Z1501 29),Z5642,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u126 126),Z6480,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u103 Z342 103),Z3716,Z7647,(R u103 Z342 103)⟩,⟨Z1121,Z5177,Z1121,Z1121⟩,⟨Z1756,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2577 49),Z6746,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z508,Z3885,Z508,Z508⟩,⟨Z1238,Z5318,Z1238,Z1238⟩,⟨(R u104 Z1964 104),Z6108,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u103 Z2827 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7296 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z767,(R (R Z4895 u60 60) u124 124),Z767,Z767⟩,⟨Z1414,(R (R Z5517 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u108 Z2277 108),(R (R Z6334 u16 16) u80 80),(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R (R Z7477 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1008,(R (R Z5069 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1553,(R (R Z5690 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6534,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z380,Z3774,Z7724,Z380⟩,⟨Z1146,Z5207,Z1146,Z1146⟩,⟨(R u103 Z1808 103),Z5976,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z539,Z4761,Z539,Z539⟩,⟨(R u93 Z1292 93),Z5353,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z6154,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2942,Z6981,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3352,(R (R Z7401 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z923,Z4926,Z923,Z923⟩,⟨Z1445,Z5542,Z1445,Z1445⟩,⟨(R (R u45 Z2312 45) u61 61),Z6381,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z285,Z3585,Z7506,Z285⟩,⟨Z1030,Z5104,Z1030,Z1030⟩,⟨(R u93 Z1591 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6590,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3821,Z7840,(R u65 Z446 65)⟩,⟨Z1180,Z5238,Z1180,Z1180⟩,⟨(R u108 Z1852 108),Z6018,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6809,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z559,Z4789,Z559,Z559⟩,⟨Z1330,(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z6190,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3011,(R (R Z7072 u16 16) u80 80),Z3011,Z3011⟩⟩⟩,⟨⟨⟨Z147,Z3413,(R (R Z7424 u16 16) u80 80),Z147⟩,⟨(R Z960 u17 17),(R (R Z4975 u56 56) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1484 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6432,Z2329,Z2329⟩⟩,⟨⟨Z308,Z3635,Z7577,Z308⟩,⟨(R u93 Z1082 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1643,(R (R Z5780 u60 60) u124 124),Z1643,Z1643⟩,⟨(R u49 Z2530 49),Z6700,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z489,Z3856,Z489,Z489⟩,⟨Z1206,(R (R Z5281 u56 56) u120 120),Z1206,Z1206⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6062,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u62 Z2751 62),Z6853,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z594,Z4819,Z594,Z594⟩,⟨Z1360,Z5442,Z1360,Z1360⟩,⟨(R u108 Z2175 108),Z6238,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3050 u124 124),Z7123,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3263,(R (R Z7193 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z695 u16 16),Z4858,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1400,(R (R Z5491 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u108 Z2225 108),(R (R Z6302 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z187,Z3465,(R (R Z7450 u16 16) u80 80),Z187⟩,⟨Z996,(R (R Z5038 u56 56) u120 120),Z996,Z996⟩,⟨(R u29 Z1505 29),Z5653,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6494,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u103 Z346 103),Z3756,Z7657,(R u103 Z346 103)⟩,⟨Z1128,(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z1128,Z1128⟩,⟨(R Z1761 u97 97),(R (R Z5865 u56 56) u120 120),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2587 49),Z6751,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z512,Z4738,Z512,Z512⟩,⟨Z1248,Z5327,Z1248,Z1248⟩,⟨Z1975,Z6118,Z1975,Z1975⟩,⟨Z2831,(R (R Z6936 u16 16) u80 80),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3320,(R (R Z7302 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z774 u80 80),Z4904,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1419,Z5522,Z1419,Z1419⟩,⟨(R u108 Z2286 108),(R (R Z6341 u16 16) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z261,Z3540,(R (R Z7482 u16 16) u80 80),Z261⟩,⟨Z1018,Z5076,Z1018,Z1018⟩,⟨(R u29 Z1557 29),Z5697,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6552,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R u104 Z386 104),Z3797,Z7762,(R u104 Z386 104)⟩,⟨Z1151,(R (R Z5218 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1818,Z5984,Z1818,Z1818⟩,⟨Z2628,(R (R Z6790 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z544,Z4768,Z544,Z544⟩,⟨Z1307,Z5366,Z1307,Z1307⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6164,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u62 Z2964 62),Z7031,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,(R (R Z7408 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z927,Z4942,Z927,Z927⟩,⟨Z1453,(R (R Z5556 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2316 109),Z6394,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z290,Z3594,Z7517,Z290⟩,⟨Z1034,Z5114,Z1034,Z1034⟩,⟨(R u93 Z1595 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),Z6656,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z460,Z3830,Z7850,Z460⟩,⟨Z1190,Z5247,Z1190,Z1190⟩,⟨(R u104 Z1856 104),Z6028,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6817,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z563,Z4800,Z563,Z563⟩,⟨Z1345,Z5419,Z1345,Z1345⟩,⟨(R Z2133 u97 97),Z6198,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3023 u60 60),(R (R Z7078 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z160,Z3427,(R (R Z7430 u16 16) u80 80),Z160⟩,⟨Z970,Z4981,Z970,Z970⟩,⟨(R u93 Z1488 93),Z5602,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6444,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3644,Z7596,(R Z322 u39 39)⟩,⟨Z1098,Z5150,Z1098,Z1098⟩,⟨Z1654,(R (R Z5798 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u113 Z2550 113),Z6726,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,⟨Z1213,(R (R Z5295 u60 60) u124 124),Z1213,Z1213⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6078,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2779,Z6875,Z2779,Z2779⟩⟩,⟨⟨(R u108 Z601 108),Z4827,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1369,Z5448,Z1369,Z1369⟩,⟨Z2179,Z6252,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7136,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38867 ok38867)
