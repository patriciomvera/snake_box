import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s36815 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153061709118554302) (lf 8560181059691454447664) (lf 57349)) (node (lf 1351843) (lf 963877534855512118) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 1144009971320127534) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 1130533264412213352) (lf 6510338135) (lf 6510338135))) (node (node (lf 13355835527) (lf 3244337) (lf 8707800059272789360708) (lf 13355835527)) (node (lf 1417261) (lf 7379472327789397770256) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 900825484228100160) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 8560262102494514708488) (lf 7986815079) (lf 7986815079))) (node (node (lf 1215997189231337482) (lf 3211625) (lf 9076861052532334362712) (lf 1215997189231337482)) (node (lf 12953460909) (lf 6715389547731715719196) (lf 12953460909) (lf 12953460909)) (node (lf 8707800064226900869260) (lf 1130494775330652172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958123) (lf 1153049057351761932) (lf 1958123) (lf 1958123))) (node (node (lf 12147990677) (lf 819744752848519196) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925142) (lf 7084360466799689891884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 1130517866820010022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 7305793448880598712356) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1138823) (lf 3350935) (lf 9003056039848619868208) (lf 1138823)) (node (lf 125906229502117) (lf 1135012670153392192) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 864790090139303988) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589619408) (lf 140754334679156) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 13490004101) (lf 3391803) (lf 1153051260133146692) (lf 13490004101)) (node (lf 130303739076749) (lf 9371729694952907980816) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 9371909865326282195008) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 1152999579327774732) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 3506553) (lf 1153056760509939822) (lf 26939175854093)) (node (lf 16308953267) (lf 7084360458003596869660) (lf 16308953267) (lf 16308953267)) (node (lf 130855843971214) (lf 1130504671069667342) (lf 130855843971214) (lf 130855843971214)) (node (lf 16040927409) (lf 9076680867865308987406) (lf 16040927409) (lf 16040927409))) (node (node (lf 14429905047) (lf 1144021518205829148) (lf 14429905047) (lf 14429905047)) (node (lf 12953526453) (lf 7527172396562072010796) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348821) (lf 1130537658700693552) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913385) (lf 8560262117887677497380) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 8560181064089500958776) (lf 4630618117)) (node (lf 11208532105) (lf 1135019269370642508) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115943860034904130) (lf 1008905279020630068) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 7305586267904576503816) (lf 1892547) (lf 1892547))) (node (node (lf 42332338626571) (lf 3162439) (lf 1153040265150922822) (lf 42332338626571)) (node (lf 34637770711055) (lf 9297978747454954586128) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262138234951729288) (lf 8265105227498765598796) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 9076590794773249785868) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398537) (lf 3539327) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025301) (lf 7379562406379015110684) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027399313) (lf 1130534358286712852) (lf 14027399313) (lf 14027399313)) (node (lf 1071986469257216176) (lf 8560181044298291658772) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14564139145) (lf 1144008874291871788) (lf 14564139145) (lf 14564139145)) (node (lf 2056383) (lf 7084360467899201519662) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 1130517868833275972) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 7969876236634862157862) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1153049060304551992) (lf 1006706695)) (node (lf 15637815433) (lf 1144052854756982908) (lf 15637815433) (lf 15637815433)) (node (lf 98531217821732469624815622) (lf 7896107283534492270646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 8560172030501967134728) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479126669) (lf 3359063) (lf 8707908152260916215888) (lf 112710479126669)) (node (lf 35737416622125) (lf 7896125277042280857616) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 1130485978969063432) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 8560181039900245147660) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 89619862028304) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258023) (lf 9371864809538799108124) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309182611) (lf 1130511269615927332) (lf 16309182611) (lf 16309182611)) (node (lf 7852433461) (lf 8560181045397803286550) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282651824268) (lf 864790095440904244) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559221) (lf 7379562416274619760686) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 1130538759688732742) (lf 6510321741) (lf 6510321741)) (node (lf 139104664527069) (lf 1153056755678101542) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 90119) (lf 141304359002305) (lf 1153030368069730352) (lf 90119)) (node (lf 1351717) (lf 1144014371850010678) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 9298167915131978907694) (lf 17114341567) (lf 17114341567)) (node (lf 6510338137) (lf 140754334580840) (lf 6510338137) (lf 6510338137))) (node (node (lf 1122313) (lf 3375413) (lf 1153035866970128452) (lf 1122313)) (node (lf 26941055082509) (lf 8264916043329066860560) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745221) (lf 9371846814931498893376) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 8707908112678497615880) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956871) (lf 3244397) (lf 1153055659521900632) (lf 9731956871)) (node (lf 12953460909) (lf 774704903452196892) (lf 12953460909) (lf 12953460909)) (node (lf 14027415751) (lf 1130512367516958732) (lf 14027415751) (lf 14027415751)) (node (lf 2089199) (lf 1153051256375050252) (lf 2089199) (lf 2089199))) (node (node (lf 1237015) (lf 900827138327379996) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 9297969755648862617644) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1130534359494672422) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421687) (lf 7674737337554715590692) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1204363) (lf 3178761) (lf 9076897059339120836656) (lf 1204363)) (node (lf 10846928735012479320070) (lf 918844286085726280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151792) (lf 9371810779537410097204) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 827459) (lf 6493884492663606050824) (lf 827459) (lf 827459))) (node (node (lf 1646729) (lf 3350935) (lf 7969930297422576746566) (lf 1646729)) (node (lf 8707709976289488486540) (lf 7527082309176361648144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311039013061) (lf 9371864833728054919240) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 7305649320498383061004) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 3391869) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 7896017197248293535772) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 1130522263255973902) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248919785) (lf 8781587005880947834894) (lf 17248919785) (lf 17248919785))) (node (node (lf 14429642887) (lf 819749701120606252) (lf 14429642887) (lf 14429642887)) (node (lf 516157) (lf 9298059827641410191404) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 1130511270958104632) (lf 5973401673) (lf 5973401673)) (node (lf 7986815033) (lf 9076861023945032040484) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 7969930289725995352120) (lf 9463472261)) (node (lf 15637815463) (lf 123158389325908) (lf 15637815463) (lf 15637815463)) (node (lf 125907840344261) (lf 9298167918430513791028) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 7305658325498614562824) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3293511) (lf 1153049061244076102) (lf 42334217805837)) (node (lf 97318524477583) (lf 864770298930003984) (lf 97318524477583) (lf 97318524477583)) (node (lf 5167996939) (lf 1008923970718318676) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 9002839847275296391180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316511015053) (lf 878296495001272336) (lf 97316511015053) (lf 97316511015053)) (node (lf 6936804533563976614036) (lf 8265006121918684200988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 1130494776001740822) (lf 123709085556937) (lf 123709085556937)) (node (lf 1990771) (lf 9076770943156391444500) (lf 1990771) (lf 1990771))) (node (node (lf 118759605059720) (lf 878301994572759086) (lf 118759605059720) (lf 118759605059720)) (node (lf 1126004373065187498) (lf 7896017207143898185774) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 679963) (lf 1130534361507938372) (lf 679963) (lf 679963)) (node (lf 2056435) (lf 7969885243834116915238) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543626759) (lf 3260711) (lf 9076897063737167347768) (lf 1543626759)) (node (lf 1044931881714614408) (lf 6715317483540607893520) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15503909063) (lf 918834385179476022) (lf 15503909063) (lf 15503909063)) (node (lf 16443580645) (lf 7674737322161552801800) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3539287) (lf 9076861048134287851600) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 963849490866536464) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886871749) (lf 1130504670667014152) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 1153030365653811212) (lf 15906480301) (lf 15906480301))) (node (node (lf 945853788350218387) (lf 1008895936393117712) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104730989123407855638) (lf 1144000075715477532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1130517866685792292) (lf 64327135043605) (lf 64327135043605)) (node (lf 138554908754148) (lf 9002983967960930648086) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1556630) (lf 98966985932852) (lf 1556630) (lf 1556630)) (node (lf 12685058221) (lf 9298023799943902789678) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1130533262801600592) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 8707691961886615994416) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 286739) (lf 17249050849) (lf 8781587024572645507120) (lf 286739)) (node (lf 10773348927598900822020) (lf 918839888039215168) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564847) (lf 7379517383576880857140) (lf 1564847) (lf 1564847)) (node (lf 123709890961617) (lf 1108015258960576620) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1188989885118226438) (lf 3359031) (lf 9002983993249698086980) (lf 1188989885118226438)) (node (lf 90671650296583557193433100) (lf 6715398548333900709904) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852041) (lf 9298077853035035983936) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 9076861008551869251592) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 3285391) (lf 9076897090125446414440) (lf 11745222795)) (node (lf 12953460881) (lf 9371720694350722990108) (lf 12953460881) (lf 12953460881)) (node (lf 16040730767) (lf 1130534357749841932) (lf 16040730767) (lf 16040730767)) (node (lf 140203773452463) (lf 7674584203072756809742) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1252047979033059334) (lf 107212853379100) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 4362543157) (lf 7896026213243641315372) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164759) (lf 1130504673351368752) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310192311) (lf 1153030367264423972) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3293449) (lf 7674728341350577111096) (lf 1597587)) (node (lf 12282355879) (lf 1008916280780783688) (lf 12282355879) (lf 12282355879)) (node (lf 581699) (lf 8265042163909842763828) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8559919828922833928200) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3522881) (lf 9002947965552190685254) (lf 9597722763)) (node (lf 26941189349415) (lf 9297969740255699828752) (lf 26941189349415) (lf 26941189349415)) (node (lf 119310502109321) (lf 8265105225299742343240) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257865) (lf 7674593209172499939340) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140957193) (lf 3506557) (lf 1140957193) (lf 1140957193)) (node (lf 93089501971846011145191444) (lf 7084369465202851627036) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513254010118275088) (lf 140754333843470) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17248919729) (lf 8707836058382994440206) (lf 17248919729) (lf 17248919729))) (node (node (lf 12416376981) (lf 900814488306475052) (lf 12416376981) (lf 12416376981)) (node (lf 417835) (lf 9371864818334892130348) (lf 417835) (lf 417835)) (node (lf 6510288969) (lf 1130531062167699512) (lf 6510288969) (lf 6510288969)) (node (lf 7852466233) (lf 7969786164642314584102) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10000375941) (lf 3211553) (lf 9076734934150581715000) (lf 10000375941)) (node (lf 12416589989) (lf 1008923977362178134) (lf 12416589989) (lf 12416589989)) (node (lf 918844288368394372) (lf 7527136373262611120182) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 8707655911099364409352) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 3211601) (lf 1153055658313941062) (lf 95117487743115)) (node (lf 105015105872015) (lf 9371810759746200797200) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663115) (lf 1144052852273938516) (lf 1663115) (lf 1663115)) (node (lf 68726792233005) (lf 7674728317161321299980) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559501) (lf 878300893047848976) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857884217955877012) (lf 900805693018800156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432081) (lf 1130522263792844822) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 7674584207470803320854) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946329101) (lf 918841538044854318) (lf 1946329101) (lf 1946329101)) (node (lf 4362575901) (lf 7084369475098456277038) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 1130538759554515012) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347516) (lf 8781587019075087368230) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764917767) (lf 3391789) (lf 7969885260326791331908) (lf 4764917767)) (node (lf 1400875) (lf 702640712344371216) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 9371864823832450269238) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 9076689871766028861448) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 1153055658985029712) (lf 7527046280383705464964)) (node (lf 1369129474381414416) (lf 8265105194513416765456) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 114912724033677) (lf 1130522262853320712) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 8781587004781436207116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801122309) (lf 1144003925214478352) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107859607) (lf 9298167905236374257692) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1130534359360454692) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 7674593222366639472676) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6509797393) (lf 1135006073083625524) (lf 6509797393) (lf 6509797393)) (node (lf 16980091053) (lf 8265042160611307880494) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 140754334384208) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529118) (lf 7674728336952530599984) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138821) (lf 1157564759124213952) (lf 8707836077074692112432) (lf 1138821)) (node (lf 12148056197) (lf 963875884313002048) (lf 12148056197) (lf 12148056197)) (node (lf 4362592305) (lf 9297978767246163886132) (lf 4362592305) (lf 4362592305)) (node (lf 1153045214430691536) (lf 1130538762373087342) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 13490004103) (lf 3522871) (lf 9003056050843736145988) (lf 13490004103)) (node (lf 97318390243469) (lf 783705505637187600) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125765) (lf 1135012667535818816) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 1153056753664835592) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171591) (lf 3375481) (lf 9076897092324469669996) (lf 1171591)) (node (lf 12282405043) (lf 783712102706954268) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 1130538755796418572) (lf 16040648847) (lf 16040648847)) (node (lf 16040960209) (lf 7969786151448175050766) (lf 16040960209) (lf 16040960209))) (node (node (lf 1237127) (lf 1008913529384468508) (lf 1237127) (lf 1237127)) (node (lf 12416639157) (lf 7896071249239915102252) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270019068054) (lf 1130522265537675312) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1144050111280234678) (lf 8781587017975575740452) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1409359877) (lf 3162383) (lf 9076680890955053170744) (lf 1409359877)) (node (lf 15503515783) (lf 1144024269602144328) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 7896125296833490157620) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 7674485120582419595272) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3227973) (lf 8707836089169320017990) (lf 13624270987)) (node (lf 61027123601455) (lf 7527091316375616405520) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107668906121) (lf 9372081006510169096264) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908937) (lf 7674638245168773726220) (lf 1908937) (lf 1908937))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 7896026204447548293148) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712333) (lf 1130504671472320532) (lf 1712333) (lf 1712333)) (node (lf 15638077617) (lf 1153055654555844622) (lf 15638077617) (lf 15638077617))) (node (node (lf 14564139159) (lf 963864889196724268) (lf 14564139159) (lf 14564139159)) (node (lf 1548459) (lf 9298122878036193493036) (lf 1548459) (lf 1548459)) (node (lf 15101272265) (lf 1107986671322202139) (lf 15101272265) (lf 15101272265)) (node (lf 1693418338862694456) (lf 7969822193439333613606) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 9076770962947600744504) (lf 13221666949)) (node (lf 15637880997) (lf 1135030262339436640) (lf 15637880997) (lf 15637880997)) (node (lf 1630279) (lf 9298023804341949300790) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1153022668803866632) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720901) (lf 3375445) (lf 8781623070961850581072) (lf 86321394720901)) (node (lf 8781442908838841073806) (lf 8265042144118633463824) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710789) (lf 9372081019704308629600) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484331) (lf 9076680866765797359628) (lf 16980484331) (lf 16980484331))) (node (node (lf 936845489248256140) (lf 878307490117713936) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339772698647) (lf 9371846795140289593372) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206673) (lf 140754333909014) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 8560172038198548529174) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103364630315148) (lf 1135002774548742190) (lf 103364630315148) (lf 103364630315148)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1130531063107223622) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 9076770953051996094502) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208302727) (lf 3440943) (lf 9076689904751377694788) (lf 11208302727)) (node (lf 11611234443) (lf 9371648630159615164432) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 9298167919530025418806) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 8707800026287440527368) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3514795) (lf 9003056061838852423768) (lf 1171471)) (node (lf 12953460911) (lf 9371954874934276915216) (lf 12953460911) (lf 12953460911)) (node (lf 121509793800333) (lf 1130537656016338952) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648378493627318318) (lf 8560262104693537964044) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10537312403) (lf 783715955829489692) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 783720898799976492) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 1130500274633703462) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896951) (lf 9002803831672416895012) (lf 7986896951) (lf 7986896951))) (node (node (lf 158336117375004) (lf 900819991971561526) (lf 158336117375004) (lf 158336117375004)) (node (lf 4362592303) (lf 9298077843139431333934) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 1130537661385048152) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 9076680886557006659632) (lf 141304358953199) (lf 141304358953199)))))) (node (node (node (node (node (lf 90117) (lf 1148555360443678910) (lf 8707755012281399296048) (lf 90117)) (node (lf 1368227) (lf 1008906383028650038) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 8265105211006091182126) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 1130534363923857512) (lf 8523620447) (lf 8523620447))) (node (node (lf 11208417415) (lf 3260721) (lf 8781587035567761784900) (lf 11208417415)) (node (lf 26941055131685) (lf 7527046280379342618640) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852101) (lf 7896107289032050409536) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 8707836055084459556872) (lf 7047274567) (lf 7047274567))) (node (node (lf 1215997189231337478) (lf 3309929) (lf 1153051261475323992) (lf 1215997189231337478)) (node (lf 11879686289) (lf 7084324429206577840156) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132620) (lf 1130500272888872972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 8781713105571002810380) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925125) (lf 878301993364799516) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 7379508371979579588652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 1130522264866586662) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260727) (lf 7674728330355460833316) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1204359) (lf 3449251) (lf 9076843016143592292400) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1135014321366990912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 7896071253637961613364) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 140753998102555) (lf 843877) (lf 843877))) (node (node (lf 1187977) (lf 3473723) (lf 9076897070334237114436) (lf 1187977)) (node (lf 6936768500368374268044) (lf 6715425569931664982032) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906183) (lf 9298167925027583557696) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 6493920523659648335884) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 3187075) (lf 1153056760912593012) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 7379508363183486566428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130855441318030) (lf 1130511268139532302) (lf 130855441318030) (lf 130855441318030)) (node (lf 17248936145) (lf 7969885230639977381902) (lf 17248936145) (lf 17248936145))) (node (node (lf 12282159251) (lf 783720904101576748) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 900814489111822380) (lf 12953526453) (lf 12953526453)) (node (lf 5973401685) (lf 1130538758212337712) (lf 5973401685) (lf 5973401685)) (node (lf 7986913369) (lf 8707836070477622345764) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 2483200005) (lf 3162391) (lf 9002902921859335503928) (lf 2483200005)) (node (lf 15637733541) (lf 1144026468625399884) (lf 15637733541) (lf 15637733541)) (node (lf 97926681079912863791333380) (lf 1144013269855010868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 9002686722688942260232) (lf 1892515) (lf 1892515))) (node (node (lf 24740957921293) (lf 3211591) (lf 8707908146763358076998) (lf 24740957921293)) (node (lf 61026049777679) (lf 9371765723749927010320) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 9298122895628379537484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 1153018271025725452) (lf 15906726059) (lf 15906726059))) (node (node (lf 5436219409) (lf 734172510832263184) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 7527136358968959959068) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843409) (lf 1130538756333289492) (lf 1843409) (lf 1843409)) (node (lf 1153052362329948336) (lf 7969930269934786052116) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 101165137297544) (lf 1144021519279570988) (lf 101165137297544) (lf 101165137297544)) (node (lf 1466539) (lf 7379508373079091216430) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 1130522266879852612) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 9076680881059448520742) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 9003074058645175894072) (lf 1543577607)) (node (lf 15637880969) (lf 6346382602065745772560) (lf 15637880969) (lf 15637880969)) (node (lf 12027736550504384708614) (lf 8265042165009354391606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 8707745983091911983112) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 3408215) (lf 9003056057440805912656) (lf 112711552868493)) (node (lf 26941189365777) (lf 8265060158517142978576) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114947084) (lf 1130493675550572552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 8707754992490189996044) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 107212048072720) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 963856087936303132) (lf 65425170161703) (lf 65425170161703)) (node (lf 1089988771729391762) (lf 1130512369127571492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329169461) (lf 7969930271034297679894) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12819030159) (lf 878307492533633076) (lf 12819030159) (lf 12819030159)) (node (lf 12953559213) (lf 864786791604420654) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 140754334302278) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 7231952435987167510576) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 155655) (lf 17249067233) (lf 7969930285327948841008) (lf 155655)) (node (lf 10773132750418740527108) (lf 1144021519950659638) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 9371954891426951331886) (lf 12819292335) (lf 12819292335)) (node (lf 6510338129) (lf 1130534364192292972) (lf 6510338129) (lf 6510338129))) (node (node (lf 1188959098322862084) (lf 3391797) (lf 8560262135479863541828) (lf 1188959098322862084)) (node (lf 59926672416805) (lf 9297933711458680799248) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166948361) (lf 918839882737614912) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 9076842994153359736840) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 3162479) (lf 1153056759033544792) (lf 11745239183)) (node (lf 12953460881) (lf 7895981168451274506268) (lf 12953460881) (lf 12953460881)) (node (lf 14027415695) (lf 1130517865075179532) (lf 14027415695) (lf 14027415695)) (node (lf 17114718383) (lf 9076897039547911536652) (lf 17114718383) (lf 17114718383))) (node (node (lf 1252030384766599174) (lf 918823944650850332) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 35737953558581) (lf 7084369473998944649260) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 1130537658029604902) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805995245751) (lf 7969885242734605287460) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1335435) (lf 3211529) (lf 1153055656837546032) (lf 1335435)) (node (lf 10847144912193109418018) (lf 918844288233209928) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231119024) (lf 7527172400960118521908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 827427) (lf 7305541231908302716936) (lf 827427) (lf 827427))) (node (node (lf 1138699) (lf 3375425) (lf 8560226107782356140102) (lf 1138699)) (node (lf 8707709974640019669132) (lf 810727103401459728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 1008916274136907848) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274569) (lf 7674584201973245181964) (lf 7047274569) (lf 7047274569))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 64325255864357) (lf 8264952078723155656732) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 1130531059349127182) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906709713) (lf 9076734911060837531662) (lf 15906709713) (lf 15906709713))) (node (node (lf 14429905047) (lf 864785697394393132) (lf 14429905047) (lf 14429905047)) (node (lf 499755) (lf 9371846803936382615596) (lf 499755) (lf 499755)) (node (lf 53332287332425) (lf 1130512370469748792) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986683961) (lf 1153055656032239652) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 8560226100085774745656) (lf 10000343173)) (node (lf 12416508041) (lf 138549404860500) (lf 12416508041) (lf 12416508041)) (node (lf 112713432342661) (lf 9371954894725486215220) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 9002758780282980319240) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 9076861042636729712710) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 7896071233846752313360) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679563) (lf 1135024762163740756) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 9076626823570268815372) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 783715955024183312) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424759972) (lf 9298023790048298139676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 1130500273559961622) (lf 14027432137) (lf 14027432137)) (node (lf 7986913395) (lf 9076861015148939018260) (lf 7986913395) (lf 7986913395))) (node (node (lf 118759605043336) (lf 864786796906020910) (lf 118759605043336) (lf 118759605043336)) (node (lf 1548349) (lf 8264952088618760306734) (lf 1548349) (lf 1548349)) (node (lf 614427) (lf 1130537660042870852) (lf 614427) (lf 614427)) (node (lf 2056427) (lf 8560181054193896308774) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 1153055657374416952) (lf 2617368583)) (node (lf 1044936279761125512) (lf 7084252365015470014480) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8486466154191170060422) (lf 7896125297933001785398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 7969885227341442498568) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 3359067) (lf 1153051260938453072) (lf 112711552966797)) (node (lf 1369129474381430828) (lf 1008885487811330064) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 112713566560397) (lf 1130511267736879112) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 7969930265536739541004) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 1008913528579162128) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 8265105201110486532124) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632900) (lf 1130522264732368932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980596) (lf 9076843001849941131286) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1556622) (lf 107214463991860) (lf 1556622) (lf 1556622)) (node (lf 12685058205) (lf 9371810776238875213870) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1130534362313244752) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 9002839867066505691184) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548883) (lf 17249050817) (lf 9076734929752535203888) (lf 548883)) (node (lf 12148121765) (lf 918841539252813888) (lf 12148121765) (lf 12148121765)) (node (lf 17114325167) (lf 7527091336166825705524) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474265) (lf 1130538762238869612) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1188989885118226436) (lf 3408183) (lf 9076770969544670511172) (lf 1188989885118226436)) (node (lf 90673421238059478307651596) (lf 7084333429808762830864) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 9371864829330008408128) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1153051256106614792) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171595) (lf 3342703) (lf 1153055660595642472) (lf 1171595)) (node (lf 1466419) (lf 6641611578635998052380) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 1098955283147685900) (lf 16040681671) (lf 16040681671)) (node (lf 17114718383) (lf 7674593210272011567118) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237139) (lf 963859940924637212) (lf 1237139) (lf 1237139)) (node (lf 1405158271937331252) (lf 8264961094718503436332) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116066455) (lf 1130511270421233712) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 7969930278730879074340) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7969876246530466807864) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1135017070347386952) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 9298059832039456702516) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 8707493781512778776584) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3547567) (lf 9076734941847163109446) (lf 11476770955)) (node (lf 61026184060971) (lf 9371756716550672252944) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595131529) (lf 9371909869724328706120) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908967) (lf 8707610877302113878028) (lf 1908967) (lf 1908967))) (node (node (lf 26939175837705) (lf 3539325) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593337380) (lf 7379517370382741323804) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513262256791027728) (lf 1130493676355878932) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 15906513073) (lf 9076770939857856561166) (lf 15906513073) (lf 15906513073))) (node (node (lf 14563860629) (lf 900827139401121836) (lf 14563860629) (lf 14563860629)) (node (lf 94905178124558540946620442) (lf 963864884029325356) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509769) (lf 1130533261190987832) (lf 123709622509769) (lf 123709622509769)) (node (lf 7047159865) (lf 9002803832771928522790) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11074117765) (lf 3244321) (lf 1153035866164822072) (lf 11074117765)) (node (lf 11879620745) (lf 1135024764781297750) (lf 11879620745) (lf 11879620745)) (node (lf 8412634141899923931268) (lf 864791189650931766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 9002803816279254106120) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 3244369) (lf 1153056757825585222) (lf 112709673787531)) (node (lf 131403384938639) (lf 7527172381168909221904) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 9298167937122211463254) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 7969876222341210996748) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114910844559497) (lf 819744752043212816) (lf 114910844559497) (lf 114910844559497)) (node (lf 9002857885867424645268) (lf 7896107269240841109532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206729) (lf 1130531059885998102) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 7305658333195195957270) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663780156267462668) (lf 95668451049518) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 7379517380278345973806) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 140754334285892) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675216444) (lf 9076734924254977064998) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 8560181070686570725444) (lf 4765048839)) (node (lf 3154485291) (lf 7895909104260166680592) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 1135007169977679926) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1153030365385375752) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582794) (lf 3408225) (lf 1153056758496673872) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 9298122862643030704144) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301325) (lf 1130531058946473992) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291503) (lf 9002947933666353479692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182836931262867980292) (lf 1144021517400522768) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 9371954881531346681884) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1130537657895387172) (lf 65426915254343) (lf 65426915254343)) (node (lf 138554908639412) (lf 7305703376888051138596) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 6510092317) (lf 1135014320561684532) (lf 6510092317) (lf 6510092317)) (node (lf 16980091037) (lf 9298059828740921819182) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 1130531064315183192) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529086) (lf 7969876242132420296752) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 9002983982254581809200) (lf 1204357)) (node (lf 15369412773) (lf 963877535526600768) (lf 15369412773) (lf 15369412773)) (node (lf 4362575921) (lf 9371765743541136310324) (lf 4362575921) (lf 4362575921)) (node (lf 123709823844560) (lf 140754334629998) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9731907717) (lf 3178809) (lf 9076843027138708570180) (lf 9731907717)) (node (lf 130304007577765) (lf 7895990169053459496976) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 1144019866924777536) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 6493893502061884063756) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433743) (lf 3408249) (lf 1153055660864077932) (lf 1433743)) (node (lf 12148170899) (lf 7895990175650529263644) (lf 12148170899) (lf 12148170899)) (node (lf 130855844004038) (lf 140754333827084) (lf 130855844004038) (lf 130855844004038)) (node (lf 16040960177) (lf 1153018271159943182) (lf 16040960177) (lf 16040960177))) (node (node (lf 1499287) (lf 1134996726765027356) (lf 1499287) (lf 1499287)) (node (lf 12953526455) (lf 8265006130714777223212) (lf 12953526455) (lf 12953526455)) (node (lf 1108004270018969750) (lf 1130531061630828592) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1112522164304265398) (lf 9002947946860493013028) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 1153029269094957112) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 112163272949836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 8265060178308352278580) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 7969633025762309292040) (lf 1876131) (lf 1876131))) (node (node (lf 909820592747806859) (lf 3260741) (lf 8781623065464292442182) (lf 909820592747806859)) (node (lf 61026184060943) (lf 819734302656217104) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769540) (lf 963882476215369804) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 7969786150348663422988) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398541) (lf 3441023) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573477) (lf 8264961085922410414108) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432081) (lf 1130511268542185492) (lf 14027432081) (lf 14027432081)) (node (lf 17248690353) (lf 1153056754067488782) (lf 17248690353) (lf 17248690353))) (node (node (lf 12416360585) (lf 1008900885470511148) (lf 12416360585) (lf 12416360585)) (node (lf 2056381) (lf 9371909854331165917228) (lf 2056381) (lf 2056381)) (node (lf 123159866687688) (lf 1130538758749208632) (lf 123159866687688) (lf 123159866687688)) (node (lf 1693418338057388088) (lf 9002839861568947552294) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 1153040264211398712) (lf 13221798021)) (node (lf 15637717129) (lf 1135030264486920288) (lf 15637717129) (lf 15637717129)) (node (lf 47833655336967) (lf 9371810780636921724982) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852630117) (lf 7305793433487435923464) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743109) (lf 3391829) (lf 9002983999846767853648) (lf 95117487743109)) (node (lf 8781505959783715651726) (lf 9298059812248247402512) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 137997836312584) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 1153029266142167052) (lf 15906726093) (lf 15906726093))) (node (node (lf 936845489248256136) (lf 900809545336029200) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424767508519) (lf 918820091528314908) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 1130494776941264932) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 9076680872263355498518) (lf 2007157) (lf 2007157))) (node (node (lf 120956816359564) (lf 1144009973803499566) (lf 120956816359564) (lf 120956816359564)) (node (lf 4094009373) (lf 8264961095818015064110) (lf 4094009373) (lf 4094009373)) (node (lf 137453719142602) (lf 1130533262130511942) (lf 137453719142602) (lf 137453719142602)) (node (lf 141304224719069) (lf 1153040263003439142) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 1153030369411907652) (lf 13355786375)) (node (lf 15772000427) (lf 6641602564839673528336) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 9371954895824997842998) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 9002947931467330224136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961448974183116652550) (lf 3195235) (lf 9076843038133824847960) (lf 9961448974183116652550)) (node (lf 1450159) (lf 9372080975723843518480) (lf 1450159) (lf 1450159)) (node (lf 130305886822541) (lf 1130538755527983112) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648386740300103726) (lf 8707836057283482812428) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 12147925139) (lf 878297595318222876) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 7895990184446622285868) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 1130504672680280102) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 7674674287159932289060) (lf 8523800679) (lf 8523800679))) (node (node (lf 158336117374992) (lf 900819985864613942) (lf 158336117374992) (lf 158336117374992)) (node (lf 8523358271) (lf 963865983540953134) (lf 8523358271) (lf 8523358271)) (node (lf 14832738461) (lf 1108004263508508699) (lf 14832738461) (lf 14832738461)) (node (lf 141304358953151) (lf 1153029268558086192) (lf 141304358953151) (lf 141304358953151)))))) (node (node (node (node (node (lf 155653) (lf 17249067261) (lf 9002902917461288992816) (lf 155653)) (node (lf 1400995) (lf 1008913531129298998) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 9298122879135705120814) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 1130537662458789992) (lf 8523604055) (lf 8523604055))) (node (node (lf 13355901063) (lf 3309873) (lf 9002947964452679057476) (lf 13355901063)) (node (lf 59926672416811) (lf 774698306382430224) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 8265042170506912530496) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 9002983960264349253640) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 3342697) (lf 1153052360986968152) (lf 9731956875)) (node (lf 1450157) (lf 7379472334386467536924) (lf 1450157) (lf 1450157)) (node (lf 8707854107422429315212) (lf 1130504670935449612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958119) (lf 9003074034455920082956) (lf 1958119) (lf 1958119))) (node (node (lf 99516339626117) (lf 864780749122306076) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 7896017206044386557996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 1130531060959739942) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975031351) (lf 7969876235535350530084) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335431) (lf 3514795) (lf 9003074054247129382960) (lf 1335431)) (node (lf 1368103) (lf 1144019869408149568) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 8265006135112823734324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 876645) (lf 140754334695542) (lf 876645) (lf 876645))) (node (node (lf 13490069641) (lf 3506491) (lf 1153055658179723332) (lf 13490069641)) (node (lf 8707709976289488486564) (lf 7084360451406527102992) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502125705) (lf 9371954901322555981888) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 9002677717688710758412) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973577) (lf 3219847) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 7527082315773431414812) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1130512367651176462) (lf 1712209) (lf 1712209)) (node (lf 17248936113) (lf 9076689875064563744782) (lf 17248936113) (lf 17248936113))) (node (node (lf 14429642899) (lf 878297596391964716) (lf 14429642899) (lf 14429642899)) (node (lf 1515701) (lf 7896107278036934131756) (lf 1515701) (lf 1515701)) (node (lf 53332287348809) (lf 140749299908635) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913337) (lf 1153040262869221412) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4630683653) (lf 3277079) (lf 9076689898154307928120) (lf 4630683653)) (node (lf 12416589991) (lf 117660831105108) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115941660810297348) (lf 8265105214304626065460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 7674584199774221926408) (lf 1990891) (lf 1990891))) (node (node (lf 42333143965709) (lf 3227975) (lf 9003056051943247773766) (lf 42333143965709)) (node (lf 91276186993368266130636814) (lf 7379562399781945344016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560262142083443753096) (lf 9371909871923351961676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 8560117989505461846028) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429028706310520840) (lf 878287698908119056) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 134702859460757) (lf 864776895999770652) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206673) (lf 140754333892628) (lf 15101206673) (lf 15101206673)) (node (lf 1153052362061512880) (lf 8560226080294565445652) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 118757323341960) (lf 810743601377476654) (lf 118757323341960) (lf 118757323341960)) (node (lf 2056371) (lf 7527082325669036064814) (lf 2056371) (lf 2056371)) (node (lf 778267) (lf 1130531062973005892) (lf 778267) (lf 778267)) (node (lf 2072827) (lf 1153029267886997542) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 9076861034940148318264) (lf 2617319431)) (node (lf 828759099600830600) (lf 6420169578360718196752) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14430052551) (lf 9298059833138968330294) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 9076680864566774104072) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3424599) (lf 9076843033735778336848) (lf 95118293049477)) (node (lf 35737416622097) (lf 9298077826646756917264) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724082885) (lf 1130494775062216712) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 9002902897670079692812) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161191059) (lf 963859940119330832) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 1008892084881096732) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 936838887815544859) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 9076734915458884042774) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12751913102) (lf 900827139937992756) (lf 12751913102) (lf 12751913102)) (node (lf 12953559197) (lf 7896071250339426730030) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 1130522267685158992) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131196) (lf 7674674293757002055728) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 548871) (lf 17249067201) (lf 8560226095687728234544) (lf 548871)) (node (lf 10773348927599370608674) (lf 900825489529700416) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1564855) (lf 9372080992216517935150) (lf 1564855) (lf 1564855)) (node (lf 6510288977) (lf 1130537662727225452) (lf 6510288977) (lf 6510288977))) (node (node (lf 9740205138888510980100) (lf 3424565) (lf 8707836088069808390212) (lf 9740205138888510980100)) (node (lf 59926672416781) (lf 9371720687753653223440) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 7896125303430559924288) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 1153049057083326472) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187983) (lf 3211631) (lf 9076861061328427384936) (lf 1187983)) (node (lf 1581233) (lf 8264916049926136627228) (lf 1581233) (lf 1581233)) (node (lf 16040730823) (lf 1130531059214909452) (lf 16040730823) (lf 16040730823)) (node (lf 1958063) (lf 1153055654421626892) (lf 1958063) (lf 1958063))) (node (node (lf 1252047976952643590) (lf 918841536836894748) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 3825655861) (lf 7379517379178834346028) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1130538757541249062) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 8560181053094384680996) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1597579) (lf 3227913) (lf 1153056756349190192) (lf 1597579)) (node (lf 10847144907794593103878) (lf 109964249694280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620096901296) (lf 900818887158333492) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 876647) (lf 7674476113383164837896) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3408193) (lf 8707800060372300988486) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 7896017190651223769104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 1135017065582329928) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258185) (lf 7969732107153134878732) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435957263) (lf 3441021) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864341) (lf 9297969746852769595420) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 1130537656418992142) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906709681) (lf 1153035863346249742) (lf 15906709681) (lf 15906709681))) (node (node (lf 118209782145159) (lf 878307491996762156) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 7896125292435443646508) (lf 499739) (lf 499739)) (node (lf 6510288981) (lf 1130517868027969592) (lf 6510288981) (lf 6510288981)) (node (lf 7852597337) (lf 1153056755543883812) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 8781587028970692018232) (lf 11074084997)) (node (lf 15637880999) (lf 138551552344148) (lf 15637880999) (lf 15637880999)) (node (lf 125907571875973) (lf 9372080995515052818484) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 7674638242969750470664) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017453136398098436) (lf 3490125) (lf 1153051260267364422) (lf 81000834017453136398098436)) (node (lf 96218744414351) (lf 8265006115321614434320) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 1135030259721961556) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 1153022669072302092) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114908697059465) (lf 878297594512916496) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759956) (lf 9371810766343270563868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 1130504671606538262) (lf 15101206733) (lf 15101206733)) (node (lf 7986896947) (lf 9076897043945958047764) (lf 7986896947) (lf 7986896947))) (node (node (lf 237595) (lf 878307492130979886) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 9297969756748374245422) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 1107993268392067099) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 1153030367398641702) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 1153056756886061112) (lf 4764852231)) (node (lf 1044936280432230536) (lf 7379400270195359711248) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1646665) (lf 8265060179407863906358) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8560181037701221892104) (lf 15638241445) (lf 15638241445))) (node (node (lf 6346382602072256233604) (lf 3391835) (lf 9076870055333542608976) (lf 6346382602072256233604)) (node (lf 1369121227842879504) (lf 1134986279256752144) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510062301381) (lf 1130512367248523272) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298226494919463764140) (lf 8560226075896518934540) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46731190509573) (lf 1134996725959720976) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407757334) (lf 9298122869240100470812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 1130531060825522212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138554908754100) (lf 9076861016248450646038) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 12751913102) (lf 1008905283517022260) (lf 12751913102) (lf 12751913102)) (node (lf 16980091061) (lf 900815588623450158) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1130537660848177232) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 9076626843361478115376) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224555201) (lf 1153035865627951152) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 105564055699520) (lf 11611185285) (lf 11611185285)) (node (lf 2089151) (lf 819754093865517108) (lf 2089151) (lf 2089151)) (node (lf 141302345474257) (lf 140754334613612) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9731907719) (lf 3424567) (lf 1153040265016705092) (lf 9731907719)) (node (lf 90673421238057828838834188) (lf 7379481334988652527632) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 963875879145603136) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 9076897037348888281096) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 3482023) (lf 1153056760107286632) (lf 11745222795)) (node (lf 3691421747) (lf 7084333436405832597532) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 1130537656284774412) (lf 13624729743) (lf 13624729743)) (node (lf 16040960233) (lf 9076545759876487626766) (lf 16040960233) (lf 16040960233))) (node (node (lf 12282159251) (lf 963877533110681628) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 7527136367765052981292) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108004270019068102) (lf 1130512369932877872) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1144050111280365782) (lf 8560226089090658467876) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1089541) (lf 3522827) (lf 8560172056890246201400) (lf 1089541)) (node (lf 12282290311) (lf 1144024267454660680) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 9371846808334429126708) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 9076428662987640897544) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3178821) (lf 1153035867104346182) (lf 13624254603)) (node (lf 26941189316623) (lf 7084369458605781860368) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668971721) (lf 9298167929425630068808) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908965) (lf 7231916387398939181068) (lf 1908965) (lf 1908965))) (node (node (lf 44531361882121) (lf 3359103) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 7527091322972686172188) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 1130494775867523092) (lf 14027432137) (lf 14027432137)) (node (lf 17248886993) (lf 1153040261392826382) (lf 17248886993) (lf 17248886993))) (node (node (lf 12416376969) (lf 918828892922937388) (lf 12416376969) (lf 12416376969)) (node (lf 1564861) (lf 1144008871808499756) (lf 1564861) (lf 1564861)) (node (lf 15101272279) (lf 1130534360702631992) (lf 15101272279) (lf 15101272279)) (node (lf 1693418338862825560) (lf 9076590809066900946982) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13221601413) (lf 3277089) (lf 8560262128882793775160) (lf 13221601413)) (node (lf 15637815461) (lf 1144031964036055126) (lf 15637815461) (lf 15637815461)) (node (lf 1026930679425286276) (lf 7896071254737473241142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 9076590792574226530312) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3293521) (lf 8560262142076933308496) (lf 95118293049483)) (node (lf 7010555477762724118670) (lf 900799095949033488) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388921925) (lf 9371954913417183887446) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429720636300764741676) (lf 8560172032700990390284) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 792713258540826760) (lf 878301992559493136) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1499191) (lf 8265042150715703230492) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 1130537656955863062) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880275) (lf 7674674279463350894614) (lf 16577880275) (lf 16577880275))) (node (node (lf 103914386137229) (lf 1008901984982138926) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 7527091332868290822190) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1130517868967493702) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 1153035864956862502) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9597689991) (lf 3506477) (lf 8707755023276515573828) (lf 9597689991)) (node (lf 7181017131) (lf 8264843985735028801552) (lf 7181017131) (lf 7181017131)) (node (lf 40136939708425) (lf 8265105215404137693238) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 7969930263337716285448) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 3440993) (lf 8707908156658962727000) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 9371909838938003128336) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323533) (lf 1130533257969762312) (lf 130306155323533) (lf 130306155323533)) (node (lf 1648386740300103782) (lf 9076734909961325903884) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10182981046450943836164) (lf 774708756574732316) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669463) (lf 9372080982320913285148) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1130538757407031332) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7674638258362913259556) (lf 2023543) (lf 2023543))) (node (node (lf 6510092305) (lf 864791194952532022) (lf 6510092305) (lf 6510092305)) (node (lf 1564735) (lf 918829987132964910) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1130533263338471512) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902398014) (lf 8560172052492199690288) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 9076770958549554233392) (lf 1335429)) (node (lf 15369281669) (lf 1008911880586788928) (lf 15369281669) (lf 15369281669)) (node (lf 4362543153) (lf 7379562419573154644020) (lf 4362543153) (lf 4362543153)) (node (lf 140752589652184) (lf 1130538762775740532) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1122437) (lf 3277113) (lf 1153049061109858372) (lf 1122437)) (node (lf 103915728511117) (lf 8264925050528321617936) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514274869385) (lf 8265105220901695832128) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 7674485122781442850828) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 3424633) (lf 1153056760375722092) (lf 1187857)) (node (lf 16308936883) (lf 8264925057125391384604) (lf 16308936883) (lf 16308936883)) (node (lf 114362766901390) (lf 1130494775464869902) (lf 114362766901390) (lf 114362766901390)) (node (lf 17248936169) (lf 9076626824669780443150) (lf 17248936169) (lf 17248936169))) (node (node (lf 1761431) (lf 1135014318951071772) (lf 1761431) (lf 1761431)) (node (lf 12953526455) (lf 9298023798844391161900) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 1130533260654116912) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1144050110474928310) (lf 9076734923155465437220) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 7674737348549831868472) (lf 4630585349)) (node (lf 11879637157) (lf 1008918477656555596) (lf 11879637157) (lf 11879637157)) (node (lf 46734412161093) (lf 9298077846437966217268) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 9076437670186895654920) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3293509) (lf 9002983994349209714758) (lf 1155085)) (node (lf 25841409253391) (lf 7896026197850478526480) (lf 25841409253391) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 1135019264605585484) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 8707655913298387664908) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473609) (lf 3473791) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 9297978754052024352796) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 1130512368053829652) (lf 15101206729) (lf 15101206729)) (node (lf 1153052362330144976) (lf 7674584206371291693076) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 14563844233) (lf 1008913530458210348) (lf 14563844233) (lf 14563844233)) (node (lf 1564851) (lf 9298167914032467279916) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 140754334187576) (lf 1007709) (lf 1007709)) (node (lf 1693417238545760312) (lf 9076626837863919976486) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 9003056044246666379320) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 1144037461594194016) (lf 12416589961) (lf 12416589961)) (node (lf 12027664485213765386246) (lf 7527172402059630149686) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 3424597) (lf 9076770976141740277840) (lf 112709673787525)) (node (lf 8781505959783715618958) (lf 9371846788543219826704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 1130480481410842632) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 7674737324360576057356) (lf 15906726061) (lf 15906726061))) (node (node (lf 936845489248239752) (lf 900827137522073616) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 65424767508503) (lf 7896125283639350624284) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 1130500274499485732) (lf 16309215443) (lf 16309215443)) (node (lf 8389566549) (lf 7674737329858134196246) (lf 8389566549) (lf 8389566549))) (node (node (lf 120958896808084) (lf 1144021519413788718) (lf 120958896808084) (lf 120958896808084)) (node (lf 8389107757) (lf 9297978763947629002798) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1130534361642156102) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 9076861025044543668262) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134610055) (lf 3178801) (lf 7969930296323065118788) (lf 10134610055)) (node (lf 15772016811) (lf 6715389541134645952528) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 9372080996614564446262) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 9076734907762302648328) (lf 1892455) (lf 1892455))) (node (node (lf 1215980696489771014) (lf 3342691) (lf 1153049062452035672) (lf 1215980696489771014)) (node (lf 106114751783057) (lf 6420241642551826022428) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707854109071898132676) (lf 140754333794312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648386740300070958) (lf 9076770938758344933388) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 99516339626131) (lf 810737553593761820) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 8264925065921484406828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 8707691955289546227748) (lf 8523800663) (lf 8523800663))) (node (node (lf 303139) (lf 900827140072210486) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 1008901980485746734) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 1130538760896692312) (lf 16980353181) (lf 16980353181)) (node (lf 1153061709118619886) (lf 7674737344151785357360) (lf 1153061709118619886) (lf 1153061709118619886)))))) (node (node (node (node (node (lf 548869) (lf 141304359002337) (lf 9076689893756261417008) (lf 548869)) (node (lf 1466531) (lf 1135007172595253302) (lf 1466531) (lf 1466531)) (node (lf 1581247) (lf 9371909855430677545006) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 1130538761970434152) (lf 1843297) (lf 1843297))) (node (node (lf 13356032135) (lf 3195187) (lf 9076734940747651481668) (lf 13356032135)) (node (lf 59926403964965) (lf 7895981161854204739600) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 9298059838636526469184) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 1153040260990173192) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956871) (lf 3195245) (lf 9076897081329353392216) (lf 9731956871)) (node (lf 106114751766673) (lf 7527046286976412385308) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898083468) (lf 1130511268005314572) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 9076861010750892507148) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733704834072708) (lf 878307490923020316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 8264952087519248678956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 1130533259983028262) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421719) (lf 1153029267752779812) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597575) (lf 3547567) (lf 9076861030542101807152) (lf 1597575)) (node (lf 30239724199943) (lf 1144021520621748288) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151800) (lf 9298023803242437673012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 5239505895649074839560) (lf 942181) (lf 942181))) (node (node (lf 13490069641) (lf 3522875) (lf 1153056757691367492) (lf 13490069641)) (node (lf 8707655931444491223180) (lf 7379508356586416799760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147913) (lf 9372081002112122585152) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 1153002877862707212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854089) (lf 3375485) (lf 26939175854089) (lf 26939175854089)) (node (lf 29140480991253) (lf 810733700471226396) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 1130517865209397262) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040730801) (lf 1153030365788028942) (lf 16040730801) (lf 16040730801))) (node (node (lf 12282159239) (lf 810742501865848876) (lf 12282159239) (lf 12282159239)) (node (lf 1581241) (lf 8265042159511796252716) (lf 1581241) (lf 1581241)) (node (lf 6510288983) (lf 140754334122032) (lf 6510288983) (lf 6510288983)) (node (lf 7986815065) (lf 9003074047650059616292) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 1153030368606601272) (lf 4630814725)) (node (lf 11879637129) (lf 123156241842260) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115943859833552900) (lf 9298122882434240004148) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 8707601867903835865096) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 3260743) (lf 9076843028238220197958) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 7527136352371890192400) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 9372081008709192351820) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 8707691942095406694412) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724190736521) (lf 774708755769425936) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 7896071240443822080028) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712273) (lf 1130493676490096662) (lf 1712273) (lf 1712273)) (node (lf 1153051262549885104) (lf 8707836061681529323540) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 972878684649324680) (lf 819750800632234030) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 2056363) (lf 810743596075876398) (lf 2056363) (lf 2056363)) (node (lf 1007699) (lf 1130533261996294212) (lf 1007699) (lf 1007699)) (node (lf 2089211) (lf 7674737338654227218470) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764803079) (lf 3227943) (lf 9003083065844430651448) (lf 4764803079)) (node (lf 1044936280432230564) (lf 6641530507245635469328) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15503794375) (lf 9371846809433940754486) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 1153029265873731592) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 3490135) (lf 1153049061915164752) (lf 112710479093893)) (node (lf 35737416605713) (lf 9371864802941729341456) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082829) (lf 1130500272620437512) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 9076689873965052117004) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1134992876326518812) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 936838890701586468) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 8560262110191096102934) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1228942) (lf 918841538447507508) (lf 1228942) (lf 1228942)) (node (lf 16980123837) (lf 8265006131814288850990) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 1130531063778312272) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 7969822198936891752496) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 155659) (lf 141304358772929) (lf 8707800048277673082928) (lf 155659)) (node (lf 10773348923200854310916) (lf 900827140743299136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 7084369478396991160372) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 1108015258624950299) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1188989884648439812) (lf 3522869) (lf 8781623064364780814404) (lf 1188989884648439812)) (node (lf 59926403915789) (lf 6641611572038928285712) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 8265060184905422045248) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 9003074032256896827400) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745239183) (lf 3244399) (lf 1153051262549065832) (lf 11745239183)) (node (lf 1450129) (lf 9297933718055750565916) (lf 1450129) (lf 1450129)) (node (lf 14027382927) (lf 1130533258238197772) (lf 14027382927) (lf 14027382927)) (node (lf 17114718439) (lf 1153056753933271052) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044238822162438) (lf 89620667334684) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362543159) (lf 819749695819005996) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 140754334040102) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 8707755005684329529380) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335443) (lf 3260681) (lf 7305793459875714990136) (lf 1335443)) (node (lf 10847144912192639614982) (lf 963880284506996808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 7896107282434980642868) (lf 565315) (lf 565315)) (node (lf 843843) (lf 7969624018563054534664) (lf 843843) (lf 843843))) (node (node (lf 80396297311661228071944203) (lf 3440961) (lf 8781587036667273412678) (lf 80396297311661228071944203)) (node (lf 1433647) (lf 8264952072126085890064) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 1144024264971288648) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621353597059760200) (lf 9002749775282748817420) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44533509398543) (lf 3473789) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987297813) (lf 9371756723147742019612) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791060552) (lf 1130538755930636302) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17248919761) (lf 8560262105793049591822) (lf 17248919761) (lf 17248919761))) (node (node (lf 10134659209) (lf 900814494413422636) (lf 10134659209) (lf 10134659209)) (node (lf 516147) (lf 8265060173910305767468) (lf 516147) (lf 516147)) (node (lf 5973385289) (lf 1130522266074546232) (lf 5973385289) (lf 5973385289)) (node (lf 7852597305) (lf 7674638259462424887334) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 9002947957855609290808) (lf 13221568645)) (node (lf 15637733513) (lf 139648916504660) (lf 15637733513) (lf 15637733513)) (node (lf 1026932878649893058) (lf 7379562420672666271798) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8929278100447367282850) (lf 7969786148149640167432) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720907) (lf 3178833) (lf 1153052359779008582) (lf 86321394720907)) (node (lf 131403384971407) (lf 9298023783451228373008) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925323) (lf 1144037459110920276) (lf 1925323) (lf 1925323)) (node (lf 68726792478765) (lf 7305793435686459179020) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114908697043081) (lf 810737552788455440) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002839869819446395028) (lf 7527172387765978988572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556881) (lf 1130512368188047382) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896691) (lf 1153055654958497812) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 900815593925050414) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 9371756733043346669614) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1107993268728021060) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 7969930279830390702118) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617434119) (lf 3375405) (lf 7674737355146901635140) (lf 2617434119)) (node (lf 1044936280432214152) (lf 7526974222785304559632) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535120453701) (lf 9298077847537477845046) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413))) (node (node (lf 7526974222789667537028) (lf 3318163) (lf 9076897076931306881104) (lf 7526974222789667537028)) (node (lf 1369129474381430800) (lf 1143993478645710864) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 130306155323589) (lf 1130517864806744072) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 8707800028486463782924) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 1135014318145765392) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 9371909845535072895004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632852) (lf 1130533259848810532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615604) (lf 1153055655092715542) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 4362313745) (lf 1008913530995081268) (lf 4362313745) (lf 4362313745)) (node (lf 12684992669) (lf 7896107279136445759534) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1130538760359821392) (lf 6241755165) (lf 6241755165)) (node (lf 69826975227967) (lf 7305793455477668479024) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1106053) (lf 17248821441) (lf 8560262124484747264048) (lf 1106053)) (node (lf 15369347237) (lf 107215269298240) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 8264961099116549947444) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 1130537662861443182) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1122439) (lf 3506487) (lf 8707908145663846449220) (lf 1122439)) (node (lf 130303739125901) (lf 7527055287578597376016) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 1008911876090396736) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1153055654153191432) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 3252619) (lf 9076870070726705397868) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 7379481341585722294300) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040681615) (lf 1107962482066153484) (lf 16040681615) (lf 16040681615)) (node (lf 17248936173) (lf 7674638246268285353998) (lf 17248936173) (lf 17248936173))) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 14429642899) (lf 14429642899)) (node (lf 12416639157) (lf 864785692092792876) (lf 12416639157) (lf 12416639157)) (node (lf 972895731106496662) (lf 1130517867491098672) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1144050111280365750) (lf 8707800041680603316260) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 872488965) (lf 3195149) (lf 9002893914660080746552) (lf 872488965)) (node (lf 15503646887) (lf 1144024264971190339) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 918833285667848244) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 6493893499862860808200) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3195205) (lf 8560262136579375169606) (lf 11476787339)) (node (lf 61026184060967) (lf 7379517363785671557136) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013001) (lf 9371954905720602493000) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 7305703363693911605260) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288473613) (lf 3383707) (lf 3288473613) (lf 3288473613)) (node (lf 93091568007182266614972436) (lf 819740899725983772) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101206733) (lf 1130500273425743892) (lf 15101206733) (lf 15101206733)) (node (lf 17248886961) (lf 9076861011850404134926) (lf 17248886961) (lf 17248886961))) (node (node (lf 14563860617) (lf 918841537910636588) (lf 14563860617) (lf 14563860617)) (node (lf 1548467) (lf 8265105209906579554348) (lf 1548467) (lf 1548467)) (node (lf 14564384969) (lf 1130537659237564472) (lf 14564384969) (lf 14564384969)) (node (lf 1693418338862825528) (lf 7674674288259443916838) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 9002983986652628320312) (lf 11074183301)) (node (lf 12416491657) (lf 1144031966183538774) (lf 12416491657) (lf 12416491657)) (node (lf 1026932878448541828) (lf 8265006136212335362102) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258181) (lf 9076626821371245559816) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3342673) (lf 8707836094666878156880) (lf 112710479093899)) (node (lf 8781505959783715651750) (lf 7896107262643771342864) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162635) (lf 9372081014206750490710) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429788191944845393964) (lf 9002893890470824935436) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 936828446616682632) (lf 864780748316999696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796951) (lf 9298059818845317169180) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027399313) (lf 1130538756467507222) (lf 14027399313) (lf 14027399313)) (node (lf 16577880243) (lf 9002839852772854530070) (lf 16577880243) (lf 16577880243))) (node (node (lf 121506572181645) (lf 1008913530592428078) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 819750795330633774) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 1130522267014070342) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 8560262118987189125158) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 9002902928456405270596) (lf 10134560903)) (node (lf 11745468587) (lf 9297861653864642740240) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 9298122883533751631926) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 8560226073697495678984) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980976582788) (lf 3490145) (lf 8781695132953935151192) (lf 7527046286980976582788)) (node (lf 11879702701) (lf 9298167898639304491024) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 1130534357481406472) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584176538450182190) (lf 1153035863212032012) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10182981059645083369476) (lf 878296495806578716) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968418983) (lf 6641611587432091074604) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 140754334023716) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800691) (lf 7969786163542802956324) (lf 8523800691) (lf 8523800691))) (node (node (lf 158336117080080) (lf 878307492667850806) (lf 158336117080080) (lf 158336117080080)) (node (lf 4362592311) (lf 8265060175009817395246) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1130534362850115672) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544365527102) (lf 9002893910262034235440) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1153040263674527792) (lf 1597573)) (node (lf 99517413499013) (lf 1008913531800387648) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 7527136372163099492404) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589652176) (lf 140753863868443) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13490004101) (lf 3359035) (lf 9076861041537218084932) (lf 13490004101)) (node (lf 130304007577741) (lf 9297942718657935556624) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013063) (lf 9298122889031309770816) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911015) (lf 8707502790911056789516) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 3449251) (lf 1153055660998295662) (lf 9346855575561)) (node (lf 12282388627) (lf 9297942725255005323292) (lf 12282388627) (lf 12282388627)) (node (lf 130855844003982) (lf 1130500273023090702) (lf 130855844003982) (lf 130855844003982)) (node (lf 16040927441) (lf 7969876223440722624526) (lf 16040927441) (lf 16040927441))) (node (node (lf 14429642887) (lf 1144003926019784732) (lf 14429642887) (lf 14429642887)) (node (lf 1515703) (lf 9371810775139363586092) (lf 1515703) (lf 1515703)) (node (lf 1777753) (lf 1130534360165761072) (lf 1777753) (lf 1777753)) (node (lf 9372058511608756486326) (lf 1153035864822644772) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 7969885253729721565240) (lf 2483134469)) (node (lf 12416508069) (lf 1008918479804039244) (lf 12416508069) (lf 12416508069)) (node (lf 42336097181701) (lf 963869282075836468) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990887) (lf 6124994647185017716744) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559947) (lf 3342661) (lf 9076770970644182138950) (lf 15944059559947)) (node (lf 61026049810471) (lf 8264961079325340647440) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 1144026463994544204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 9002803818478277361676) (lf 7449960491) (lf 7449960491))) (node (node (lf 5435957257) (lf 3506559) (lf 5435957257) (lf 5435957257)) (node (lf 134702591025317) (lf 9371765730346996776988) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712329) (lf 1130531059751780372) (lf 1712329) (lf 1712329)) (node (lf 1153052362330144944) (lf 9002839851673342902292) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 14564139157) (lf 1135001675037114412) (lf 14564139157) (lf 14564139157)) (node (lf 1564843) (lf 9371954890327439704108) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 1130512371275055172) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 7674728331454972461094) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1105927) (lf 3309861) (lf 9076843020541638803512) (lf 1105927)) (node (lf 15637881009) (lf 1144037463741677664) (lf 15637881009) (lf 15637881009)) (node (lf 12027736542807803314182) (lf 900819986669961270) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 7969876220142187741192) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293082253) (lf 3539285) (lf 1153040265822011472) (lf 95118293082253)) (node (lf 1450033) (lf 918813494458548240) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 1130481580922486792) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484325) (lf 7969885229540465754124) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 918841536031588368) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 8265060165114212745244) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 1130504672546062372) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 7969885235038023893014) (lf 8389566517) (lf 8389566517))) (node (node (lf 120958896808076) (lf 819754099167117364) (lf 120958896808076) (lf 120958896808076)) (node (lf 8389107741) (lf 9371765740242601426990) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 1130537660177088582) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653533) (lf 1153055656166457382) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 8560226106682844512324) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 7084324422609508073488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 7527172407557188288576) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 1153035862943596552) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448974183116652550) (lf 3178857) (lf 9003074076237361938520) (lf 9961448974183116652550)) (node (lf 12953460911) (lf 6641602571436743295004) (lf 12953460911) (lf 12953460911)) (node (lf 8117504253868195217548) (lf 1130493675819008012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 9076842996352382992396) (lf 17114718443) (lf 17114718443))) (node (node (lf 10537312389) (lf 878300893853155356) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 6715425585324827770924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1130512369261789222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 9002839860469435924516) (lf 8523800631) (lf 8523800631))) (node (node (lf 319523) (lf 963870386754863158) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 1135002771931168814) (lf 8523341879) (lf 8523341879)) (node (lf 1135030266232406172) (lf 140754334449752) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1153061709118619838) (lf 7969885249331675054128) (lf 1153061709118619838) (lf 1153061709118619838)))))))
set_option maxRecDepth 524288 in
private def p36815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1e2b38444a58b19d48fa52c388664522960c063031e001404752bf86ca4aaa95ec03b006e3aaa95dc43108c2063495cd295118d4ade346857d08c14ad6481808f256723bc41843858d4201ec235438387060ef41c252b18092051c93252af80d20632956c069015a005207bc1fd01ed4aae0ff929ca55307fc15a822d01f703ec953c867254b245c41d52a38c9618fc950c58908d54a7e0ff822d243a023a94ec68500de08ba94dc1ff02c20d641179299831e4a5e4349295922221121a9c5450c350d3e1a983b7069d4a4e2328594a523150c30f528f8e121ff28c8c41323214a365c48c2707ba2e025c4c3d3079a0f3c5c44773899614723b6c7730c6e1db2945c8110c3d4a263e085ed018e474c368928785264a164978873922a21ca941c75f0ec23262940c8ff12462304918527f84e60b1a93ec679044549ee1bd837504cd24a61638929125621da93cc0b101d949de3a7876aa4eb0ed40f55273881a104411d5271886619e4111817d0066035c22b526f88160df2936c40703d5450616387c3228149ae45489049037206c47f5267a4ce438c86a87b1209549a634186851f8d083e0fe803f051e083a933d26721b61ebc82452678f661eb48275265816203c2931c7c70f8a20623cec74f0edd1e663cc863f0f394986101925f8d4608ea92ec5f30c35496e2e8851aa4b3058c0f4525786020f8c92ac4070851494e2fb861a914f25041d988b3114d49461b4924f9276225648f8894a49b1a6c3fc8796a49710cc33a8456a2bf457c2ed5249880e108a923c2a5055a09e407751938822464a922c7970f2a0dec2cb5243816203ba920c20504f200ca91fd207012148f6033920aa4770d6c117523980ce00ec90552379052206e40d9235918248ba919c0250c9d48c6348922f8862117a916c433089d416691687af0f5a4162916d0690f66441a915c13f1de948a6218807308c1489e09f81311dd948963d287a320a9488e101869f0c9d48860ff83650116487e117921da28a20a290dc1670b0a158a90cc8291036230422f5217a42e2ac43ae8aaaa42f1d7c3b08aeca42b023442cc859242724944154881922e2202908c6af045a483e8a288fe91ab23bc46a51ef924621f249ad1ef126a0232906d1e5119d482e218845f24130234903c8c1126b248c41448d9926a24dc46c52059b42480e3d08da2a4031e846f751ff892611e467651fd8ad647ee49688dd923e23728fcc119022600ca8fbc1b903d147d621984b123e7013c22a51f18c9e1f243aa85daa3df10c40ff8863118208bc3c08460a3db016422a51eb8ea61da28f4c3f9083d247649687b91047208c48e51e78bc61f3a221c42f0885479649188c0a3c707f410751e19d8204e480947d18f821f428efc131027e04f475c47cf8f821f3a8ebc7c923ad47762178657090a110a8edc4cb09fd47663378768a3af1d442ed40f786521964021821081e71054400401981e6006407b514b881a452a8eac7c30efa1fc28e9c3dd0da21f523f4c7c70812203c3ff869b07ce17d43f486c1085947462ef85ab0c1d473e3e3880f239b102440051cb8bf21fa2216c7c50fce1fa43a7866f0c9d10ae21683b50855472602c8450a38f157c2878596903f005440f881c89cf02d427380f0a38b44dc478517185ea45c28e1c41310054706335844ea37f1964107449f886a127a8dec58708d546ee1bd8860a3731a843a783750f3546de19083c89f733ee43d38fbc9fb31ecc3d48fd8a36b46d4824904b0f4e41428dad1b521aa1eac87251b58f661ea486e51b3865a3e6a401c7c710052276488889ca36310cc100805b006546be33884f7089d46b633884f708ad46ae492883e9217248c48551a98b1e176a8d3d1a31201469633c805b08a522f647788bca347249442c48618e9e1e6a24fc589093e11aa410c82110c146862f984cb0a6e13fa8cfc50f0a1a0b6a8cec7c704761a7c3518802a337080c11d51998a92186a896c5f72259465e13b82f305b5465608d82daa327046c0f551918f8e1c4c400518f84061a9411d518d900a2034651518b87ce10a245dc8bb108324444204909922e2422447c74f0ed1209e413888ea3131f143f45187924a22da470c93711c121c64958870a30b44e4479518391c224dc49348e791f2239a472c82311c9460645e88ef10bd03ae2fd80ea9097223448f884aa2fb17f48be517f916e2494480517d87e6077a8bdc75f07b21f4a17cc2f922dd45e613b82d6a2ef18cc3cb51758d361e5a8a7c38d229d45ce89b8926a2e30f8c211516787ae459a8b7c3a7084545b607381dea2d7081410383c8a2d31f141f886eb0fd545363e0914ca2cf1f042f8875f0fa545961fb914e909324ac4245163a2ae107a8b0c21307d20a8a8afc16703d1222e495888aa2bb10dc21c85daa2b7168c2ad856ea2b3156c2c05157a27222b28aac5630bb5454e1f5818103b945461fc83f717a5453e18a8368a29b17c43e9514b833607a28a4c67508a9451e42b91459246218a8a1c941083e22c641388b0a2831fdc89fc93d10f7245443d513d82c600ca89dc21904d544e64958928a26f24dc49a5135874244ce1f08422a2630fa4152512f926a24dc45540eb81d644b61f781de904b2094426512b8c8a18d41f985fd03ba1fac0c0876ea253191431e81e9033a066c3cd51278152072a892c4cf0a35) (ReplayFast.packedGroup 6 0x4cbe2188365256e4c2496ed2dd11914c66032808ea62f13ec2295155a6023dc403280051f124c648aa8f7b262e023a98cc4350d2a35a401a803d257a3e0c335849b08d6114c2c692cb89f213ac2ed5155a37a3e4c0329155011d00169808f7100ca04f47ba825f1ef64bc498c8f93011e0014965829d1ea14b2e03283590aea063c422891125954c669808f7100ca4bc497f808ea56b4ad446053158d2210c41aa837526123d4443685751152232c23051bd886a1a5425191bca61f1a2491753018492004e09e8f7480233e540098010a5c34b847cb52f980ce48ba49ac06725011bee41888ef10d64c021bcc2af06aa08ea009d2e100250dde1bb83790791004e328862b0c463e5c32d865d1f363e0c21980130d2e126c23589351f261bec7ce930f00ca4be47b8530fa62a20c4477886b25f23dc4980c22f045a0d6c98c8f7aa5f309343d58f7a8df71a5c219849b08d63e5c6b4874f0b2616347a88063262a20cc41888a911de244c435923f1ee2487c1178f7b06aa097c3cb86fb1ee948fe3a784330406092496484cf0e02176c9878742926b15c424d843325ee16242c3845523823cf47a88f9d00aa132c031930102c2140c41485f912461db442183a5031e0d747bd40138c463e2403380130d321a547b88f9d247e4bfc49a401380ce3e5c32e8f830cb63e6c32886290c464cbc7c98091106622a446592811f3a1d3c3148623106620c445488ef119621ac23092f90ae215d40098f70a65f019c219808925fe12bc97b808d08aa470479e883300aa22a475588cb08c215c42dd85f303b6187c0e8873702ba29b2996c92511f618c2995c00301fd4ca679e932786821dba992c7371f3d4c8e4619230a64307fc032923b8d1e48ea049c7ab1f390246048800101254c7e217803d088900467ca92e100214bde21992f6a63b1a4491e531b8e9e1f643b452e18e523e7a009c79b06f63d42008cf951f2e4b840098f7100ca00447bd931726294c3698682b71f314c5e41888ef10d64c5a98cd30d1f32097c15b8f74a62f01940ff825f1eea3e7c38e8f990d164b5237dc7ed0e123e6435e82b70df54c5621a808d262700d401e8f83093619ac22a5311845e08a43458f99261b146478882b52617097c7ba401180223e4c032809122ab20ac49288b7106223bc43580650f563e7c7ce87dd06aa0d648aa92138b263d423eec1ff045e1a2c38e8f98868b11943ca40138026080c7cb83450fba463a8aac697086a11ac3cd849b0e9e3e0c3438f9a8fbb3e5c0088f930d2e10d46b487ab0f623e7c7ce8f9b0cd21d3c926864f04fa133c36446c7a42622da343c03d25a10d161aa80111f26080c34b84350f561ec47cf8f9d1f360dec1bb83790cd21d3c7a8864f00c602444158833105224944548923116e244c421930d0c5e0d140c78571261611ac01e8686868b1d3c6b4815f02c23cf498791550b1a176c36383c9068a1f743b551558e9e10d42679154a61b1aec7ce8f9b0e9e3e7c34b930d0ae20642987c7db0ed14c363ca87ed0ff21bd47cc530b8d2e10d42b885a308d61114343c49b1f05004634b8435094611ac2c485871ea23e740319301105620cc4188829124a22a4477892311f6244c435884300223dc40ff868f06ca08ba008c697086a128c23585871f3a16247a8801106ba004a008c697086a128c23585871f3a16247a885710021004e1268f7a8023018c0c78f9f0026004438e8f990d7a1a1c37a87770c614b867ca8f8925c23e54985868925fb4bf47cc530b9f2a4bfc91e4393883a0e4a97bc05925ed4c260ff8691045d4c1e9188f70a60b1fe47cf53038d32080c1bd858b04761e6415787ed1f3e1fe47cc86bd0d121bda980c08d25ff00d401e8f83086619ac97bc4af08a9487e0ff8359243e0242970cf891f264b847bd92f7049a3dc297bd2f71f114bf638e8f9ea5f70ad411652e180ce10c43d587b101223e7c7ce8f9b106620c434a874f115223bc465886b25f23dc497d837b25c23d4297dc4310f3649342b88f990d12118297cc43103fe1a44117846106aa15c43cd52f780ce4bca91fcf891f26019c7ce923f25014bd646492dd04594bce04892f190664bb645488cb24614b862ba845ca50310c4346857308c149a6940926925da391403d80751f123c4423e812b1f264b847ba52ed824a120478880811f1149a6940805f25e2391403d807700f201d47c48f5124d23c440958f7525da3e4c970d2c51f361ebc97052f180be0494788807f010249a47c49235a46a248c47f86aea5df10540f452ed886215d423088c911de4bae48186aea293005c0139148a56b248c414808ea503017c7c192811c8a00f424681251e2201fc04092691f124ad496d52e98d0a4b9e04792e5906622a448286aea5c721847cd52e184ba3dea967d2cf10d94a067c1807b1f1201e47b8926900be4a0296fc1611e794b76477886aa50311cc94092db88e61aba14fc0170042194c7cb8657053e3e0c27d80f08b0b16142ed52d992261be296bc0831ee202147c4869100fa3c44001800125510a7608e80391e7a058c01e8f8308664af401a8d69027a04947ba8f11016200cc1038205053a078c1e4429d853a075493c52d5856e08b2969c6450ed14b4621786610aca1112967c8a9119648ba966c7b11f354b2e21888c708b947ce21a849d23e54b263a786750c9d)) (q (ReplayFast.packedGroup 6 0x359600b8454920f249448340158996176a009cf89000a3e5400980151f2611fc44dc2631c89005644d8014921f03fc47dc9231071226e12f8f94910f245c48740159f2a098c00a483f851a19742709336906f04f4045474980ce058436b40159c8a3dd409e8f751c8a3e541268f710d2207fc97f806700291bee8f782ec8daf0d942be929926110056045883111de21ac36b822c80273e240028f95002a3e4c23f8e4504c200142368f951f2611c47c1866b00263dc47ba869100e61bec09b8eab262e3e5c97e86bb8d2201cc0ff82b70d751bee7bd8f75083a032c36bc2b725f9032e0ff9348802b3e247ca80cb002a098472246bb8d7a08b4313c6f910da22a448943178cd64bda00acf8900263dc47ca800508ea3e0c3358f7b25fe01cc23680150d2a3e7491d8863124620a404586fb017f10cc02a8454802b3e240098f71002a3d447ca800508ea3e0c3358f7b25fe032c039846d0e421cb47cc8f970d7a02fc04586fb0866015422984eb0a3502fe348807303fe10c44158831124a23bc47d886b24764c247ce83550b161e6c3a4874f0c62196c7cd40159f2a001423a8f830cd610cc7bd92ff0d2201cc0ff843108da12e44328863124a248c40e883f1052022c22a92f700aa3cf4755929b02c215c42be80151f3a02fc34a86bb236605ca065c013019639140db831686f3202c30f432d856a040a18bc0131ee201cc7bd8f51097221b445488cb0d2210c418b8f9d0afa118a18bc0131ee201cc7bd8f751ea212e4431892311360d640658e45037a3cf418b8f83258a3e6c1968392862f004c0658e45037a3e5434a80131ee201cc7bd8f5109722194492883f0d223cf494d804502c215c435d933e8197022413240139f2a032c7c9801300ce4c2a065c0051f2a11fc98540139f2a09247ba8f951ef6004c9708f9d01960336334934c81973e54002824f1c8a11d47c184331f2a00142368699049e391497f82031ef611548e0805509a63aac099808b105620c449288ef120e20dc4438885083a0bbc1bc87a51ace35947cf87290e3a3e5c7cc86bd051a1b5436b82ed019a032c17886270c560f7c15c82b3229a003c1c88927062e227e49b889f07654b867ca824f1c8a4bfc09e808b106622a4489930325c14c2e1278e4483232114488882e80273e541278f95000a391423a8f830cd64bdc0e140059f2a0014009819101023c4403d8e45010e3dc402f930b024e024441888ef10d64bec34592fc8323021403d80871c8a017c0408f111ee23dec7a8835903223dd49a8868b0e423e629a8c125243d06460ff8127056a024490e8228802700147ca819104c6004a96bc409101a10a2009cf95000a064472293511ee23e24348801325ae4c2a9adc3e906a14b5e03e8f1100be049c97d8863124620a496b808ca6b33e64983c6bd1f2d4bee0ff92fa80274d447a88f891ee21a44722819100be4c1c7c9857500254d5e09e8090802710c423088c1124620a400953079c8a4bfc02f808f106622a44659306a6ab1d3c3ca530780be3e249a89306a60b3e6498287988027097c0098090a6a309340c8c09703214cfe7cd832d0ad205da979c623245d1176218845c83233e2402f8191010601f47b88e451e22049497948bb880e079235dc6690e9e1dbc3b4879b06320fb41a441919f12072402f8f7b1ea2391497f808f106223bc43584b903223dc225cc3592611064603f81e6800b3e540028e4509721aec13181908f1722ec9a841918d2e10d4253846b1ef61e2c7bd8697086a129c2358571049e09847b88f7524263d447b8806f03fe04ac78885191f320adc345822d032221a2976c1bd1e7a093c7b8806f0d1e4a6a35dc0051c8a3e541318f890d763d440db8f931ef6093c7b892811f3a1a544ad835525da1d3c0ce879aa5db4b347bd495b80e64bb498446bb9ef601c41278f7103fe1a441ac92ed045d12e60028e451f2a12e435d82631ef51aee34b8435094e11ac35d878b8b263e74251933e8d77098c7bd8f510d2e10d4253846b049e3dc41ac806f04c2028c7ba895b156e0e0c8de878b1f261ec47cd8f9f0cd2193c3ee871d0d764b664368f9911521a2c15b92d8a50301cc940535380e648ec976d2ed10d912e60028e451f2a098c25c5351808205842b381d102e94d3e2198454a69b1e947cd534ba6363e5a9a1c3e503b106464888845032112e625c8f88a64722dc4928073264512e6127934309723d429a4c22d268f0bbc8f7d1ef10c512e67b8869100e607fc7bd82611eea4d1c25c8f930f561ec47ce8f9f1f361d3c9a49309045a0d5415b924d1f314d263488073259d4d1e1308f751ef610740db80a31f262b143d587b108563e747cd86950e9e20349a2c79703421e529a1cf710d2201cc7bd843106b24c2443688a9119611842ba8f9309723dc47bd8359031209847ba841d01462b1455b934188060df41db8422a67f1eac7c940119246210a002cf95000a004299ec359045d4cee2ea8594a62f10cc02a9316a5034a0496e923aa673132c28f523b83fe48ea909c35b06b2484c7ce53378d7a1b5299ac75707914cce2b88798a60305840c74005800a01949808f70a2ab014489e46fb82623aaa002c0051f124c4c8aa8f9d26023dc434781ff0df6023a251c697086a128a989c4352625128e25192a0a66310d4335805509361152978d2f1011d) (q (ReplayFast.packedGroup 6 0x20a44638f5101060a72463c0050d0610c4722806708c2231c48888451182248c414820300263dd4048808f25824af41aa835d256e3e7417d925ea5b3047c046429d80ce0a7296ac7ed0f31117e465845ea59b020c101837b24bd49ae00286a904d63dec72280670476023c01e8f8324d6359295bc11d00263dd4002829f853e49a294dc0050f5e4b8a935c6a3000a1ebc7cd8f9f0e9e19d43ca88050ed108ee7228067106622a44658005019b1a0c917401580060232009d26b1c8a004c066800505be1aa41348005092a4d5c002929b0ae200547c48087000a125441988a90476463c1578913120a1a9400287ad1f363e7c3a7924d0f2e3e643f6867f0dee1894357423b8476001291fd23f00094ab6031832d03224c0200ac005092a10c43418067002a118211dc3732535033693580cd000a391400982df0d5209a40438005092a4d5c41988a904764a6e3d38f9c8477244c11d4115822a00ca14ec091053a023a066ce4500263e2403380050d0610c424a80cca53315d4230526b800a004c91fc7b31ef5470e0ff92d4a35f1ebc7cd4f958d0a4bea6b2c7a91f39226e32b88438cfe1aba009c0131f2520ee099808c906f01f40f5481d8e9e1bf633a93268947001435787af0ca2194c7cd934b1f3d0cb601c808e80270b7c00286a904de004c0dc8f50819b005422f40139c8a018c16f80050d5209bc134801308da033404384991f0600f4047883311522414489832d1f3a161c11d432d800a12647c1865708da1a04357423b840600141b9925f0f320abc38987ed1f3219fc37e40cd802611b4722806305be0014354826f04d23e242188683002a4adc2308f9d0ae21a8c1b980cc8027391416f80050d5209bc134801306aa08ec7c48435010e1a948c7846b055e15c42c38f9d059a06fc79e803902c20cb424684a31f05113e0028d690f423e7c7cd86130cea176c265844e8c5f49ac41944a3800a161c7ce86810b0615c421a80631ad204f40458833105222a4491891310864abc78885150a32176c7cc91af260e1be2196c063011e20a4491813d10864abc788810f0efe2b72166c713238508ee031800508621a0c2408015256e11847ce85710d4603364308f9b0caa06fc79e803925cd005600284811182248c41493568027018c0df8f3d007205840098f89086a021c352846b0ae2063c4228911105e20da009c1bf1e7a058401c8063000a120404788291246210c0c5400f8be60052002c00f1f2a226c11d806503fe003c7ca80130d2e10d4002846d019a3d44042921308d64c4c2518f9d0b1e3e4c347848b1f06097c7ba883b247e20e411640cd859a08ec7ca8013086a001423683651f3a0cb47c9848b1f0619ac6b2800f1f2a004c00282cd04760d947ce832d1f26122c7c1825f1eea19ac03281ff0d2e10d4236846b262616348f68f3d02c220ec91f808b105620c449288ef103a21ac116862f0d163e6428c8f11255a033291fcf950cd6004c21a800508da35a491f483b8476003c009930d1f290cb61668355047601940ff800f1f2a004c8de858701021e64788825f0e123dd41968f99056a1a2c11647dd810a128a166cf95001e097c7ba82cd0cd63e0c01e823b00ca07fc00987dd01023c4409382b5045220e643189231052022a3eec0051f2a0b343358f8309163e4c11d806503fe004c8de8838859b08ec03281ff1f2a004c34b8435000a11b46b482cd1f3a1a3c1178863124620a441d8f9309163e0c3ee8f51010a11ac989858f011648fe09381331e223aac28a80550bb613e422947dd800a122c7c1823b03fe0194347822f10d224444228013086a11b42bb87dca367049c045483b847607fc03282cd10733e74347822f1f2a4bfc4318923105208ec0328836859b00142368f9500261a5c11d806503fe484c7a882cd1f26122c7c1883901023c4415a822910c6219c4348923122e2444414883b108a46ca41cc00508da004c7ca869724263d4411d81ff001e20e4422891110d24c42166c23b00ca07fc0098f95237a0cb404082cd0451484e21a80850b2611aa8d9c00509163e0c11d8065002620e40408f11024e0ad4995808a90733e540098697086a0014236846b0ae21f760c791ed25bd0cb64338917107608ec0328f95002646f40408f11024e0cb211dcf951ee20934007409380de4a6a007c8391f263dec0498f9f001e3dc40098f950d2e00142368435047601ec23585931ea201bc1308f751ef6484c3ee871d23664b6241ccf95002608ec03d84a31ea246f47ce8697000a11b421a846b0ae24bb47bd42cd856a3c4211dcf95001e4c9413240cda6623aaa007cf95049e3dec722800f1c8a3e4c0498f93002610d47ca800509163e0c2368d690d2e021c235858d259a19ac101923f25921b6c8e0400f9f2a003c1248f74801f3e5400980871ef646f47ce80cd000a11b47ca80130d2e3dec04384a31ea2018c8de8f9d06ba4c4c21a846b0ae208ec7888127011620a449188391086063c00780ff05764bf211dc00508da3e5400986971ef6021c25191bd1f3a10d423585831ad2145428c85db269a080c6b4929904760b4416691c31f3e184c3ed876d23d620641f083c8a5333e7c30987db23d60e04201840f1031359e43389171076040a009c0131ace025c72251b38e3a1ca49ac4d67802600147c484751f063e54236866b004e) (ReplayFast.packedGroup 6 0x463a14fc433234908de2fc9168802713c42294005800a3e2411b80731ee20ab4009824b053d0d160c98032853f0a7c7bd400580260ab400281b71f25001615680050f661e9c3d68f7b1f3a3e6c2c991b8855b0d147bd80131ea200143fc80710f163e22153c2a707720ab2436c5d10a3d1fe611b8013068a3dec002878b8f16248c7c9478b868a48fa22fc67523e50d16009824b1ea23dc422f88c71f2601bc11b80050d0a004c3c5846d093a3e0c32b886d1eea21147cc869d0f4e1eb47ce8f9b1f3e1d3c3fc834490db249422f478b918e3e4c009806f046e10d4002868503fe35a448281bb1e7a05843c589251eea35947888e4506ca3e741c2858d0a2a14642ed8f99056e08b443688a912261be431286bd108a3e5c24491ad1f05391603781ff26024a5c94e4d6580de07fc15a92af252e08b23c5c013009e01246b28f830f163aaa6b2c013000a00d40278f8309124862492c25d0025117e0028f7b124a117a482c435120a004a492cf511ee23dec002806f046e004c491c8db1ac924162b88577070a3e7246dc4a5086a161c1c2429f800a1ecc14f8f929183174428e48a58ce24c5a426c84d076623e445242379f12004c00282371f2611f43d987a70f5a3dec7ce8f9b1f3e092c3a78f71262a230211bc237037a004a355c8a910d908de0028f891e7a08dc3558f71120a11f43d387ad1f3a3e6c7cf874f1182001423e868308620d541ba8f510aea4c0495c84609183004c002924d1f32236c0ff868308620adc422822d0c4a21b445488cb1226118446086f6920b08dc4638f9291b709747ba48c78382004a460c57125a922de265850290c71a6c463484583fe0adc908481da41e1aba40dc683259d1aae11b824b0025128e341881a846f08dc97e445f8f663e4a11bcf7b000a3e24009823708e63e0c96291ae846f004c11b81b71ea10a7e6b28013048e0014354858b24f61a8c94d42379ef63e24009829f1ee201e411b444f840649cc0f2429f800a1a0c00992f50f5e21b47cd88a9258a24147c1865725b508ee00888fe846f3dec0028f890d0610c40098237048e3dc422f92f4846f004c05480a31e7a05840c48f7b000a3e2434184310d523dd4133841d089e08dc14f823b0ae20b4c23088c911de240c28d84a308ab17542ce444f83123c4409588bb15890a7e00980a902c2062411b823b04664a6c7ce835d0afa318211dc203000a1a0c92f8f9d0afa4aea11bc203046e49aa117c4cb0a35004e7228005047611b42468481092a3e0c7c48f930866004c02f806500c63dc47a886a52541004e7228005047612547c9881d037e20747228005047612547c981b91c8a3cf401c881d000a08ec24a8f9309023e240098f751ea2058411785710b0e3e7414f818f108a244443492ab25bd08be722823b000a12347c18433092a3e4c2408f8908da1ab4355822f1f3a1e847cd8675229216ec22a846b003618fc2b1844e845f10cc00286a108d602040438f111ee208bc4318923105249a4045422f83fe08bc116835505864c1240ec23b08da3914002848d1f0612047c484951f2620747bd48319256236a40ec433000a1ebc3d48f9b1f3a45242c386a108d508ee72289251ee201944928f7111824bfc418823b1f2639142b880050f4e1eb47ce8f9b1f3e164c7a888b71e7a20747c18657007a4ba2492d2e125fd22de3a7800500720cb4956882b10660d5449288a9249a22dc4828f990cfe48647c192c71f2e4c0e32986aea58f19d498d5219885e195c96348c1a5fe20c42b8823b1f2639140028f8908621a0c03384611182248c41487ad1f360cb479e80050f4e3e7440e8f8310c300f40474831a5fe08ec7c98e45000a1e9c3d68f9d1f364c0c7b8868500ca20c47a8837510c21a847c4843103623cf490c832c906300143d38f9d0f5a3e6c9818f7100ca20c4196808f1e7a00f440e8f82906300149818f710d0a20cc41888a911de232c43592ab06aa21843508f89253310c494c53038d460dcc43052ff84764bf691f8f92a57b475c2ed81670ac549ae93981e8853f0d9496f423b800a391414f85710476161c7ce85891ea21ea47bd80131eea09147b892bf06ca218c4348923122220a442292c0853f004c7ba8e4524d60a7c03292de853f0a7c7a881b924d511162178444853f4bf47ce8e4524d64af400287a11f36023c14f80390c7e18cc99452fda57a08ec350829ea57b08ec0028833106222a4477890510d64af47b88685257e4aac7ce83550d4221847cd92ed8caa1aba95ed2e124d700147bd8d6500263dd4722926b00ca018c0308f711ea23c4416492cca4d708ec350926b053f08ec21a80131eea39140028091011e047401e92bd1f06126414f846aa4d7004c7ba8e45000a49ac032806300c23dc47a88f1105924b346b2526b8476001441888ef10d64bb46b286a1000a4a6c935835506f63e647b8867f25ef07fc11752ed84764bb47a852f583fe1a1499e52ed906223bc43588331152241421a80050f523e74350929b24d60d547cc92ab0cfe3dc4043846b09323e0c971c6570d5d4b8600982451ee94b7e1228f70853b07fc98782c325e908ee7c4823b053a3914033808f007206fc79e52b78d0648da22fc86d1152117a935c0050f5e3e6c7cf874f118f1fe43ca429d9ef6391403380050d0610c4354826b24d615c423088c11246)))) (q (q (ReplayFast.packedGroup 6 0x19ac009484584964aa222fd2131ed905d605491011eda05d4783885d1f520304813845f20ca092c13181bb1fba44347a5806f0d0a19640b08845219611f42ba8f88908b4bf442292b8a5fb123c964c50f21d1117e03a804901623db4060902707121ecc3d8910d223244741278fdd070601bc1ac92c910d221ac94a88c90e3a445c345873521d24bf486584351f3a15c40c7845f02be427c01984a513f14bf62ba847708614b261148f3d056e4ae486552bb849e3f720bacf6d22024b2479b80a902ea217612b825b257505d697e80bd0182409c7d482a7007e0a2454084a5213e4c1c8328263037644347a588f703a216bc0b0885d108205d2983c04f25861ec488c53058cca478c8c08444a5fb030409b9026a59303e40f340c181824b2297ac04f08a1470624e91c0a59f1c9488e40c181824b3c88040c184ba41940608f3700d64bf47a5826104a644347d480f710ae451497a92bca603004c78352ff8a1a445a97ed2cf037a440296dc317213d4b3e130825d25774aa488652138312079a252c48308e21292060c261221a484c84f80c1090a11cc25252ad81263db2060d2130182427a909c25d20ca098488692fd2575129696d90e8885f1ecc88640c18182098488640c1885e4b3c32b8f0700824ab488081bd038206dc7a590651eda05841238fdd070607fc03792f510ca461c40f8443018212949095273836a4aa2252c4b7094a43a493990caa5e71ecc88052cf80924b3c874824704ba094c7ee8fa90d0a4bcc84f848525a94bce83292f3091e440497ed2c50f5e4462979c6590d0a4194357890111fe468c93880f721963d2c24e92c3037a4162974c18107d64b7e2fd81dca59f144488b867f00924b3c1298fa925be427c970c4f108a14b7e96a847325b7143c86552d5808e19643578901230e468c22191e309a60a0495852cf896e4aea964c2471fb94b1e0d78f4aa57b06dc7b652bba55a440295cc519222d470684f91011e6e470481392ad84ba4aa63d99064a3831a148e052a38f5a4462950c46d09324b8c84f529f82360ab294cc46d09263e74886489391260da2283c0650659140628085d10a0d48fe3488073056e45328e4c68308f248bc46291e5114623fc91f42d385a61a7c8cd41a3834600ca8b2d1c922c915862b0875702d1062e0b0818aa52f01c494c51bb8d4646ea361c39d08450a5e14b86c3252d472e02084dd0a622344467918723ca472a13ec3190691040e13e864e8203175428f400982060024080520da41a48ba94ec2bb0df14a6e17480ff050202ac0785297816609fa034c06902054676306919ca51f169c2d68ae8a3bb136c8ee5289881e0f2293ec4f908ad49ee03792f4a38347047ca5273a6464592938d1e51ac948369068530a2cb01048b246618cc21112935d2f725ba10c291fc5310d5e134c91f52698cd6114a92fc66b23e949161f281dca47f194422952318a3e132c912c0b501dd488618d8168a4371a549aa5219914622e2909c35901462ada908c1db0bf611428d2c04f00f64692907c07b1f3947b6335934ea3ab10340f651d39ac6176a8e6c4dd0885472e9798442a39345fc97151c1a41e4b8a8dfd2e30cae01144809187088946768ce8d649f2b01ac7ca51b98d0a08b28d7c8a30a6546b634e846aa34b11ac319934ea33b48342994d6780d60ad46b3822ca31f4b7479e516589ba4772036c06d22c945368a68d64a31b175428e517b819e00ca8b8c817085545b62fb81daa2d30b0c07f92a7045945966b28691056a453646586ab045944ae436861a9f033e047c5846f1f093e0624184771f013f6620a81ea9f7310340f54f9f8d4a11aa7cec69708d53e6e8ae92bc9f3310cc8f64f978d4649127c9c06324413e2603892ba9f0701ac9544f7b80ca4a7a7bac20124e121163428844853b1a2414e46d780e61b5a7b8c3dd251124de7ec8fb89257080c8ce491f8f9644aa009c4330025245e0308f94922b019497d491188664b2247ec073265d12e603984b891f31e8491248f783fa46fa477c7c123a51fa63f491ce91db18148ea48eb90164632469c5fb22d91f5e3e087d6841b07f4106420b83fa082a108c1fd0421074e0e681d2888310bc2204447885e111a230c38b22c908a60ff8228886310c4230422d83fe08b2115c1ff04551fce3e187f28feb1f0c3fa47f18f861fc2459c7c122f51f4e3e087d288c710c423147d58f821f523fbc7c30fed02be45980ae913322cc44c484f9166213a466c8f911ed22a647c88cc906722a441948c991de232241ec9151079223648f888c914324ac4504835925620d22e6c9370b99224649b889090ab244442a48a3922e234a429c91710a518c647e86308b9b23ac2e648a191da17321d9c8a3076520d645083b2815f20d40574f51810a4a8a79ec07326110e1621a8384926b11fc49a4f11840649ca755c20124f9083e32f820e9c8b10e490d4d698f8e4a3a6b2c073246124963e291ca924710cc8e44913880a45c2482c7c72399231e21991c0893f021424f47598f921d6213fc20504fd1ff63e387fc8fff1f1c3ff48018f8e2002111c20104451146219845088af10cc22b46c98f961b223f3c7c50fcd1f963e287e48fc71f143f1446b886a11aa191c2070645158e21c85628fd71f143f547f987be4532229c43308a51e2e350921281e71f1c07942ad810e) (ReplayFast.packedGroup 6 0x3f7441591a3001245a484f920b243f090c7d4520b8cca47048e1c24d20c945a641688a30a1e43a424d853109a6231a060c0090a1e43a40058e9103aa030401a803b007a3ea484f866d1f33126c9a741d580163a44248848725b64402060c585204e445c004850f21d2020421a800b1d2202344158829105a461c8a2888111460b447ee820301823c1c058805103aa00cc0b18f6c8183030402b80591f52473484f40c18a62134c26e909f0cd603020eac189222e161481382d11fba080c004850f21d2020434b8435016201440ea919b0066090c0b2831f049a3e641c083b5077e0a9429884d301e93e6670981d710bb14542ed42d18d16470a0eac0510b0a409c88b80091c260abc176828110ba075416892b883ab075402880b1010210d48b5890f82f200ca42ec10f24f1002679b800b1d2216148138127222e21747838009006a000c01d803d00723ea484f8f4b0cda0c5c880890f105202442368491002643a2487c00b1d22049c15d8061121d23ee19593008013161481391170576002c748812700c23e6441488fb001121760058e910b0a409c09391170576018401b80ad10ba3e66005808b1d21161688b800b1d224aec9578f0704aa097c1248fa920ca3f743458f990b0a3cdc056811f22d11616236800b1d22161486580811f3a143c2b890e9090e124484f9101062e1f749568f4a8b0b11b40058e91006e4aec709847b08fe11d48749101213e0c5c7a58329110a022c41588292346451410888d50cc63db488c88c709da13942c28f9a9f33445c1248fdd00163a449578f07006e4aec7cc90e9243e3cdc28790cb0262482a92fc6650885482e88b868b0016482c748521f8d1600dc08f925e9f33445c1248fdd0d16097c83282551f52002c74892af1e0e00dc95d813525fe4b1c046921f219620ac7b691870fba473484f866b1f32072a980c66304214bfe236800b1d224abc78380372576445c09a808d1056461c8e692ff213d473633291cca5ff126c86592fd8d124b1e01b81352479133626686c8a57b0c641c052bb80163a4403282491fb94ae67ee868b04594abe88b82491fba1a2c0058e9100ca09547d4803b255e4ae411682c31e6e143c865806925e14ae60058e91007621ac959808f011601a495c90ca80d3002c748806908ea015484f52b980163a4428781251e6d4abe0058e9121d24abc2368487213e01548f652afa22e09247ee868b00163a4403282551f5200ec12f906521d2023c414882d228a228c46a8f6d24e2432c3ee9101027e183429952a9a5664a6e09f808ca4e71a2c032812924bf0b0c0468f89a43a08b2442c00b02623a4242ec90f1051030624d845280d3002c748846d08f611d47c4400b801601a40e09064812711e435740698016024c0db8f6d00d2497c84f40698126096c7d486650016093c7ee806911aa21948d191c1018112de20191348127002c88687af22324b1484f8093219611cc42e409381263f7403c910d001649cc87484b70d4a3e7c287849f0ae23cdc7b681bd04823d2c7d4816101ee4abc008885690bb024c7ee910d00161ebc88c92c5213e221403481bd1e961abc48091a3238221728bfc44322fe1aba049c00b221a49cc87484b7037a3d2c88e861700d206dc7b680930ae216ea939d2731f524a6c1208fdca537002c3d79119258a427c034848525c623fc8a288d5257949ce034800b0f5e4464962909f090a4b8c48091a301ee03060de8f4a80d3002c034910d0cfe1a0c88b90cb0a3206dc0f34069818201a487440c1a5761a4434592ff219501a600580c1204e01a41278fdd0d221a2c86591170fba14647b68f3700de0d6415a822880d3219c95292bb0016030481386910d16432c88b87dd0a323db479b82b5025e01a201fc03f0512478a909c71d223947060228329042146ae2b8846291ab01bc1ac92f6910b002c32b8655213e4b1488c485d84823ea2422c19702d105de8d1817592021aba005c0a3001502ae45f88210421002e88080c1204e002c86580ab1f5205d401a804f0096012484f8f4b1e0e11c42b38289260905d688081750016432c939910d02ee11b423891ed213d05de88081750016432c0559273221a3ea40bb86650cc6427c88c84b3258505de939910d1f5205dc939910d1f5203048138325035e3d2c021821110ae451488e824f0e3a3f7488b84a580e61a448e142ef8ace11120bbc2ef213e011c25288bf104208440d781b502ed0bbe0609027096619ac1778aa7028604dc98090e8894b011c2228567258d0bbe13181af02ef41941948f4a81572174880400ba2020304813800b006a013c026804b0092427c7d48f4b1e0e0a9c2b38289260a129479b81211509002e0ba910101563cdc4228fdd0182409c0d781b51e96419420e9273221a096c2878fa921d2146419480430c1a050c88b82b70d160bbc065887f110a002c8d588d502ee16bc29948458182143c127842f8a321d02055c175220203e405584a7221a470442240ab836a4194055842e85d301ac15a8685019502ae060902700ee06d4832841d025606bc7a58e13049e3e7412d8fdd0b1e3ea403582b50652010c9a392fb0c461a2c108911710ae216c28988fb1102176c07f80ab015a3c1a055c2e9050203fc055929b0bf603b2422c8451fb9470623691c088bf13c4874417582ea117a7c4d0e9213e)) (q (ReplayFast.packedGroup 6 0x1d4600580911d21163e0048e130e02176c911875125450046043800900163a447098f9f0e1a15c429885db055a233c46b858f06aa004441992c11ed9221600484c9105e409c0058e91006e0234442882d09a6228c88e87230a6243a2264c00900161324748488580163a4401b808d1056468c4218fa9047e0a7c832849925e5210e32c803e908319e402d8456905f002c748909f091a00f4046882d2566228c48192e30d06432c004911d0e4643a484f800b1d221234354882f1f5208fc83287af223219dc21a870d0e021c242898533055a488c30391d70fb61db425b8818905f0024005820904de1c341cf82ac903f002437ad213221918d644082ec8c571a0c240803b0cb2059a314c27f07911896249848121d2143486544c9892603ee28690e8815f4b3c00440ad8c8a18d43b74009a22e002488680ad01f63ea426480ad015e3c1c0058e9112064acc2c244ed8cb219fc0bb803e8993196442142b9806e018496c40fb8572440431292b3120602b40578f07222e0024886867f00163a4497186af01f6427c32890e900b64b1c27690ca857318944149145222e0024886800b1d220ae47ee806505a2132215cc009221a1ecc15c4625815a02bc783800b1d221616098809089db4a849a744c9a04e1ecc128906481f702b488b8009221a19fc35792e30ca2427c25480fa82cf4b9404640ad801244340568f6d09923ea432c81668993002c748846d00124434246909f02e719e407dc05b269d02b60578f07001244340058e91092643a424090cb092a44044429117093e1a942878fdd1e6e019416180ad01f648e20b3c0af1e0e002c7488885006e018c045800b1d220024886848d213e125488084812196124c874846d015e3c1c01b8e13105620a48d191450422059c0b984c90a12057a264c4ed245a248c33a8f4b065e44620b3c009221a445c043808102cd05ce0058e910012443424090cb092643a423691171f3e143c0b3cfdd24723cda0afc5830bb502be004910d00163a44057846d09261234874909f01ff015497040afa22e0024886867f00163a440578fa90cb203fc0328fdd02be091481386af12064acc9ab415f80160024057906504de002c74880ff00c23cdc05880651fba080c0318f6d00be002488680af1f5219642c290cb086a445c33f82c9055a068c02a8051213e3d2c97191a7238103fe004910d015e3ea432c80ff222e19fc00592e71d2102be07f800b1d2202bc79b8061011e02bc79b91170012443433f8829256649f44858903204e1abc312929c815f02bc0298585219610d41008081016200cc0af91691e9603fc0058e911c26143c28a84c9204e0a649329279039e17ec27e885d1d56059c1928f6d00c6023c0b98841105d1326004850f05be1d02057c0530b0a432c21a8201010202c401980f901fe02f488b8009221a19fc0058e911c2604740a5814921d2409c04892b312064b8c357909f0ca202bc0318f6d02ce487a057d1170012443433f800b1d22024495989030d5e18ac3148625105a228c414890b1056057c70780af103d0ae611f9064815f1be429885330dea0ae415984c90c161fd40578940a2d3014c10080ff0b0a432c21a91170012443433f800b1d224a6479b80b1010200cc0b18f6d00c6473404692b312064a9c97186af213e19548b49118a54f002c74880530b0a432c21a820125323cdc04080b10066058c7b6806301fe4734046882d114605942c290cb1c26143c42e90e903ae14c42699242a39b4734964529980a603fc9539299204d4a9e0058e9100c2445c004910d0cfe0aec093808d105a4acc440890305da4b8c3578281213e1954755834722314a660058e9100c203fc93e8125011949f60058e9100c2002488691171052451411e8fdd24730b0c8dc40ff8b0a432c004910d222e002c7488e13000200d4001803b007a00e47d4909f1e9619e48e190e9239a48e479b927d047a3f7416180ff254e46e293ed11700163a4481382bb01fe4a944168090a47319e405880812362059490fd27d10b9482e7ba80eca39b002c09f8e90a387125c00951698cf20d1c22b80e3044516160058e9100ce445c004910d0cfe161402a909f22ab195c91a4585a22e002c74880670012443433f922f0b0a43a40058e9100ce232c419808f00163a4401d803d1f52427c33c84f108ad16160058e9100ce445c004910d0cfe063c09f922f0ca2195c462909f114614c42698456831f19fc91a400980163a442c29027027a0022034c66b0956004a004c585204e445c0058e910012432c033818f00d211fc23a8f072202427c01b83171e9645544158829234645141688fdd04863ea4144820b0652470a8aac00b1d223c1c01b808a831f445c00490cb0b0a409c0c7923f1fb9063e88b800921961a240058e91048648e47d440c180b24b0a009c05500250026004800b1d22143c87480c10002018c0328f6d1fba1f748808491012220ac8b491872346427c90f850f21d2002c74887dd220212441018081086a47349058f071e9602c48aa40c18b0a409c88b80090a1e43a4040869700163a440608f4b0072022c414882d228a004444082d11fba4ab423692990922121c2b89101213e1f743358f6d02c2063c1aa934f2336015402d82af1e0e3ea414482eca55b445c2c2902700163a440608f4b0072022c414914505a2) (q (ReplayFast.packedGroup 6 0x31827eec5450c3d3ea62da861c9f330e9c2154f6d8ec232b27a9c5b50c353d2e3ae875f18593cde37391889e1324c4783c8cd0c1d3a4640f875d127244e48f34e498bd222ca1a0c3410ed9042e208810a9c83475c3b74e3f927244e44594e1386a238461e182a49c1f0efc15249178bd21d743e948cf8eba1fe2442c7b910df208c49d48538bee4912417c7850fe9207e1ff877f0fe91d4e18a889e8ea30f542f380c90dfb05bc0e9410b821607aa37ac3a7061610aa35bd1730fe91986411892c8c4b239c49f451781be077a27cc23105a913ae3688f08895717dc0ef44a788060e7421342c18582129c03980711c7d129e1608e4900de3902160c06300ca019c7a942b980ca11fc348808f240e10c201fc665007d075e253920e83ab01848d9400b80a2061c0eb85da801301f489e400385820ae40058e91000600d401d803d1f52427c336934e800712ac00480030a32432c0058e910a2243a423d81d5253512ae004800305821464865800b1d221444874847b0a2e075415c8e13105620a48c391a323ca35949178fdd0c46080c03f8249048609348138fa920ca00fc01d88fb23c60844783911905020ca40588f4b00a24b0c84f844309a603d40eb915d0bb6059401942c183aa0ae4001800b1d2211b41608433093612bc8659101095620ac41491a323ca3594917845d1fba188c2ba820300fe0924121824d1eda409c7d49065007e00ec1088f07065202c402a913d1e9512ae15c82c1095643a423681d500163a4494d82b9058212ac874846d00163a4401d8fa904aa409c264c1410121117e03e816323610ece348822c858311b40058e91213e00f416090270572000c1248fdd03aa00240058e910a324bc486542c180163a4484f803d05721adc23681d50006002428885190a2e43a48658141011a48f441586230d22461c8d184431fba134c26e8243049a3c1c7d490650162478c10888fb23820a0419291191e961dbc02891d703ae03d20eac0090006002c0ea8e908573000c004800b1d220ae40eac06703a90ae6001800903aa4434341800b1d2212041608035007a427c01c8f4b006e3c1c91782b91f52002c748910d0902232c41983b304a2409c00593571d210ece15c8fa90cf24434001800b1c2641943d79119068e088c14c826d00fe02c421982010066059496588408583002c748910d09021a0c91b82c085a701fc16942c18016023c74842b980163a4488682c121961204341803b0006002428882b88583000c28c8008857b0b1c43d83b2857343a409f923c83ab146486540fb8ad21982057c57106aa49aa008c6790952004a001c1e701f6002c7488f3700c2000c84f803d119e023441688531056461c0578163036644049689119057a0ae400881f7015e073c16081868023002c7488003213e00f407d8f3700c2233c046882923ca00440ea8fdc85730af407d800b1d223cdc0308003213e00f4467808d1056468c057832505710b060058e910006427c01e80fb1e6e0184467808d1056461c22191a3015e015c0288fa91e0e03248f141d58c1a075487442bd81f6002c7488f3700c2000c84f803d119e0234414914500223f7431186650cae4bec7d4910d04aa409a15cc211068e3ea20eac0090a1a207a07dc00900163a44001909f08ea432c24380fa800702bc0088fdd00163a4479b80611c1e384415c8f0703aa440418b910d00063ea401d82bd0ea60234236849308be248a15ec65900761a14030882b1052468c8a288f70422245c8dc92f7062a0f5415e82c101fb227c4378292800700447ee80af00b207548808317221a1a1415c8f0700163a4479b80610cf22104264934f09e2432c23690e91aca04a4462923d254a000c07e41d585723c1c0578f3700163a44275910d00d243a409481d50ea213e4275910c89f320a48f282b91e0e02bc02c80111fba19ac03490e903aa35947cc90ca89d70ae478380af00b21ecc3d69065223219d437e845709f213ac8eb42b9815e016437a910d05724b0c88c86250f5a4402312c6f5221a02bc02c82b9258644640058e911e6e047c01b806100124d3c33c8fa9105e20ac312808c905f002c7488037234623ec0df9064857300447ee800b1d223cdc23682b91052479441791010932207a417c6f5221a11b43d9906500223f740058e911e6e1bd48868685057220a48a28915204e4acc48188850d5d1bd679b800b1d22047c01b80af00223f7418b91010dea432c348847f24791bd6057866b00b23e62057cf4b00163a440088fdd00723cdc03086f50c4620bc8748129011620a48a292fb015e409a37ac6f521d220be7a580090e4e1c7c813882f22191bd67a5800b1d2200447ee80391e6e01840048129011620a4959914512061bd48138721221a1a1488bc4930d5d1bd60088fdd1e6e00247ca86f4919f1d4c79b48858cb209447d4482f80223f740058e9100723cdc030812710723e5240fcd6521951d4e00581251d210c8e3a983228b1f015422844c989324d3a008c00b1d223cdc0579027024e018440f882f0022432c3158fa9047e4194979800b1d2201843158fa900b619e434184811082134c9a784a9241a43a2008c82f110a3c1c02a80110992440424c84508993004441788851e0e01543d6924b223100464428f07099220bc21984d309e213ac27c90e90022112424c858f2201) (ReplayFast.packedGroup 6 0x16c90553f3a7e24fca1b6c47306d94a5e3489296903b11e440e53f78d0a4c0a9cec47f273924d623f89349d23180c748418f88f2063a049c68301253dd602c8f74a6eb19d49ba4307880e0c1a8acc60122b14f3e33193cea767019c9d945058bf2141288cc3eb223144361f4910c8a0f1254283523980ca48e2177c04505dd4bee03592fa905f0ffc41753d98be64f6292fc04724bd0ece03983b2a6170f9c985468789161a1a07dc04501f51f5e1ee87d6a40f17d490351bb8b1646ea9fac68905761af437c5059a0b21e843d487a720ad13a633984e8a7a719d49e953658bfa4d927cfc0871f3d3aae02d8eaaa7e703cc6b4914b0d361e6a9f8c40726f14fbe0ef938d01e149be118926e905f181441753ed899614dc28f5375a45a17ec9ba53eb8822046c0f6490f87de243a9f4c0df12654b86406890489ef1054086880325c213da8eac1ab23a94f9e2f985370c314f9689b87f70fe617141b0889ea7c7147c2e88618860f0c1c214518b9026462a9f0c10d03d545662d0915889f3102c27c53df833610341be53dd8e1203ca1dbc3c3076e432a708c3e91c220d2a9edc3d3122d4f6626585370a054f5e2fd81de8dd71bac49253d58a7222da27bc41503d913a602982a104450ebe27484f70bb50db601e86570d06023c4158829230e479422285a327490dae1b683af06d53c4678881e8a7a7016422b5297a52e4b7446a53d18b0e1e629e7c32f04214f36192876c903b01cc0c7422d903a08b29e5c3a704c9460633291808157199402380aaa793070413353c787020ab231ac12b0c694536039914ca303011c8c0429d80e60a72055c0fb065e02aa9e2c0470cca478a9e1c6e901dd48ce0139232a303110c8c091e2a29b1a448a653bf8ce201549df53c1854209a29dfc4fb08ad4ef624b93bb89de0a7a9dcc67124594ede45f93b5906602427c9c68f1f254ece23a922ea76319940239215a42a478a9d7c065011945962429164a73f17c41ef87d485db21fc17652fd88f64bf237dc2b70df60b4201fc0470cca4ebc01f44ad8ce2013c256939ea75f460422153ad886a14729d5c4350a352b4e5698a6d01922a029d4c51905ad4d761d282649073019441c82d0a47b1a2491e520980ae4d7249ac067241224d29d3c9670b42258a9d1c671274518ae033862aa74b019c21853a389de48b29d0c67109524e7e2778452a73b019c047539b86aa3cf29ccc63d0dd918c6410863082cf019c32984810d06059a9cbc4e1091a110a363c4430d8e023243fd1a310fd4e5621a85228937127424d8268a72705dc47b539184620e7c136538f8db61b84327538da2fa0144997538b8a96112c26241a9834a06a401953898c061f0c0e685e511414d761a3935ca70f10cc21b84fca70b1b7c36c864ea7071d943b3864ea70310340d581e8a6ff18043018ca0a6fb18fc319876ea49745f42fe83f303ba014422b924b0dbe1faa9bdc19d03cd4de60ce81e8a6ef0fcc0ee917d00a205e450a8a171916035c01941a7881a069c0f245058dca14129bac67501824d3c07381e0a6e717542cc53718a724ce29b7c98503e2255a9b6d07f1cee11d4855536b8e2e0b5a9b4c6330c7a1bb43a0536782be147290ed21d25ed4d961f987e6a59f17f4967532f8bfa4cba9b1c181069d4d5e1e782e126ad4d86051935f861e05729aec67704454cf62fe933c85bb0c3c0ad42d985ba0efc16c493387d624ca9acc08108d54d5e1398292a6ab1b9427e5351a3ae158a9a6c77506fd4d2e1c8838f18214d260cf81c890df1fd44379101872244029a3c77d25854cfe2fb9152a67b060499753318bea201c30f532f87e6077295dc5f525754cae07081daa6531024407930ea64f205c95153258bea4a42991c5e311653db63af8f6c9ee309cc1718f70a637157c0b442f9880a0be298bc23107054c5629b861aa6270f9c8c453118b9e1662987c3e10746109a986c5f51fb94ae695c892ca61710244048426a613134405d49338302076217ec40505f9213e1ed87510ec6213c49987d6914f1f0c3bf8315114e1fd2983c77d260b24743fc53018f7221bc3fa52ff861a45c2193c32703a54bce2fb929086f315342f98378a5e308c416b52e790264b96186842aa5c31e2c29052db8bbe16b430752d98cee19cc3f552d7880a0bfc21442fd85fa44d23ebc6d10bda1f5a967c3f3231123be2f688eea5971b7c2738e40a593132c27e52c78b461d743dc52c38ab6168c2c052bb90224a4295cc8dd0add1b7637186dd0c9d4abe04d815ca55b0fec8d3c605234d4a9e3ad87f8a54b0fec3fa52a38a861882950c3e322dd1b0e20186c2821f043c16a5299919a248293ec603103d49ae18492d691b3156c2d1877d0ade23643fa51b18146070a2a7c3f12361036e2a7925c81a3036c068524f84260d22068c0d10065135626a856aa46f19c49a7521f91221e0423048dfa2c61f4a413c82711bd484e18a920f8ec644f2906d24f0fe9243e2fb890ea40f201c30e490fa25a077402880d5121d479e18a913d87b244f28d8c5f5236147362a1861a8a2f0fbc28b51c1a26e1fda8dcc70d05ad46ce42788dea363204479b51a78efa1fd228bc5f70a2d45a649388b2a27b0cd4446911d925a1f4a88cc18106994436109834aa2031d843dc50e988d2193a865c2130549427e1d39170a0cb151431050278efe))))) (q (q (q (ReplayFast.packedGroup 6 0x549e3b694ed20555496204930ea9df19dc3b554eda9da53bc62454ed8ebe53b2a91ceab044619cc27e5521a0a23d542be903caa3f0394a8ec17f03b139368ef8e2d026e3932a8dc99703de2872a8cc99903de287aa8bc1b503d1502e8ae940b0bb5545628c85110975542e59581ef184921de5b881ef194516f61d28219013a0992148c31507ae073413983fd058e0af443b88790b7a2124438889503a60a441948368a9bb04f474c46fd87ae1bf28b4d32f02f2542c7dc46fd8bd61bf218fd4dd22d1076e2fd817f03b506560ca831eaa27450c417551187a60e2c7249157a2ae47a2a87c40703d154361e6833483b7039c0ed550ba71a0452a30d1370f86518408b550987a61f52a6ec3d90b8b44dca6e85c5103d523e8fc948f006547c635091f0aa0f156c21e856aaa0b0e9c973550384e60f5441a550187ca4952a7fc5bf0fa9234e8b585fb11a6132c8af945c8dd70fc437554fd84620e7c9ef54fb8a2222daa7cc1b703d153de33a876ea9eb1c24a0454f38f02168c3dc54f187fa1d4aa77c761199953b63ae8c40a4df53b49378c24a9db0e441c68c56a9d70c5419944f389e64572a42c77f290953a6014801b01dd537618a94dca9cf1d1c288873ea9cb085404e826ea9c708041018266a98f05bca6354e1842a03a415354df809203ba8b7c40722dd53763e1877f022d536e37287e28a0b10cc21b94b70a09536649c91a6a9af1d3c3cb54d582de1d8419a54d38d2e193aa51c5f90dca132ca5154d1900a4f72880c5a3220149be1c78c168d8b1d3c9be879689f313e41e1926e863f0c7c93742cf859e1b12928c3ff0f0a494441754cfa2ce53368b991a6a9971c84079520f8be205bc90754c98cd21daaa63c84b06695316015801d01dd530e029805106915306a5f948518f552fe3bf878119a952f63bf8884846719641084103a2ba0bec208919505b208cc08154bb8042005c07854b98f3241b2a5bc02d003e03b2a24c219289151ee02683488e27242c37c453582364fac2658713059a147ca3d85350f150a1e14387d0a96b19b4334834e85b3046c16c463d8c8a18f43cd5285840a080c16b4295a50a0a52762cec51dff3b2c3d78efe9d8b1e943d08ec4a8231f24a08521980a2014c1a74e378bf21b949ea452fa43214ba091c1231c6e047c0948eb8a9671d3c8bb8768a96318942bf545da2ba5172874c51f0a42133c8744a3d947a28fc01954af91ca1602a56c5390ee5525e1a48677069906161f58185069e014c0ec5495899614e428f8701292d500e18c9402a83b5074a568be69153132ca4a487587ba245a2e5c26704de01e48cd44e384e64ff2149c29301fa21d42e588a909c552ae2fc94aaa95b0b941718b9aa9571b943f5544d8306513208bc3fd226e224408b889ea9271024a4954a983d2044c0d454a784ca09bca52c6992335528e45b84fd2943015493c549f83d21c24265853928121e2c28d549d89b6497a9fec3dd0fae4a149fe5133880e44caa4dc6a10f2d52661fe840118f518a635187968173176405c84cf0c51525e29c851f0e0a193c9c794958cea13f2266c6ff0999524e406944a90071a4c401549180a2491a179c27705e60a92a47c19903cd0cee1e1833b05490ce63e28338a91b101c21342d98e1a0b62a45d1f903cd52262338520a90f1b74a12864ea90b1df463a548388e639a2a40c31906f94f0e9e182a2906f20dc0f4547f87d2061407281d8a8fb249c74dd137105d38de71b8e9b026a3c5a091ce371c52048c726547b8996148a401c695100551e6232851aa8ef24e441754758d2a1e5aa39c5630bb551c620091a6a8ab07a4a2a81eaa8df101c89a546d84de099c03c9260a8d7159481d5195882246523c8c40f0f22518a8c6d18d0b2d51a620a892aa8cf0f0c1a8546587a61f4aa31c709100551862e287f4a32b1c348ca545f877a0c6ca2ed1f903d5045e08b87f2a8b70b4c28d44cd8db61332a2cc21328af0c141535455832647e2a29c6cb0525508ea11859687630ec41a4545188ca12f2362c6c5016d513e3ed915d2705513610c834e8e23104c38882d70d465022155c0bd0555512e3848800a893060c1a449258dca2492a23c07500fa0712a22c70d02364dc2a21c19d27d5465e3899196a8831ba4921434583320d12a1fd3590a3d50f6365875b1c2150ee109826687630c4c44f411787620afc1b34115822e0452a1cc21f03060d3aa1bc769069550d6155873105451b8e1f486e304420aaaa19c769069905f60be818500654fe635c93f8a86319dc3b451bf8ad246fa495c92b285f01fc0f543b98406193a081c3c30772040aa16c3c307720d2aa15c17b00654e5621b93948eb30c743ac5429937626f432754278bda17c45af51978826046c8cb5425899e1b22a11c5d50a355086350879aa83f0154262541783ba505c0ef4103a2d6040c1e4541d85ca0b9c5be541b80a649e2a0cd13927b5505e02880f0a82b077c0ee805124c9504e1098268a8230c741e4540f8c6e18cc3cd540d863a0d429d5c43727550ce61f48338a8171d543274ec382463b0a05bc0b704fd0ce615283390791502620a8802a7fb1b449fe540786ea07a2a02c535116d500e20683c8a8030c1410983b706914ffe10d826ea7fb031c14953fb8e021c1432753f9860a02a4383c21304dd1c0e38187070c9d472e23791caa417) (ReplayFast.packedGroup 6 0x17f43f54e4d874a078c392871d280612dc7265403874a078c392871d0142181c40c83ed24c60b3ca018e4d85a609b2709ce130bfa10e4726555b8bb2146aa9cc3df17393d167a281d11dd950e6246907c8b2b10e432586410f2e1652a16c72904d9432e1df90ca82fb05f40ee433b8a5a149ca16421f87d2087ca1c833b0691527e21c864b0c821e5c2ce5219a432422c23a90b6a8570814152542188e639aa90cc481091a41c23c4c5e10bbe322a17cd21924c9078e17c8607293e1f141f683a503c61cdc39d892b0f11078e8a5811902360e941dc87890e6a09b4137919b043219040f14789a75650aca1081c3033a16ea0c8c55f0f1106360c8818ca95352a458182e515f952a617382e31629527e050860710325206186946ea71f1a949c754738bc2177c56f542d94de07cc563542ba7561332a03c28b05123bba9ccd46f10314d462fe917d01624fba969c66f25a61bb2906c6690cda0d2a17cc0a10c0e14fc35c82f9060a084c3a0826f0dce0dbe1d0881885f314fc35c9407098612fc92d82f9061a0284303881907da0e942db933d26a20164a24913b2296070c1898225031250ac9bf939901721dfc1ff920d06dd50ae0fa81f314d229cc53c838f24a14d4693c9350a84313340e55407886a0be417d830d0d720284303881924c60fb41d2914b055a44ec135820103c713340f181c2a7332b440f88b4c85f31ae429f82f9097e4e641d0826f045e21029ccc53f0d720be425f87410142181c40c939925110c6e5468aa105c22b4217cc6b906360e8413683e1096e0be4156431b8c0e028429f86b90e821454232843510320fb43ef87d906360e941dc84cd069950162f285e10bbe2d6a9ccc219074a09ba9c5c77f16710cee1f4833a947717842ef8a3aa6a30fb494487eb280a1d9c22b51df803a007c1f68e4da7061faa714ce4d23be04e40a18e2883c7044c1a281e322d548862f285df14e10ce62fc84fc84ff007410f833904f64e0c13f431b86364882944c6df0dca115a910c3c5063a51ca8ddc5fb09f9449640c8e130bfa4d443f54e139032498c2fe85da89ef105427b81e892570804101826a908b1a8c9668f10877308041dc44f7882a50249bc914b09ee54e2401c453003a193a3c8c78f12ae272c17189aa8f1f1e3c4a582e1128d1e3e17382e51345037606e80328c9318ec32486ec8f130c6c42247558c664e6231ec63d158a07c45a0463d83ea07cc53645ff8a5631fa2c8d409082a1e2c0f444f78c9a190c3cd40a78bc617942ef8b6681431c24050854709ee02842a38591061e029c0ad4591821a02822b0c05128550ee61018264875f42a486a84811ce909fe1f48e1280bb060c02e40a19fb2181c13f8805014214e42ff87090a161f1c20a940903d2176c8af87550b22158a050c0a11fb10d0e3e38319251102e655a81f1166102861d787370e124eac40284152812046c1dc851b0baa028418280b9068624ac1d2826b013a15842c6c1af03d11586089834f0e9e1da431d91f9068a48821a1c709281210549d586070f220c64a0385bb03364f7c1018247099a071a05cc5d5023610549d58201043247e418d80b90686064c0b444cd830605ec8fc40a18e12146c26591250236502420a93ab0896133449580a108ae18eca54940e814302841d2913a899b210420a8789280e1e3c266834f0cea556a266c1190226016422b863b034607a2225c0a9097d112633a876887731c24a048415075e1cdc398827f100a1f1c2c6949f060a1f1c384841528121634350851510061274224844b111e0c14384947928120464089811b082a4eac1dc9421125618f432680b723f2504426683a504d513361a181930ac10ee620a8789280e46eca16826b099a0ee28ddc201047a068ca404803a8121054280927900a602849c591f7243209ac8dd81e88b1b145430385ff10ba16343aa915f0ac50ebe38488030996146c20a9409075e164c0f45555876e0e9488643af8e12200c265851b01025024350846b023610549d587c72abe24ac3cd87552aaa1ca41d7956511b647dc136556581521312ab1d28f03ea55862d385ad1929557ea0486a1082a1e24a0383192aaa4e3c10193deaabb491c15382a500a2519a401c4150f8e200c1f4916b2296046c4958709275616f4a2a555986365562401c4152296046c3848119022620149d593791005556e327876904020d3a2c6c58d10b9200e20a892b281218f4a0786ed0e82200c3cd864d063a1d542de8033068a55660bd8168aaaf06742db8596aaab1ae43a055538a562d0aaa8ca9705c22a0aaa7c2e317c955362f185e1192150ee1d2943aaa9716b42d88ad4aa930fac137826d04320ab429185d109ce0782a1bc63f0c661da29ebc201040e50da9aec21326b9038607093d6a86f193431d9436aa8f3aec1478f76aa8b00dc0998166a84314fca3c94210a35550e2f185e10bbe32f2aa0c5cf02d154fe2ea8522aa7b0d343a79432aa770f3c1e98a8aa92f1cd41345433a92e50ca13fd14b1fb2044c1f587c7082a234c0f491930e1250248b5953104fe51fca9cc19d28aa192c320879a84ff10540f4940907d620140ce89332252503c078827f28221da41d28184aa6f04349bd514387f6450c8d355358c9618e43b75533881a4f82a98c10d1fb154be20393e0aa5b1d6c3f3552b862a540aa94c7a32055)) (q (ReplayFast.packedGroup 6 0xb5c70182b72b1b02a45e95579886a36146d887cb078e17643e483c10ba60f141008679093a47c43278e0706fe1a741ad82d71c060adc5e955778f9617642e982012aee10d4ac6867923e255e2ac6d58d1af636a434292e2ab1b10d43e585d90f92174c100958d23e2193c34e958f0f523742ac7c89b0f523862ac6c6730cee561c342958b8f5e362aac3d3032b0b1ebc7065577aaee5614ac395898d061a146bf5587a6064b8c6e387171ba556163e587c9040210cc33c864f0d3655e2ac1cd7b2b031ea46c65579aaf255fe3d987a71b7555e6abc8daf1b764b14abec7a11b6d55e63d795792af71ea46fe5579a58a1ea470e5577aaee36ac6ee889b0f5e1ecc6df8ddf258a375aabbc6832aee36d498187af1c16385cabc8dc9258a1ecc6fb55798cae024c6f5872f1c3555de341889b0d5e1954abb923f1af955de91f8d7b1b161ecc9628d82aaeb37646e2847519e555ce32b86551b9515260b98549108155c634892fb228f451c9e2452fa93a136c2974edb9dd211cc76d487f90fe0baaab7c28b23c555b6ab6847308fa3b4aab6cecf09123b7a174c12b05d155ae03582b504593ab61458eacaad3478cab3c87f05e108b6342822caacb17cc94843ab87c60c2421442dd81460b72163c3ab058d557eaaf95651ce544162889104a913522485a907b090643027fdd01f201211c47fd5565a0f6122c860555faabe3a1c23a9094aabf11c423f8e66a3df01cc15b82d123de0baaa44d489212a11bc86f548988b211dca44483b806e20eaaaec03b011948a63489228aa93411c238903aaa7340f42389030a913422423890b4a90f428423890cc88c747942314fe39fd615947f1546ba0b651ac8354fc59f9a11c47e25465800a43c419590529f0f3e442388f86a30b17c430791850ff11f3e29e861a89b32474a3243ad8b5a1d742f687c10ab6180496d88f111e620c489c856b0fa61f3c1d684d90b99513e18083e30d8551361f38813124950b68a58a6892430e2c20f48e791ce2482a13c6b30e8150861c89142a57339243b192b886db019c1b6539d80764e72874c3d121d106561cf8194a81b0e94a2653e587ca52329e7c5e3284d4eb602193ce860f0f8c183539987fe4f929bbc5fd26ed236630288d8914f0ffc45341a380fa068a437c3fb10dd4e3e1ff8bd084ff162413f530987f60fe41fb8bdea59b10d4101938ea513397c2428e80a48f436c84884871d0947561ee87d2a26710dc9d650e987b654e22d2c5a5145e168451645a58b4a16ac522410382060c3c0818f2b8a8e3936086815a832305ec0c84e3d93221d744ce4e2d827e04b471e4e279cfa04947954e13959e2b1c4778a7e9c23048c0938121025e38b2454c5d90a3d144e0a0813b1c4d133e18684b684ff021423542218042005c07641e38d4a193a0e3c05508a5040e267871d0e4a040c30380a103c6071c383872507d21c5ca1587010e0a1c8c936926310325574a2785cf0bfa17e44609247086a08849fd839927a21d620e3c27f099e1c9408183e90e2e50ac38087050e46078c050860724da498c40c88a92aba513c2e785fd1182491c21a822127f6071c3ac427f899e1c7439286070142078c08187170e0a1c0439184c50986144c13f83e924920fa4a15926310325574a2785f91c2109fe1f4942b24da2064709827e84f7193c13d9486899f078c93681e30206393426785210e761cd438350cba4321d92726c1030c0e028440c86e703c60fa426785230a42174439d91df067e0a943b3c3bf03d51d9672f94211d01133e08186070142206437381e307d2133c39d90cb03d5133e081860701422064373926303c6147c2e884cf23be0c1437383e90e8250ac34b944e889f18cc2354103874a040c39891330c0e02840f181030eca1c5c397851f0baa4e5429088190fb21d9c10186a5010e113c9c2878b0eb11d9e1d281030e6250b23b2c7170e5e147c2679371272a1ca4a4487670eca131439891330e2e1cbc2908fb927a2147c2ea939510321f643ac938503d6080427347658ce21bb43ec87648ecf49b4397871729124dc49ca872910321f643b284c50372079a3b2c3ed2512210400e8059281a4e120e3c78b03cd040e0f1810324da1c9439d851f099e17642e893950e6e0e9405086071032477c3b38765038e24aca2790e9291216ea0e3c6070142078c081926d10321c9439d851f0ba2477c3b384cf0a424dc49ca8737074a47548c98e4d125609ac89d81c6a3bf0fb43f551d5898a52248ef8456a24b180c95244e7877a0ed41a54103a8de0e9496687350e4614e40f180a10c0e040c137821907724e542734e4d855a47547cf41c787da174426887eb068a0d1c0e344e7803207ac0f383bf26120d12081c81907da498c39a826f04324ffc39185390bfa1fac3b2834702060784aa48e4d09ce475489252cd874a078c050860707724e6438e870d0e0a1c0413693ff28de2064931944f2aba173c4608435010e488c22792cd0eb14e661d283b903c60284303851f0a421d042e885d9099e1a5c9cc955d87da5572454c3ed0e021c1426585f929560ce445491df269d5576a2787ea9c9b00a400d80f09c23210470841e383c61c941d2871d0e0e3932a15c2012855491e1f4955c84ff0fa4219827f29560cfca15938284ff10cc1f48841054a491c1df805904fd384e7098818a807) (q (ReplayFast.packedGroup 6 0xf141e0837d0f8e19f41148d8519ca35fc6c684811a8620a48f293330861350e2408585011e340401c82991a6a4824ac5422980820b049cd825504521a6c7038cfb1aae3784240927b10d64acc68cc585011e1ebc68c80391c3a0a649048d4284530104160939b04aa0f141e0837d0d4e08a41ac8d4f1aa535568f280cc9a9f18cc3e487c50f5e1da46aa42298cfa095402092f710d221ac94a92b3119208a42b8957b1bb2353c67692c12afb11b424681731b7d55ee020843108da55dc240957982e655d2abbc46d008233cc239817319d54e6e020826d0d664e6a5efcbd90efa2f7a9d4cdd308ea33f29cdc201078a0f041be804104da19b48a687cb0f921104327826d0bae10d42ce83c507820df435c939b275255dc67d8de108ea3742abbc7c714020d6c1b28d4ca75333946bf84751af92806505877d14014e6e2eb84350b3a0f141e0837d0f8e27f45178a390f0a36ec6c683591aad4a069408cf11bae11d46e15281a50233ac23f8dbea50311c42458ceca29b1f243e39474913b22746e184851bc935966d7847d1b5522d645a8daa91fb23f46dd8d2f8f5e387247ec7a92af922d63d78dde913b12242478dc080830104250465b9b7a1ea47124041836e0102026d57f0cb5010612b804108da22743c5804d0cb62274020846d04ae1e2cabf804c8e7f1534931873e913b0104026846d02e606dc1c947938f2611e42428dbe8f2737542398dc08cb755ec6d74393872611cc23e8dc28727375c2448dbe84531f1c3cc404d8082095c129824104b61f1c6d88d851b3601346ec80730d2208a432d835506b6381c1c9869b1c060b4443588c923561e621c9c7c90f8e11041c9879e8cb736c43e487c50f8e1e4c32d91751c0e1e94a188e048cb7366c6c283c707820b5c70182b70cb51e4e6c28dd9078e0f041e2837f113a1e4c34d82d71c06366c15b8db107760f04211841d17ca16a40db8df2913b1f243e384410f2a0e4e6e2858b08e237ca114c25b048236140268dd904a6095c6d883c1078a0df46a984b906b221a444e8d9b1b621f241dd83c10f8a108c20e839318b20c943af94ef1c090136129825b1b3609046c28257045201346c28db11aa60d641e283c106fa0f1c45a851905ae196a45acd851b62354c1ac83c507820df41e388fc8453096c1208d8504ae36c4020846d04a60f1c1e083c50f16381c1bf835b045222d447ec2d50cb7366c6d883bb0782196a45ac22904b609046c282571b620104236878b1c0e0d6c1e283c106fe094c6cd83c70776146416b865b884610745e8422984a6096c6cd82411b0a013615b865a8083096c026804104523762020c04d04b6010412092711b0908a6026825b0082451412b8db1048236141298d9b116a354c3e487c711fa34ac15a806b25f608a491d867d06aa34bc70348fd84b609041298257009a366c21a8041228a36c46c287cb0bb2174c10085191c06143c34582b7045623f41ad91f11c0d23f63398740916b01bc25c835905a23764114865bab22380a026c04d09430f040f442178f2e3632026c24104a6095c020865b2aee24048c3804d0cfa1a142509588809b090412982570082196c8a287c90f8e013410b8f9525ee0d5445a88fd0d4234be2c9879e91fb47948a282d125ee0d5447e87c90f8e34bc3cf869b1aca3772697c5710b1610c43d98dd691fb1f243e38db50d361e7c2b88593086236aa45ac041228a0b4412b88b51a4236d428c92711b5522d6020914505a2479491d8d2f1c3214646b28de0842f0134120804123ca085c9178d7e842f090412b8d7b04a6010432d95771202461c10b95808943090421a87cb0f920804220864f1afa19dc6c580fb035e34d210bc4350f9617642e982010d42236c3c591f10882360c25086730cee35f46c08d87042e362a026c25b0482094c12b80410cb655dc4809187228a1f2c2ec85d30402000445a804d086a1a8446d878b23e2110425086730cee23f46c18d7d25a2362a47ecf9511fa34a469192d11a5923f6a8a8740809b090412b82530082196c026820111fa0eec1e08423083a0f040548a0f28a922d61208257116a23f4ac08073126f1ea46f048fd9b5601cc6bd48b58482095c47e81b7116a24da6a5c61b24c522d60db8d4b116a36ea6a5c1b706b61ecc6fe48fd8482095c12980410cb6451447e95831f2a34bc3d48d2091fb0f141e0824104ae0dfc12983c711fa4ea4ac648fd8482094c12b80410cb623f46c682b70a32386247ec257036e22d63d487a71b5d196e8a2865b1af1223e3d48da28cb7364493d8d4b0f8e1ea46d187b31b32236c2c58d9527361e62020c25704a6096c3e280411b3636443d78da10cee1ea44478da2808323fc45a82570482096cabb8db11b0a01046ec865b250223f46f981b71aa5196e12d824104ae23fcabb88b50082376432d914d1b09196e12d8e07008237641208d850f921f1c15b8e0312b60d548ba44418f961f2410084330cf2193a10bc65b0aca136c220404184b609046c2825704a61f2c1e385d90782174c10084352af23714ac78e0723e2236c32886730cee085c6f98e011c0a159496884410082134c26d8d0d1bce4ac425082d51a560ad45f6558f84b609041298257086a36c43e587c907820f14100877506fe563c32795938cee1e947025591856a1464695558f9b0a0d6c1e383c10d3a) (ReplayFast.packedGroup 6 0x1f1c100817d057210d432786771c0a141c2c987948a0f1e9470342b9886208a40be84411b0a0a6c0208dd92aea02bc70395931a8505f6283822908623614032804104da085c3e3867d0c8218cc6a186a10d36376470182b90f320d5497b886b256605f4686803702620a76020808d053311b4abc417d9c06376402080530532088c0be8d2b053a11b423d95750026379a0bec29900a60eec2e9820100fa02c40a4817d24f10ae62b8858b1be611fc15c829d006a00f401b80391a5637146868d3f00fa0a640a48f7524f1350e11484310536381c3e487c51a8510c635984309a7b1df4712466da696313c1c68c1c88630804336832d04aa141c14d821700821f2c3e484410c9e10c46df803d1a7a121c6ea87351bc534f63e487c7268a35fc6f0932110d64acc98c4431886200f423a8d3d1a920f141e0837f0f8e1ae451c877f13f935266d18d8d0d223dec71282b70e3a386269ec7c90f8e4d12505d18f245110c63e487c71afa1a442188dd10f2a1e5c2b8858b06aa4a0479e92dd274910c66be869107820f143ba932106b60dfc43588c90f8e282c033877d1ba610c423d87351b81141e114829b042e01041008cf304aa19b41968ced1a7a11042838cea9a7b3394348807319ce0f1c1e087c7078a1a54349837f19f60b5c67b923b06b60adc4358bdf119246aa283c43b065a33b467287c90f8e141c67d80af2502218e2c58794815f1a4403987c90f8e1e5405787968a0f33b4672835b12b633b42378cef0e6a33f2196c7cb0f9210d4a6942298536085c020832d10c6339467580411a7a33b43d98cf10b12141c3e487c7045134f6342847325c611cc03984a290c70cb402086a904da0a6c10b87c90f8a1ecc3d487af2862218a697c43523e1218e3e487c72ae637e470e8e211b16162c43180650f2a385c3508ddf031e1cec6f6432d85360cb46ab84578f661ebc6fc432d8cf20a6c3e487c5065a1ebc3b48d8a865b34f419684410cf20a6c3e487c51a5e1a6c3b4867900b6115c0b984a91a9235ee3d78dec9a93120493888ff0f5e385c97e93f71a2a13ec7064d2f865a34f414d8d491a5e355e33c87c90f8a1da26a4c48126a534f633c829b0f921f143b480411a431ebc67c432d8cf210cc020829b0f9617642e98201065a33b48f885078f5233ea196c0410d5209b419685071bb61cc46f14507865a0a6c02086a904da19e421987cb0bb2174c10091f10a0e1cc432d45078f52000a196c29b065a355c33c82010866174c3e585d923e21ea4abf8dfc865b0a6c02086a904da110433e82171afe01943d48de10d36377419688ff1206451495992f724720d54692807d1a42375c24a85070b0a024469e8d09023a0a64058920a9a431f1c2c58798865b21a49fb429b842e01046748d7b053636a42208d491b561a5c13684410d3a36d434b8db1010a016c2198201065a23fc4819145256648e46908d571b5e12542838d3902c600cc05885851a09355e24c81729a9f1f143d094371b6d0cb622086971b6221a41964d49853636a42208d490d6636c26a4c04119d235ec03286a9090209b4251832da7ee36cc3988dbc853735ec14d8dab065a36c432b804119d211d4348806524690cb60208ce9053636ac23a82551b2235ec196923f1b690cb638e8dbc85371f2c3e48201086a0a6c6d8866d29a50a6e6bd8217008233a41968dbb0d1e10d4246829b0d3a36d4971848d007a019447f8903228a4acc91c808d1a4204fc2878dac85371f2c3e482010c9e086c14d432d8f921f1c2c982298d421e5210bc0412736095410b8ce91af636c40328685045236ec1968d491b524b8c6a6c903256621826a4c04119d209546d8832d00ca1f2c2ec85d3040210cc33c91f11b56128c0208ce904aa36c419687c90f8a35346db8d49042653ba6a6c68525d9352675583bb0f8a0f14904953c865b12342408da91b561a8422042298082085c6748d7b00ca35349cd82551b624afc43592b304520cb4236848d02e636a2196c7a11b6e48241968d3885371f243e287a129de36da114d39b04aa085c6d88d7b1a9a4afc4329187008233a414d82991b6634141148da910d2194c6bd8d4d257e451447f8d198d0a1aba114c0370ca64e5a10bd39b04aa085c1148d191b0a0194990886b256635246e2803d011e121c6f3873b1c11352612a87c90f8a19e46a1c7a50ed2381268cc7a9042d0b066eb8dc31bee1a74220422984aa01043d48cf2842f4e6c12a83c507820df402087c90f8e085c114949b19f508a621a87cb0bb21f242e987c7040208a46c28d491b1a018c35091f108821e7c33b8d7d0b0e362c4308d83058220aa114c06504521a847038d5724f621ac95988611ba23464434c46d02e5218624688608453019421a87cb0f921f1c10084410c9e19dc1148d2f0f3e161c3e487c70bae1e5c2cc422984521f243e38e071b8a38143cf803d011e161c4158df30583461c34342298f921f1c1148e071b8a1e7c24585871be508a63e487c7092a12346e88dc30b0e1e7a10bd39b04aa0f141e0837d008208a422082172aea0b04240848d1b7d0b06020957719d9085e16087c90f8e085c3cb8cfa842f350c43482169a871f243e387971aad21a61ac8869097249ec6ec48698f921f1c434886b252a4acc960808f0ae200f43cf8dd0842f1f243e3821684530104160939b04aa)))) (q (q (ReplayFast.packedGroup 6 0x36ea01cc05b007103ee2c58014807303ec6e584810d06019c91788cb119220cc481808f0b0a4c0c01c8d071b8e34ec1a384e881f7001c11f805b0f5e36a202dc4810d06019c8aa40158f921f1c3518794800f01040be8015000e339402d8d7d091a0944ac492e31202461c00380150082339402d8d7d091a05f41288d7f06da360c0938d8b01f606fc69a425184a2360c0938d8b031e1e846c6418f8f921f1c0c74251886a1f2c2ec85d304021e9c6c691f10cee0dba02dc00702fa005402d8d7f0866080433c85d30f9617648f88d8d024e1e846c5405b80b601040038ce502fa09446bc801504b2116403382c1067a130c6c0814123910cf6003817d002a09446bc804119ca0b046c1833d006e00e46808d3509e24f4c1b7c7ad1b150cf6003817d04a235e40208ce5027a001c0be801504a235e40208ce50582360c22082590f921f140b38d8709de1eb43aa8d8b282653ba160c67905823604254801327763404aa28d868583049c6c586550902024c15cc141042f240c0ead2b30121032e3e487c72935001e06588ff228a01040be8251000e339c00a812719f21e843d68cfb19e207541aa8375255633820eac7c90f8e4f448ba8ced094a33da065c04102fa094400380150d0a1f2c2ec85d30f8a1f1c10080cb19d610cc33c812719f219543d087ad0d5e33ec6788cfd23e247fc677861706de085a065c041000e005434280cb19f21eb467887c90f8e1e8467d92e308e633b40c7c6a10b0e1e52065c12702f9001e00a800701961204032881a8197001c8a288ff10d64acc00a868502fa1f243e2818f03aa0ae4065867908661f2c2ec85d304020b0432a8ddf1bf247c43d38e1c857307540939573057107560ea812700ca21846e587ad1b8507563e487c5019607549de8ddf0f5a375a0eac17308da125c9fb8dda831f001c8a288ff10d64acc00a868502fa09641288201024e063c219805b0cf211040ea82c1042e12a49d083a1053e1cfc286869b1bbe1e846f041d580ca194c32a81d51b42377c7068493107612644528d148583445c3e585d90ba637546f691f12401063e0be8127000e451447f80152ae6063c15ccd190926086e2468dc0831f05f4093800710d64acc032801510c21f143e38dbf1b961e846e98dd10c2e4f441cd8818800f019400a817d04a2001c2368493092a1234240818f024e0b0410c821b08620cf46c98dbf05a20ae219ec065067a10c66cb8f9505a208a219ec29f086601942e982012742004419e8f9505a210c428694fb1a4910c63e585d90ba6385c6ee91f10f42386219ec7cb0bb2174c6ca8da123e2480a160c2c11b26085c6cb42c19f2a0b4411482171b7e0ae62868dc8842f085c75542299bd6375428c8d26842f016c1e383bb0451075632986551c1a37b49de8dde831f366416882c0800f05f43e487c5019605f41288015000e063c0ea89032566085c032817d04a20054003818f11fe0b447ca8dc91a4614649388dbe842f00f409e93ae83ab55cc68c418f8d0a01946c981271b42353497641278f921f140654007802a05f41288127000e1a149768da10cf21f243e2833f0ee1001e220806511fe47940038d9f0d3a03346ca4007831e001c6cb418f92064acc47f8091031e04c4681418f8cf2470c9388d94800f240c9598901120e19e421980650d0a07fc3e585d90ba608040ea8eab0502085c0468007006e00e46818d3709d2367432986bd031e1b549968d9509a647c49e98da30e96368210bceab0502110409a8d0309d2367432986bd031e1b546ca84d308ce0a7a0eac33d1a6e00e494d412780ca0054342817d05a2049c10b8deb0282075419f833d1c2e350432a803905371abc31793ae83ab0194168867908661a1497b83550f9617642e987c70402075470c91f11bba024441491e5266648a20eac06505a21f243e287a103a9085e0938015088201940be87c90f8a1a6c10b92b710760a6c15c93f70f4210c422f84e929de345222fc7c90f8a53bc70644318cf21f2c3e2833f0426383468a84fb0dd90ae600a817d00ca128c10b429b899237ba10bc4410d361a743e487c51bc21e840658dde824f019416880151f2a110409388ff12064acc41d82170d3a0a6c2888d248537005403284a3024d085e33c8d11238649c46ee412780ca0b44220867900b600540be825904a201043e587c90f8a4fdc093869b1c164e842778df70dda1eb4a0981d5a9de385a093d3f700ca0b447ca844103aa1a7409387190005075622086a7277a382a093c7a108821f243e286a70a2234b4065c33f29dd01b634e8dd8802b07540be8259008233cc6c2806504a2366c3e487c7002a379c0a0806d0196380c28c8dd912b64c741aa803d006e00e48ba8dc51a1a34fc70380b106ca117c6a940cb8f8a1f1c34582b705a2032c4338417114614cc30388191c1101b60be825904a2366c0208cf31b0a075400a8de70f960f1c2ec87c90782174c3e2820105aa34ac454851d22660ad434e84410c9e37143398677043638049648e0509b62fe43af8bc4802b01940368dd90a1a143c7018d2b0d160b44093886b1f064acc00a406da47e01b410b8e0283ab05f412c804119e6361403282511b3621a46e29575007a121c6f3850d1c060b4443592b30a1e0754695422980224e8415442178a2234aa0bec43104520a6c10b87cb0f92) (ReplayFast.packedGroup 6 0x199402390c10e3a1ca485d90b9056e0a2c176956e89eb03c427a90b8823f10d421990710932096c85b84852152094c7ff8257207e047c21a90b70d0a1c4c21a8fff086641c400f802d21821c8c39790bb21720adc35e85390df203c44868edf120e20fa389c435207e3ffc85b841d0d0a0a0486087230e5e42ec85c82b70d7a0bac389887c823f053408f8f2290531b4c0a9901708e63fca40dd00b08de3fca3c1c43508663e04002476587c649aa3a5cfa1051643d239fc2891df51b5627089b68da71b4c83e847321a91b4e23c846f21151b1e86c846f211d1a36145914705a1126621984350d1a126435387352abd1a9e90c847f092a122c839468d89321b1c39a868d0d4d1b1e21984352abd1a3621a84330d1a19ce238847d1cc1126624c86728d5f29343b089f28d4f10d42198764865f15a419789ea8d1b396c33cc4891cd919ce21a84330ce6397c735846f1ce919ce21a84330ce611ec24390708ce710d4219907d08ea42a2331d4bd103d19563009379132918be31c864b0ed118b620881ea8c4f1c749d546238be64e1a2c9c437087218542ed458580e60adc31382d08a0f10d4219906f091242ac2cf871d2911126624c84350866141a299c48d2905141e2838e5b08ee3972283c48308e239a224cc48b093113be1f4924e8993150425244a9a10a185c85244a5886a10dc086851c8947169c522449f8f8e457224cc4350866124423f906e892f0124a0f42e986b60adc115411f883a0ba2045c11f011504a603081290926023222fc06308891176033803b2429115e32c86ae888b00ec0474443864a1daa220c3e525ad10c6218813d025638ea218cf19024a393a1b9c4f5218500fe26e803e86df198c195841d2ace0832049c65901250db60238444868f1a84488433d8aea3562160cdbd0f66382215cc5d31a950a8632d8e08853701940a086fa85331a140a0829a847f14640f5423d99f21e843d68cfb031e33c210ecded02c71e843d68def031e3792093c7c90f8e1a8c1b9879680b71e0c99640418f46368201cd1ff19de12046ea40158bb2148a008c48f08ee3762003c3c707820f140208007048608f411f801508da00443528f9f0882016c0938cf3090e122c6f380391be5049e2368f9f0d4a0f1c1e083c5091a12242428cf1007233ba02dc46d1f3e1a941e383c1078a33ac6e28493092a37046e18039a33e09fc2c393c680230054008800704860104676957d1bb100560b1805b000e090c00881271bb200546ea8039043a377410bc217113508763918de283c7283c2ab895882c7049c0088007047a365409e8038824f00e4003823f047a090c100817d0cee049c0b1813d1b35058e09e8d910f5e3682093c007048608fc01c8015040205f433b805b0d4a12840938de71af636b2093c49f01f600f47028df3276e4b4207dc4571b6e1eb46d7405b81f60044003823f048608046df8da91b8a05f433b805a81f70044003823f0486080433c844102fa1a8c6d589371bb100560088007047e090c10080150cee05f46d58dd901f636fc22086a3126d03ee1008007002a19dc0be801101f6376c1218dd9047a365401c81410f961f1409384d309ba1bb41508d08824f195c01e93b7088503ee00382430022080400a867702fa08f429280410f9617643e485d30d9603ec27e84bf1b7e136c51592230e8103ee01c8007047a004410080150cee05f46ca814104863764220867d042e4c0a00ac039000e08fc11e82430082080400a812705321a940be84410ca2087407d81630d5e240448191872566078c2648d9282c7366c6e28d53028200f426d80630d8d03ee0be8651010e058c15c80fb058236c46d48db7237e34e2160c2c102820cf4298809109b64acc9758dc4867b4ed446b42c1911e366a15cc0870396058e21a816300660f0408981ea8533049c365801500720044003823f047a090c6d58dd9053236520f1c03d23b9049e09380150072001c11f823d03c619cc6d98d9d05330ae4ac341e3824e0044003823f040222d40bec7cb0f9210d40f141278022001c12187cb0f9208046ec8e01086a1a940be401580720044003823f047a090c02087cb0f92080433e8441002a049c6ec8e01086a05f6339864e824f001c121823d047e004401c867d0882010410080150f961f2433f81270ce6193c21a8ddd0e2e378a093d5851b6500562ec85250ba61b2c27e867d0f961f2409384db002a4ffc3278435097e28aa093cda91b8a016e3d78dca802b176429285d30d9613f4311862d007a136c22188b91212228c369805b0d02049c6ef8db71c3a00543d985871bf1049e3ae875f186d016e6cd81410a6100e60088007047e090c02087cb0f9208046798ce919da10d435280390c9d00460088041000e090c679823f19d21f243e2805b0f5e1da467c405b800e090c020801119e608fc67480398cee3482008c459000e090c02080390532001c11e82430072366c11f8db100ce116402d84410d46381c0be88c51196228c4198127006e3434008829d8f5637ca008c0111bce21040a0825189a614c20bec05b088219f497c405b800e090c01c806708b2371401e805b024f001c11e82431b3604f414e405b80ce20a48f2805b1c0e1a34917405b80ce00542b8845c8073001c01c84410d46016c3d787a91aae387202dc00700721104351823f1a9e)) (q (ReplayFast.packedGroup 6 0x10d40a98dbf029e0bac50f859320f50bae2d8811e829f054c21a8433023e41cc1d387b3029d054e21a811f091212640a98f8d0146047c244843f093218e421a801f0482094c175822328de25644d6837325d252dc4c380c31dc10dce4d68959086a007c0168a1301e2031c77042eb886a047c2448fcb0a0e10fc21a811f09120bac820849906e63d042b38a1686e710d40d78f6106b20bb68a589f682a710d408f848905d641046ec814d087e12640a98fcb01460dcc4ac82ed1dc213cc3894373886a047c244849905d641040a98fcb003e05340518247200200b431a844705020a2c1b980f0888f007c12380470cca10d42448dd9005a4f1442f88bd0856164c35d89bd01e216ac26984468d7719040138913289e466a31ac4350932091c8008ee105120bb44a4850787c645ba176c435048e04dc80042eb823e122424c843503763d042b3843f074e285a0a9c225008e1994104811f07120bac42f88bd0b5e111c13384d3086a047c244814d0932007c016815305da430c2708ee1060a03c2176c73302990bae0238665086a047c24488fb0422141c862414d823e10d4175814d08e2122424190aa85d7047c24c843508660bb4238848304b6098c3c195390cca011c17588fb042242c4283c3252a690bae24c811f087e0bb4238848304b61e0c21a82611ffa10cc1278fc710b62204a4485070e5242bc85682b705160baa176c435086618d4837843f023e126413182611fde0bb4306814312b245c44b54635886a10cca448433023e11dc39490810e3a420c24c82611fe210fc12d824f0f063efc14591ee887f047c35d84770c6a10fc0a68433086a1264131953904c210747f8443f823e1aec23e8635087e10cc36a8dc50da51b5639a843e8d7710cc31a8435087e36fc35d86d38b261b1e08f85b10b5e292235dc4330c6a10d424c811f029a09847f78263083a40ba31ac635023e120c2448471087e126421a82610e7642aa344c5f90bb518d608f84710912120c24c84350d1218d424c811f091211c421f84350e6a053c6ec81bb0b263d042b385b114911a2621f811f08e2122424184350d12107439a90008d1310747fe4635a156098c81e458584c6126221fc11f093210fc13184f5886613d221fc11f093210d4219843f083a3fec13084f589ea11c423e909c89eb10d4219907b0912432221fc43508665522179c5f70c39053e219814f08e211f481a414f886a10cc8208489205d053621a8433029a41cc247906e829b11f423b907e823f126421a8433023e05343698261049e206c0a78fc129121b4c38e87290d8e1aec846420d84c610aa0a7c11f08de05340a790d708661b4c21a87292911053e08f814d093210cc369824f08de3f3c0398263029e096c3c182611036190432582af10ae45141688f3d247643641aa90dd0e121e5a0a7d03308de41220a6c2f30932053412d8fa5023e10fc039814f05e613d4219909522060abc10688571e6a45141689104887f0bcc24c814d049e3f6a0a7c499029a098c1278261023e3f9c7d88073029e215c8a291e51e7a48ec1aa901d1f621a4403986410c9646ac3cd414f886612640a682611fe6096c7bb804709ea406432e82631fce0bcc31c864b278a083c47d821105023aec80d8325029e52dc967877085e71cd40a642af85164f12106c28b2ae1053627a811f093210cc0a6820d21163cbc87a865d05e61c8c39d90f7202e1a2435e82bb27ea1614157890d1fae10fc8d182412ade3e82179d0fd041b053427a811f093210cc34184731e3e423437c86351f82091c7f982f30866047c23984990d06053478f84f5211a194c36a8f850df218d47e0824b2066216c1068325065654d4848463588661d2c7f982b525f618d4433474b88661c9c18282fb211e0b0c4d246f9823e11cc2198499029a3c7c27a908d0daa3e1421a801f005a0a04145828f105255b429c80f08dab1a0c12982411fe63f0497d886705e7221c9fa908f0e4642520a6c53902990abe87a86bd0b0a1be47eb890d0482241c3a59336829b12640a684f5023e190436a87230e760bcc239901721ee43d434486bd0b0a3f5c12582411f421d2c9e2885712161be4157883e8b0b1a242c242f38866126408f908b1fe6423c84686830d7a0bcc12085851f810bce320802d10764ac4a6f83ef054a0bcc1df9517107f452c2e5483b886642347f98f8505163b4c153813712911b5627a8499086620fc41d884304a6425408f84731df23e8487a828f0da9210e27a94e6907713d441d483f89324ac441dc30529cd1c4e509843d142d13d6395872f21fa047c239843321290bb60518498823f10d421990710932047c7e4824f216e121485482411f16199402382471ffe092c81f801f005a0bb4389884311ee55bc76f828109e91c4e21a90c1086a12642199071023e3f24125903f048e3ffc1208f8b049e42dc01384852152107442d88810c821cbc85c828b05d60abc346d14b23350bb608e814f1dbe107414495671085047e21a843320e2126408f8f8b05da40fc13190b7090a42a421a825d1ffe10cc83881b51ebe01bc86087230e5e42ec34690b885db10d42199071023e12641768fff04c242dc24290a90e764302176c389086a3e2c112843320e20b7c13382ed083a1994023814321521c7c39590bb21720adc145887f2add0bb621a843320e2) (q (ReplayFast.packedGroup 6 0x296c2c989ef267a266400f8031005a009c20b951912d621f451e85ef07a2133c32386410c72192c4028a5f07f622e452891a7127221240e980bd019250a43739458917310d40ce9381293d164e524859314b61d8c2f484cf07224f6c89e892d062a2374502915b270229422c9c4b50b2522d69b287310fd5228e2f588618ec2456a2c9c325099e00c400f914b140a164c5249535030e1d847a6878110c2223e0ce8a50910f17f41f992cf124a219a440c3f10dce1f9243fc3f11e6d21f62a884f58bf213d2434d1a714a1219e37393ee85630ac444f4783874e1e0a41dc8130dce4c4a3dec28903a51e0e186878314b60f9c8b74783a90227bc2f883d7099e22cc498882503a6101c3c1842307c626f4061952f12d51e0e3c1830113791e0e061830b12d51be61f981e0899f1be44f783a5099d164e320864b0f361e5c2b4c41526f1133e267816b0b26287c2b4838f140a066c8d8456982d6164c8d885690b26190421a864b086606dc0cd819d140a1e6c5288781208a395c81c8475099228c237cc4cf02d615a42c98783143e167c31c84350c9610e4997883b14b628fc2f68869140a0e3c37c89ef0ed61d7c45984d9125a1dd43c0882314a21ef443381b90b391be652d8a3f0c8e18e432593e90df21bb452487690eba0e948314869a65e296c41d8a3f0bda192c434839906320faca194869943e296c2cf86390c9627bc3b583910ebe22cc49688230f7a0e7c433c6a9086a10cc821903708e628c42ab80a5097d20ee2fd932a8b27133c2b4816b12d6164c41d81b90712287c2cf9519265e296c3af886109b217a452448618eea10d421c81e92296167420a94bf140920ee1d289ee90531d7440d459392d6133c0b58639003e192c016859313de546499792e912661da40788213069d164e4b584cf02d6164a3c1c7831331164e50f8391064a190431c864b2a324cbc52d876b0ebe41ac40c841526f2452c5288a050f361e0441f44cf82d6164c41484cf061a164c52d89ef0ebe18e4325876b02d620a41ce883b003e1b0c1f283e3133252dc11181d11d5e0ca476448298c82192c5028829061a0e9c215880d14be1e5c3bf883e905320a4421c30d226920a61f083a30c9620a241dc6410c960c441d3842b101a297c05181c3033628143cb877f107e0f8441d459382d64cbc1f3881313321e0c2c989ee907f296c31c864b13de1dac3af838d20d120ee89a8829877a50ca40dc3d311bd1f7e7f18fe68d130f648b18e488ad305ac31c864b10361a242b48a1f07461dac3ef8a48903705ac524881b13de05bc997899890370e943444569871205ac5248a5b086a10e408f8a312aae294431c864b0eba4f6c3b4892d104615a42d192c7033642f42be8f688fbf0e749f885688f0705bc5244689823e28c40b591268ad32814320864b086629443cd85a30f02441c7a485692125095612a84b58f8a17f48ae42558062007c524818707da12d43f382550bf228fa25ac031003e061c524843508721e0c0d981bf096a527c2ce87fb26f112d63e28a050c8210dc325843914a21e6c3c087df096a1a2451f47df8c82009c21990391eb60d647888fc2896b294450287810b76192c320879b096a0ef40f444b59332206c3ef84b5019244344de47df8f8a136c00187df22b9206e269881a896b3bd478584b51dfd206e00f802d221a03d23c1c7c5140a190400f864b086600b43c18a510f36168c3c0909322ba17e43ef8a3f0006138426d8efd21ba03bc07a81512aa90ede1db910c8f07047c51884350872555a12aca05086a10cc21c82550f06165c2ca81b1261651ac1c78a1e8f072814320864b14a21e6c2d187812215095650286410c9606fc12a843d146216dc528879b0f0241b41c7948d143d0d363ae8a4884ab10cc852876113de0fb43f28783074a10cc852903b069e0d343d783bd063242745028255071e109450f4783886610d483d86410c9606f40df8e6720761e943d790a7213a1cac844847b146216dc3a5d14b0f35128e3ae84a28df3296c36889bc8dab26f400f802d147e03d40648ea6865f0cbc8ae44a38ebe27aa197c3c50776001c25186d30daa001c6bb84331ba60cbc6a246d5878206cc0f446d386a206fc1a546c78f2a34f2251c4331ba637fc2b28dff0f8e0bac52484350872128c2ca81a10b2d1aee21b84391c42176a31ac3e507c225fa313d1391c91164e1d1948c8b0b471430744f5886e10cc9aa42eb89ea154c17586270c41159e4b981ef134113d68e684f505d610d4310871d24b513d631c811f145a17d4519875d0c961da42f98a2b0bee26242e9801f005a164c2ac895d01de031478644f389e604c409e8ebc89e7394409b8e32893317dc24f4447800e35bc7008e0b1a1e13b46ce43738bea1f148ae42eb829e4a8c408880b06e60bac21fc55909490dce21a84330aa612ea175c11f0c7210d421b864b087225745078a3303de26248a58595267e17dc4fe8799145e27943b585db0f021d7c70e414f874e4bfa0a6c5f32629047e36382eb0932047c130858522e1047e08f814f08e210cc23e814d0d8e37142c984f485d710fc08f85af142d054e8018f73051e3ada0a7c499029e093c12d814d0e3e1cac39a815304c210fc08f843508663e1c7fd9487219e3f1414582af056e21fa0a9c14d029e10d4219873520f5053e21f814d0866) (ReplayFast.packedGroup 6 0x13d6a8b842a893f1bbc04883a101c6180c36a83e5093e101c9f8914b09ea078c21a84330b3e169425d830d0e3a10a227ac60f11e244dc3fb84b588020ffc4e444a58e26283a1d0c1e3094a1bbc071860309ea02444af870d129a10043fb89392272178425a8959080e0c348c5896f11de25241f1842311660e844a844b583e6251425a896f27b6258a27ac0910a5613d40fa8a1289eb14ac04880e30e1a2744377860308021fdc49c913909ea1b5424f8a41080e0c3441f88b30742279a27ac52b012207c44c6444b92de14ac52040e383c610d4219855101c61c74225424383c61292071c55109ee024452180e30a5613244b940e38aa213242ab84f709ea02440f1801f005a038c77b80ef039e090a071c4f712e6155c27a8a270122290c06280e28aaf13dc27a8a270122290c0f1801f005a1c94188830912e6270c078852b018e3bda2a8c4f509ee024452181e31472149c2ab85510e4a1c8443e4557886a10cc3c1871d211242d423a8e7e8aa313dc51384f7014625cc0f889a10a0b0f948b744f583c613dc0fa84a512e5078e27b81e309ea289c2a381f512e513d630181e301221c8c38c84f50a4a13dc37784350a0a4e0428387f7127e2334307859f0b29141e1fd83ff13ed141630181e301221c8c38c84f50a4a0dbc307850503ea4e9c2ab85a48a0b169c50d436f8dde23c489b890683c7078c1f0836e89eb127c96780e086df1c9c391925483c71c9c3918f990e321c7c3918525012213dc37786390c96078c24f876b06de289c4f18a230c0622cc3af89271262444c89b88cd0fe21e9c307436f8a4a13dc0fa836f117213d42ab8a33145628b41d68a2e89eb258c4b78967075a257a1b7c60708da047c163c8b90b75078e967859303c607d40f985471289078e00f802d01ea10d42198a13130e26b40f880c903c63b6c7804243944e038ea8089a081230b1c2698435086e10cc04886eb0a7246ec38b860a8123024427a87230a09024630380e303e202442a8854b11ae25749f885ee812302443928433058e038c3178501094a235c28394b681230b1c317843309a610d484490eb216a1974048872121ce21f4341917f007a011c73f8253000902461638435216a038c0f8862f21d610cc84486390c961d1c80a809108ea39fc12d82630ed2001482990f105160dba048c2c7202a07c4317874721d6134c2199089012200141459180812310d485a82431faa01cc348922f119620cc048825b1cfd18be269843508661c5c38c87150c17422485a90e710fa195c34192e322fe23fc0008d54873b195c023917e81c726742f184f71342180c1638435086614e407186cb0dd21c5c38a897710fa0f744c487d5097624c42cf8f0681c7264416386390c9610cc280839d01c625140fa898706120f8c20393f1084626543b48e3d23ee168486d439d894a52da163c4370866149427a839d09fa46ec25284f7058e25cc0f889a0858f182c37782c7128a258c46788d7124e44dc9f888ed12cd0b1e2ee860b0c061494377843503e238f438688c112f603e420087f7127224f40a1913910f60b1c3e9460b8c5e26721cec525094a149427a86cb0dd20e7430587170e36540443988df12de07d451148df8bc6237c3ea48738a4a10cc21b84f50d961ba41ce860b0bf613fc05e87170e36540427b8927125e44dc43989111386289c9ab944513b924463778603120f1fdc1fd84010e1a273246fc3d307ba26b2305c4f70dde26844ce89770c06178c1ee870d0faa25ec493840123810e7638d87170d96149427a84f70dde237c9cf860b03e2249c89b890712e6235c3fb842b07fe0e744aa49078a4a129246fc52503e212944b746af8d5e237c88a87a520c1237e3d087af20d91abe83591230f52444a251c4a30d5d0abe9388857055d235e0f881f312b12316500877f0f02295a447c007054921f621a8433211242d423990e690d3001c1e383bb05ea0a9241fc3e508451e0e21a84330f064db423987d7890239723c1c435086641bc29990aa8dd710dc219871f0e2a46ea27bc709003e13da317c1f112dd17be2dd811e8b2754d4440450590fa1bac28244cf8dca4b3a24fc5e30bc229021cac5fb22b909561ca842681c317942f0898c8063127c018896b04aa287c3c18999086e10cc4098a5b01c20c2417f873b137a275c7b88731237628fa070c255143e1e0c4cc8a491026296c3ae880d14be18bc018896b07ca133c320864b0d8628143cb877f20523d3409e81811d2a06ec41f403184aa287c26787831332292400f8031005a009c1f280e1147a179c2f7892d11ba164c52d875d22b64fc452845ef84aa287c3c1899914921b5452d875d0bdd1b5699e953510264d922f7c255143e1e0c4cc8a49003e00c4016802707ca038451e86470c8218e432587d728524fa472489ee8b27127c12a8813143d127e12a8a1f061a095450f87832a0226621a6c40d03364af212ac417069a095425a95192a6225aa12aca5b07a60d3424f85dd04aa1f4c49688dd082a07a42678a4922b6223a1a6c2550b2627bc20b84cf0c72192c1a68a5b103217bc4cc876903023d3a2f7ca5f07f609543fc8927117244dc434434d9492297c1fd82550b2627bc267933d1172266452885eb11b1095620b834d14b6164c4f7933d2a3225ac43e89990eb6133c2f788812296095436a45ef869a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x356422f80af00f2378a057d149275101e61e0808103d901de6de83c707820f142eb80f71b4e02bc03a807900f601dc69882d51b1e378c6ac837d056a0d641758e250b3a15f45ec40af815e047c0bb824f0f920f043e383c506fe0df434a886285431f243e282a082ef047c3e487c502ee0a86334876882ef45347128dbd0f4a388208fcdbd023e05960038d770f8a0c94195876d1c41047e70480af0542236c6f18683000e35dc32c811f258a374c023847302ee084208fce091b7a1ebc71040af815e363c12782c11bfd02be6ff8dbd01ee02bc6ac811f1bc612e494b886523460bb208fc3c1078a08941be80cb044a001c2eb85991f3a099a057cdff1b7a02bc3c58164815f36f407b8da71bfe047c43291a3044a0eec1e08425078e378c17480af1c360b5c15b82ed083a2f82176c0071aee11dc23e84711be238246e98069095a346c1078e1485d7001c3e487c728ea51b2174cdff1b7a05963d58e24815f1a6c057847708fa37c438f8e08823f047c6f1869100e64bec1688d311c3614446f884770286467208fc78b1c4a1a3c17492fb1c36146469840f782ca03dc1308e0881ef36f408f80071aee36f43e483bb0f8a1f1c1e281bd1a8a0d2407b8857228a49ec3d78d591c42196c2c59277058f18cc3ca4165848e363a08fc7b31bfd038e7b68f4b186503760b2915f076a0772069c01f01a60372070c01f01b245ea048d3bf29ee1faa013c02701223bac26d8ed28123137c270907c804f435c77d84dd2119007e320864b003e009c17585b5093217dc99f95350f2a452c1b988c522ba128c70e40318efa21ba013c031086e009c0fa801f09ee25cc1fd88b912ce4e9c25a89630bbe1df48d3886f127224fc4a89139119a4cf497493db0896183a00fc027003e10dc048803111ae07d44a24091804e10dc17585b522960dcc2cf84f70ace038c0f78995130638f430280e0804f009c26480270122047c01885452755047e00f84f7141e047c30382c6804f007c27b8a27004e0bac0188603086a285c45c85df1436168430788f1226e0bb2013c7ed1172452c00f89f7143618144178939127e44e4466859f0976007c01384bd006210d430785e30bc2177c9bb8a22886b007c4ac8091086a1494295822f142512f600f933f06e6278c50b8e49144512ee00f898709ee289c46b803105d616d48a58373143623142838a23142e233c30286b685db20bc17644b78eba17a446c4437812210d421b810d0a45127e9f8928e85eb101417a9178803f127c180801e893f101c950801e8867037c15143958b0a49f217ec8091209078e93e814ba38a4b6a016c3a326c5007e0f1919305fa10cc3208639003e00b40a580f11266088c1d3830d093e10ac39a85ca8297078c0a5839483c70c340f144b58c06180452b41e3880e0e9c17e84330a4a078c018913508460f9c9f884b5128a25bc4a889670ebe18042d39184896b0f9c0f1803103e2267431a89950caa178c185c8b30b4e3c2217ec4330c72007c18580a30dea0e9c39a826f096a0bf411144b5874e028c18586410c72009c00f826f04da088c25b919a8953461c92f449f87ca1b0a21fc3e5249110e61478289201d10ce04893aa8297024421a955b0a7e14e424f811f0f8a28cc4d98439087e191c31c86ed029628ac3688432894b001c6b58d610aca35ca24fc30d07760f042118447878247da21fc3bb07821cd439c8428886710cc6e384351bb602447008473088e1cec70a414b803e00b40a580f0887302449ca43a1800e00141458d9683c7024421a843705d6078c30b851a865f0f1c44741e381220bac21a843703c6184428d430788f2124c72d41e386e6078a121d17311dd078e31c864b0ed20c1a048c0910062078c2fb915d2522024401881e30bee0eec0ef8243000e0f1c00f802d0e461c9438b82a50c4603c2183c32f0d75078e048803103c617cc2a686230e2e4a420f1c1e3061a078c1d080910062205c00f802d087210fc18380f4887f02440188817093e191c31c843f060e1bb221cc1e3093e10e44af802d003e03bc0488031102e0bac21581c11c51127e0488031102e0bac308872722ba0f041dd84288873024401881e3102e495c21c83a103c6191c31c801f005a03d4376830d087e024401888170c72192c215874704c61da4714896f1292258c06486d10eba3c1221fc0910062205c188815d0856098c3a3443988720e84048803103c6205c2a186390c9610cc3b48e3d2236429426d90f088730e84048803103c6205c323863924ae1bb21d0c0910062078c1b7c8172649078e0488031003e00b40f18a13130e090c0778959018a1c2451382eb0c82192c21985b50b72286c3ca84a50efa3b620f1c1e30487024421f803083c7078c384856683c7024401881e305d6038c0f7898d0b7214a44c441e3812200c417586390c9610cc1b980e303de26342dc8e3d0ed226444c4843d0951038e1b982eb0b3e25bc2da914b12ce258c4aa86050eba03861c78662812313dc45c809114761bbc07183a1048603840f181f5142e03841d080e30c060dbc50d85a10c1d078e30184350872257c4ac85e107f61fdc49f88cd0c1e167c08f895d2aae4e9a070c70d04860e84071860301221bbc24f80e1229612d43fb893f119a183c2cf811f03c626240f8895c83c7101c0f18435086612ec18684bd0e3a) (ReplayFast.packedGroup 6 0xa2c26d89b481ef080c3408685023e360426d8a28808b010403e85d30bb213f400383c705be0eec15280f7008a1a04342811f02ca136c5d0828b1aea049c6ad41659bde049c6c0411f890a1e4c44e818f1bdd03de00383c705be0eec1528041078235b46f3828b09b62e842378741047e3762022c65d0ba6176427e8007078e0b7c1dd82a5008a11cc242848d000a0e84677804711ee215c42d9145121203dc2708d0b2562349c97d824b1b0103de16f83a1266e092c11492fb1b01011632e80070106001426d80070f8a45fc02283411a65020e32e804705164e4a03ec0070f8a37a46b78e01008e1994242807d01064b8c48091a3015f4f3410840838d021a1400181271b0d01f600f8e01000e1f2c3e4867b1c1a01f433e86850c9e080c6c3407d800e35bc332804725c6240403bd18723460db43b08210808309340204073851a33fa020c013078201cc38e80790081017e032807c808302bc00383c707760f04131825f0e520b5c152804100ee33dc6fb8deb00be12444d7808280ef001c08f80f71ad6360c67880771be9047e00380051b02047c6f440f7800e03dc6728ce319ea047e15b828b1346020a07bc0070922050407b8d871ade0adc34580651f12557207bc083000e26bc4e7828b056e356a020c25f04c6001c3e38d991af2365c6ae8d9f19ce36743458065092200ec35e865f24e6347c0408f9d01ee1e2c6d18041023e1e8c3bf8da1146a19a4196411f83fe4bdc4fd8c6710ca1ddc996404184be1f243e283972992010207bc0071aba00ec03285d70b3245341aa921d011d02be3ee84a081071ad4196407d85161bea03bc28b053501ce009871d0026176439a851a80bf001c6b8828b1c15004e057807d1c1201dc6f1805f002601cc0418dfe80e7017c03b8de300fa38240578073000e35dc1e383bb0ba61f1c18b8d4504c6097c67e8da708f637c40348d1b0546078414481d1162101ce13193a8802701f470480771bc6017c2eb811f02ca049c8a680f71b1e0dd4348859700ee378c03980af00fa382402f80071aee098c12f8cfd2752369c01d847b0cd60c5c6f880131a8a346c144817708c6215a0bbc0071aee1f243e293ad0416110c71041659c4a02bc03e8e0900ee378c02f81651ab2020c6ff824d04c6363c67e8749037e3512041c47f01050596057807d1c1201dc6f1805f049a363c3bf8f3d10ca468c0b28dff08fe0bb467e41658372017a08fc07d1c1201dc6f1805f0ae203dc71285730afa37fc0dc8d5881ef1f243e386950f2902be03e8e0900be03dc00f805f00ee378c03e8e09015e1f2c3e487c7023e386c349825f1b4e05943278a350ae21f243e386c682cb001c6bb866b0cce374c1578e14823f01f470480771bc6017c12f923f1b4d02be03e8e0900ee378c02f80af1c36047c46586ab049a363c03982d104be369a08fd22901ef09346c740af80fa382403b8de300be001c6bb824d04c6097c6c78cfd1b4e48a401d88cb10664ebc0a0871f1be101f603e8dff015e01dc6f1807d1bfe11f402f87c7024e363c07b879906aa0dd419e8a0a81ef01dc6f1807d1bfe11f434185712452001c6bb88c91206115a042c67502f901de03b8dff00fb111c02f40798a1e07aa03bc0771c4a0f041e285d70b3e01f46e980791ab216642bb8f9f1b1e0e1c1b28c610912122c70481d719f901e603e8dd300ee389402f87a71c1201e4245808384c633f203cc01f010a01dc71287a71c123e7434b87cb0f92020c03c864e810719a43d18e2080fb01dc03e8697010502be3d38e248107020c712407d80ee389403e80838f4e382203ec01f0b3e01dc712805f0f961f242eb866b2466193c401846b0b3201e429c82631be2124467e40798f8e28d43bf81a113f101de3c584a080bf017c6de8077229a38943d282a11c4101de6de87c50f8e38243d7865b2966388202fc07900fa378c7cf805f1c120b0432d85871bfd017e03c820300fa378c0be86a500be36f40038d7700ee33f401d83c1078a19a43358e211ba623ec42f88bd0d0e37fc8de827f070101f600f8079040601dc6de80071aee1f2c1e387c907760f1403e8e090d32193c334866b0cce48341248e21275238546d382a506560a2c5c1407d9b7a001c6bb807719fa00ec240865900fa356422f882b23460594108407d80f20dec32d407986aa36f40038d7700ee33f401d83c10f8e0f146c7837f06fa1e2c6f18f3d10ca21ac8d192b311f64e747108dff02ca162c108921b0cb2382202fcdbd000e35dc03b8cfd00760f043e383c500be0d5403c807d1b1e0df40d680851bc63cf443291a311f6388490d81650466382203ec23500bd01e61e083c506fe020c1c0405f9b7a01dc67e87cb0f92175c02f80870106378c6ac80791c4a16741ae857d18c208e49d48481246619ac70440798f921f1c314405f80be389403c80cb1bc501e66c78dbd00ee33f42ec84590d2201e443583b311aa356403e8d31122a0b0c6d38e1b0e4e147203ccd8f0d22017c7128dbd000e35dc03b8cfd00761f243e392b3273a37fc03c8e2111f6215c8a283b311aa356403e858b1a621e7c161869b1c3501e63e287c72965017e6c7805f1b7a001c6bb807719fa00ec1ad923b10ca468c47d8e2100f202146f180af12b501e66de80071aee01dc67e803b1b1e017c91d8865234623ec710886b2566)) (q (ReplayFast.packedGroup 6 0x468c95981290156340410780cd8e62361a055c0451a3a00f46bc8d81000200e40a4813f073e2ada049c0071ab600ec33f84572552240a035c67f00b702ac97b4001803e01b401f80390026010401e8045011a0e2400387bf19ce33bc6728cf719c6336c21081ff0d0a196422b881d120223fc676918723464514485806b19be020404980bd01620334006800100de084447b8ce107aa1e2c67d805b04560afc07e81ab0e6211ac67a8643293a068c02a8cea81fb1efc3e38c67189e1fbc378841f265a22ac3a6889e80b70f5400681ff044e0d8c18a80fd00b61bda07ec6bf0d7a03f2066c00719c61a1422b88ff228a4bdc1aa80cb19f64afc67084210ba6498c0dc861a8127001c6718cdd041e1cc467a406b858601ac116403f808200f46cd8de7002601146c280390842001c6b692630c0e0974679813f00ca55748d7882c8073010401e8045000e00e46cd8d6d1bce361401f825d00e633cc0c7813f0076381c7c981b91aa500fe6f38df3092209746794039807a01040098039007e365c2478d98807f108415c4039807e097401c80cd0126124c2428cea8127086c6774039807208f4249821c807f365c01f8485031e364c6d18093019b1f243e28448811b1c946cd8d97011a00fc249848f090a339c6cc8d93031e4b1490240938f423682046c7251b36001c6ae8d790d0a02346ca80931e7a02ae8a288ff08ad024e3928d9b1b2e02346ca80071aba35e43e487c706aa45d46d187a70f421e046cc8da1245209a44618717258a461c6ce949d1b2502361e0823e808b01141e081eb07820b4c1b881e8808b010401e82452ab6367c6cd867f1b2e0114101817d011a364c3388740811b001c6ae84571202468c32c87c5008e45fc26d8d9d042219bc7b68da0808b091402240738072379c679847b1bb101166cd8d970926092c673403f9b36365c23c8d94807b01b416f803d007e01040098007008a01cc0468093000a35b46b78ce31ac605040338167006a4722049c2df000e1f1c0558039175609a4049890111fe468c8f288f7000200ec0668cec8127024c6ea868308ad024e04984570ef6049c6f040ab9bce38046798dd90282197c23d845c811b1c5caad4073800e01cc4528717011a00146718d6319fe4bf46b8408d851234346858cdd1a120504315407385be001c04680ab028201cc6b78e010c56376a039c0ab028201cc02a8007051635b46b18067239102ae0038ce3051633d2022c2df008200f402283c1047e1d02046c3a11bd101ce003808d00e635ba046c28b0512343a022c2df007e001c3e587c90f8a19c437692cd04d100fe00383c707760a8c452832e807b007c02080070f92011401e8d6d1bce3714332803f05020234679848702824ec422e80651bb2361410186a50db9023600382811ada199402391e310be22f40e081bb1be634fc24182ee807f010401e8dc51bce00fc243806d19e501f613f81e8807f010401e8dc5000e35b433280471bce011400987cb0f921f1401f8df300fa1bb4269925f117e208410883250ed638142b283250f921f143b88cad0ebe381203ec0411be6001c6b68665008e1f143378e0525a222fc4108f6d042100fe1e081e903d6050c0038d6d007e343402387171c0601f404684d309522342046c25100fb1f143aa92b104fe33cc91e8dd8807b011400980070f961f1401e80051b82011c33287171bd619fc03e808d11360e7448084d323461bb4108866f1eda37b2046c7930f921f140b191d91bd901f600380051b82011c14088f72346240444d889d091a0704677403d80da00f203bc3c129f100f60098041008a01f4242865705be001c3e583c70bb20eec2e987c5011a13fc15186ed0cde1c5c055803d023e19fc44d9165120233fc03b8d14823f001c6b8803f1a2102ae0558cf6811b004c020804500fa121404680ab0e2e33da055c00719c6011c32b87cb0f8a19fc44d839d1202134c8c391a306da4f1410882810dda19bc3b08cf8811b004c020804500fa03dc10184850cae001c2ec85d30bae00f40a080ab0e2e35c444d923d1202240c8e9918725661a940be931f011a19bc252806304fe351a055c013008203dc0a0862b090a1c5c10b801f040617641e08ddd02fa147c33780b11c2e02ac6a08051001207a207bc2df000e09a203ec0071ac2196403e82810512341c07b8d7d023e33ac249803b0531047e6be80071ac219641dd85d30092047cab58d23028e49e40dd81dc823f001c16f93c9113903de07b824b19d503de0038d61078205043158dbf1f3e07ac9c0929e80fb001c6b0806d19d6124c0a0803b11ee075442f406d8782545a022c2df0082001c1e385d90776174c3e287c7054a13f40228dc11ac237146e381fd0cbe0a2c03e8ba917562e844d886cd09be341c036826919d6049c01d8dd111ee1a043bb863080db092c036407d9b8a370416f84930f262274675818f1ba2050c340807d085e348a03ecd67049635f2036d2b11afa55ac69140458ba6176427e8041000e01f4022867b01ee01b408f80051bda020c0b18792823f007c03682df000e1f2c3e484db090a020c51487411ae6193c34d87a11ae901b600f8007078e0b7c1dd82a50f961f246b68de70516136c5d089b508de1d04036864e81ef007c2e985d909fa001c1e382df07760a943e587c90cfa193c07b8d6d1bce) (q (ReplayFast.packedGroup 6 0x83e07782a68417007401785f7030d07fe05183b883fb0fdc1fc89c683db10444ec41e1803a00ac07692df01e107560ea81ad13e107563af81d483bf269c3af89be83ab1d8452541ad8eba27a20d5c6d910020ed41df91890ba21b220d4c78d0ff9069604e821504c904ce0328fd88247048c70885131c7204cc74e41a3818e0314588418f95f21dfc55f418d919a225a0bec6731cb505de16d928500c905d6010801701dd059e08681e681a310440684165879a50820b1c2e123d105863b088d88283179c26a85cc823f0f942fb84ab023e0772094c55f034a1662093c78d0f0e004208fd50f015e49b208ac40711a503f6232859681f7144407940f7901e10243ff40d183d600240f440cd87da1f9a065c5f50ffe0184400409f8ebe0e4426c4099813e026400640af81620144004408b83d60ed40ef40618d3646243608012806f018401b808a815738b4713401f8f360d0c3ca4009803e0022049c01f04f5023e00f84cc811b007c2b04089803e523a042c01f0689020e00f948a80fb007c8b44079803e525203bc01f27f501ce00f945480db007ca2f406b803e47e2032c01f0229018e00f890e80b7007c36e404d803e1c0a023c01f0351011600f93848083007c9c14039803e0342019c01f2481005600f87e88027007c2164011803e193a006c01f0065001e0318161031a117a000c013002200343548001000e0f040f481b704d5004e0098001000e0eec1e087c5078a00541a59437285e1a3200ac001001a004c3e2876d078220dc42288fc802700440098015001a1aa40008038807f53349ed401580ee0042009c01305960b2400a403d8bd24ae2009c6a5078201f2008c00d00021f2c01e82030022013407d83470089004601f803d040600340008013000e01046b58dc3008a05f4008882b11a22404026878b1aa2117c67882471b32226c6fb850d0a323794694812f0a6203ec26d866f1be900460038d6b008e19648c391a3278a0844008866f1bea0a2c8ee8d990e763792020c03d001a000402080458f921f1c2eb8f97009901060068001000e01043d98d5e808300f401f800d0002004c020820302fa1ecc3288da9008e1cc439d87251b6636b46da84db0cfe45fa020c03f001a00040098041008a36446d480651b6a016c2768d0480cb36446d48007078e17641dd85d30e461c5c6d68db3054a13f414584db1741016e6da805b0cfe1cbc0418db280b736d4454867f25a90116354803880831ecc006403f8002003401e803f0eb603ea01fc203007e36bc6b28db7091205f433a8da8807f1ecc020803f0406001c6b58df90cb2011444e83931b8605f428680470a1e19bc6fb8d291bea19fc35e8065121a468cab7805a80cb4a7402dc2471b31011600f82030f961f2433a864f0d460132020c203092a12042468df91bae02146e1403f840633c467c847d091233b40428cea807b00343548001000e09ac000800707761f141e2803d094206bc1a4876c807b000407d800c802336bc1958df8801b003400987370026000400685d90942004439a87dd0e3a146a008c3c10776108c2e992630e6a186a006c001002200e4006803d003e34fc00383c507760d24a718d9b1b620f042e9842303ba107459081d1014602746868aa5025634ac058834503d100f601e8038801b001c6b68db1001a00e201ec3c10b1900e6003826e8023001c0008013002209ac1e081e91b6200e43c58f9f0b120a747034039800e35b4679803b1b621f146ec80670072023c41591a311f6381401e8dc50cca02ba01ec0070f920eec3e283c5018219d41a4876a80731cec03940118026000439d8de7000e35b46d883bb0782174c1e284a1035e06dc1a48d3f1be6186c194860d186200443c58e07048e36141bf835b182d00361e083290b1a34fa000c01300820004006803d1bb200e467987c70bae06d40e081bb1aa6165c69f8161049636141cf86d70f32381a01cc0390e76366a01cc0071ada00ec16f803f024e381c01c8dd9008a37cc30b872f24c604f470084170516197cab44045800e35b401d813d126900fe04480f6807b00041e080788073049c1e383c10bae3e7c8cf82ad06e20e6c2cc861724c500361dd800d0026000416f916f00710036020800d007a35e409384471b461e9c6cc403d800e089403682688073150c931400d80261cec000c013000e00f401f80010cb2194c07e8d5c80030004009803d008a01040468039007e016c006806506aa001c0358d1911fe240c8f292b3012611146ba409380ca001c3e380cb0f3215c491484451ac501ae01f8013007a0114020808d0072000402d800d0d0a05d40558093007e004c01e80450082023401c800100b6003434281ff00d64cb2055c03900b61f1c3bf8a3681271de402d406b802600f40228041011a00e401f800100b600341b0836300da0e2400387bf0f8a1f1c3bf8cb904d2108464483d3083e22ac456913900d60c145d5406b84ea1b3ca7f889e801b0d540038d5b1b0236246bc81fd0cb2024c33f8457001a019c4808d7f019636343bc932d0d7a033202dc001007e00e40098041007a0114046800700d635c46c4868500ca016a035c001007e00e401e8013000e19fc055806525ee01ac8a28d5d11fe4fdc07ec7311add02ae01f867f000200e4022803d0026001c6ad8d811af200ec22b89011206) (ReplayFast.packedGroup 6 0x1ca439782691032080c100837fa792494a107c957027a04dc0a18643003a1934100802b05be0d04405914b144a1e5c4fa877f06fe1534397820e86ff080c10082df1cfa3f4c77a82b7298a43b40a6871d27910aee15d837b876a4f8215dc2df040208141ae83730c86080c326942b05460a6c1a186cb0e520dec1fa840d103203d44c28a25144227d43cb939f0efe249c89b87f3056e0aec0868f1486f7080c10082df03d6051c134437585be1b0a1b9c3e305be45ba1b8c81724fa275217ac205040e1f1c20483c8846b18ec32682010772538c9eb80a90e561ca44f0876b141a14a4a324227846a21a410182f5044e1c5c220436d873e254a1b1c3a527ad0d761f7843284ff0b7c0ef89ab06ba106420d919313461e3c0ff839f074a269c1018201014609a435486b9135e54dc4d483150c8619343cd89b90f0216a43dd89191236518489c89c104fe35a21b0c31524a10d7616f81df083a26aa1adc3cf07a225d20acc643004a04340ac95370a8a16e42358520869707cc4b443498efe254a127c38f228508ae1a4824f267a08aa1a4c22b07e617f408e802b0fd652ac43343478efe51821a2c38b062a54321a1c6e7285508ae95d822b0683546c08e81f526dd0abe1018205055d08d62028234867b0fcc2fe88b4865f081c1fb83f9140653f44ea432b8efa3c3a194c3fb07f2276a18bc9f507fa272a177c3cd228508ae3e2822a85db17d430d42eb81ea296216ac2d513c10abe20982ae85d30e8c9eb42db8f2a0e1a16ac0f5059203d404f81f314b2291c1c8920f062a452c50142d3901635a20f6c391071e277a07ac1ed01ea16d4321864d229606743cb85990b9e47320f6c56901eb03d440581ec8453032427541ed8c8619348a5879b1ad106b6103820126b505660868545225503d68a580f507120e3c161830f03fd03d607a8a6114aa28243c08211149d03d604f81ef07f603d43218025234e27fc4b2877f0fe61bbc08685450a4244ac2dc846a81eb2504458893922720fec04f83d1083e0564114809f03de07b43fc81ad0402081416f939f0d9644c408680f482b3027c1e883fb128222c420f8939227207bc32686430f2a056408681ed92da233c4b0415985be24ec44a89392272027c0f3927503d6062407a942b0d964e7c50381ed06d6118415a89f1074a3c7207ac1e70c5a0b7c00e802b0f1e15640ad8159036e497407a423990164f7204fd14b1302266c31d82030c9a0e3c04f823905aa0b4c4c787690eba3eec1b2819d1ead0b5604f914b13020e3c4cd83f70c8618ec10182050c9a1e5c4c787690bd21d747dd906b10361fec92682df20ce0b5c15b897885a7027c8a58981071e266c31d864d131e1da41694239a2960b5404fc99b229626041c7809f13261e044c782118bd21d742d184d8813f06744cd914b130208444cb85e3074a25f411c859f013e4de43bf8415133d08464cd85b505b617b410842db8b6a0e9411cd14b13020e3c4cd83f712fa08e418a881b227a05ac0e280a312860b949bc841112f10b564c08993131e266c321863b0c9a1da43cd838f0f020b4e3ae906885a316cc31042cb93da07d44a742c992fa07cc4f642c392a607bc4c042c187ee0fe408789c6850727d4321864d040228943cb877f114e40b41418fac857326ec17089d4855f1c2c16b42a185860aec7d7410f84060814208810e853b180c3fb429b8f8e10548b54299a03e54a4816427f900a202c4df9323137509ee2fe86f884eb178c8ea423d814608f2128c28b0fa90836426875083bf101c31d864d041a1f141dd91350ed6077c21481d5000211b43e28203040235cc6c58da105120a2c68a8e0d0c921ca426984fb1c0a372c342839c83bf44d431d864d041a1f143b581df1c42205c89a820d0f8a26fc3e389c10002269c4dd85e30c061ae445994e3124e0e6c89b881f135108a63bf8a06841b08a4106424f8c7619343b7420d874e108c10683e1134e26fc1f2897529c6080c1028207085645c4406871d1376459c4e082d7124e180c4d19137080249f43fa934d13510836211823d041a0f841f2864d29c6532400e8201005645c4128897d0472093c05180ec84a30074100802b03fe03b4127822d03e208ca127c24f051e0a347bc424f9d5e0a2c75f4249a0560a2c7d541ad8ebe06b2106c23d22d60f841f2820d07960e9c124424b890a45fa124c01d005610ac05180ed128625b49cf8931104a17c44a3894f0c9a0804a7187292992092c116824884973df47f482891d8d09268128fa706521ef211ec20304024f2a106d16b07ca0074015811d01da08f410684f31d7a04e4807824904c61cd4215420da2d60f9400e802b023a03b432485391c520924394820c84930e9ca71423da2d60f841f2823d003a00ac08e80ed0496192429c8e2904921c5c27a42498286080c09b8eb1040a0b5c1248ef0849704ac0a181371dde3a7c2888203026e3acc10282d71e06092615b89d503e225e211ec01d005604740768249047a04dc0a185431ddd0926324823f902e559211ec63b0c9a1dac00e802b023a03b475e90250272077c80780c7018615344c542398ebe266a11ac205040e0f8c1e4423393da1d7c52c422d92da1d7c4a7422b880e08a61f3916a844f0f8c00e8205040200ac18493c3285508761f780f0843706249284217a41e2852108c14d1315)))) (q (q (ReplayFast.packedGroup 6 0x92488f8715223500ae1f985fd004a0bc431d82030c9a0804015933d0ede0d0c9b294ab0e52505c051826881eb0e9c07a411783aa40aa077c6430c9a15a48a5879b29e9027e012809f01de08ac17881df135626144ab83db039a07fc1cf83a513ea278408b8a1d021e272c13981590ad2289430188a682b308ac4ab8025021e272c13989f50c86193450c879b0c02056440288a7144905660128d690505045e01282f103be08ac169895681df027c07783a7013e03bc07ac02503be0f8c92440efa29627d40778203040200941328a21130a18ec3268a150ed21d7407a82d509ce16341a740f5803a00bc192838d02de061c79f40efa29627d44c283a513c20c5451083a513c20e2410b409f813e009420b80ef022e082c07a81f314b2043c0ff83a50be2083c119838910360b8406f4117813e045c01282f112ea0d6c077810f12f20b8413981fd2a6226041c780250c86080c326899f0f2e1dfc20f8fb5115644dc11e927d0dde05644cb41fdaa6603ba08bc0ef022e54c4103411781de54c40778025021e0bc416981f3039a0d6c5018a5d13aa0ae43bf802503fe0e241d282c923d20c5408b88aa81df07f420b80ef128607cc1b041fd882e0b0204fc09f229607f2160c22b070d07f601281df03fa0b044fa83ff055e2892160c02507ee0b0416141fd83fa0c5a175c02505d60fec194810f12e10bae0128957144a100408789ca813f027c01283f52541027e8a5809f13ea0ff41ff89cb232e289204fc02505e2027c07a81f3065d028605093dc85b70b9c06f42d38bea1564945421d8e6e532a103c64304061934103840d26f2066c16d420b813e26120f6c6d1250e23ba012c30f004907861f7916a804b0c3401241ad8bc63c24724402586f608740fa80250682082c0f683710c76080c326919327ba452c4e58a2513ea0b4c0ce8a15035a27843b883d9062a1d8c7248fdf1c3e3dbc493835906ca045a0d6c63b0c9a07840c0876903590b4e1bd821d03ea00948c989cb04164f7451284010682452c4fa81ed0f82190c3268a190f3e20bc3c289391c460c144d581e107ba09cc4f083151069087617d8025060a0dec1a081e113da28740f682df13aa452c5019511148d082e01283710e4a2064321864d0ad21d2ca0441ed86f60dc45108393004b0dc40128a210416202c530860705d617dc16f914b267e08744f881ed05de294a105c371004a288430392f305d503b62fb861b0e760bca012c37b06e2190c31d801d004a193410382010056082c99f80f5130a0b4c2a1839b0b7216d43b4934f141a11ac36983e901da26ac0618ed71de611bc772439b8a86082c1b8933f01ea0b4c310880b029a0dc407a8a25130a0dec321863b0c9a2844a6280c5229627d43cb87690efe3c2a169c75d142908767a985b50e761872105c63b0c9a0dc43b5837b03aa08741cd85f30bee082ca6280f505aa261450a8a1102de0314752421d86e207548a586430c9a167c2da879b05a608744f089f5143228941c686050cc508761b880f50c8600942fb839b0b7216d423585430c3e1cdc392839d045e08721cec1bf037a24aa10ec5f7003a00ac0ee821d22d90e6e30e873b0c350e4e0fa8a58870f03d41a0437f8b721f3a1bdc30d06f507861f5818103c224ca1bdc37b05f6252a1bdc2df06e203bc4ab83f912da0d8c1bd85e912c10d8e1f5836286f725b44a7822d06eb0e4440d43738eba25821b8c22b05be0bec1868305128e08ac4ab894b29a225c41b8914b12a50dc61e7822b071e1dfc8f488ab226e44941b0d2bb12d10d2e31984528693178c3af891d11650d0e1f9940285eb10e475c42e982de228a15dc47f0ce50ac62428532835720140d542a38cd249da08bc7c3022d09fe1fe9460847b1f0c9cc421f8306087a049c077012507ee1d2944880db081c03640cb900e032a06fc2df04fe0bc40fd827f0406081416f80df076a0f8c1f791b9041d089e1c6836081df255c4a180f50695037e16f80ef047a0dd417a820504020a8c06f822713b6271c17489d313b227147248927226e0dc492b423d85be081410082a301de037ca1586cb056227644e5894b03ea27548a585f7267e271c0ee89c502d61d7c11e42b185be08148ca423d88361f44496888d068903bea1586e9040a0804151801d005603bc11e810f041d08f6a15820504020a8c00e802b0dd208f4077420f92f2272c0f980f513a907ee16f8201040a09fc15d835d041e0dcc31d82030c9a07ec1788343013e106420d81cd03e629640ff87c1074a0e7c16a876b0466280c8b38fdf062a0ac4493434385be09fc17882bb06e607ec50e8a2106f60804102835d130a50ac14d86cb144a4e7c493913724fa54cc4fa42f187e20d0a0fdc27f05760b7c100820506ba153c07a860704fe0aec08e82f1110621540fd42bb841e0dcc31d864d0576255c1158143026e28841a48341142a1da43ae8f0d21e21534a62434986e60aec4ab822b1442083c16f83ef28560a6c3658a2525e628748a58a151d2227d215dc2e5041e0b7c15d896903e6250c1f780eb28560a6c1a195430d9625c44b69509124e44dc892914b06910aee2a792f301e9083e1b982df0576083c172837f128607cc4b4854f01e90dfe101820107de50ac14d83430e521cbc134837f1031083e1b982bb0406080416f89570456083c1f7942b0536) (ReplayFast.packedGroup 6 0x2af48d183150efe464c54d8347111222ac48c83450666107c3db804305c223da1a0caf306722b2c539914b157a0d04556838b062a483c57440658c5a07a40c9806486830ce45658af3046e29cc11c8af522962af43cc838f0efe0d041ad8a87029a2b8400c80c9074a3b2a1cdc3a520d90d6e19c8acb046e08e457a914b157a0e3c3bf83fb06b62ba43ae88cf260a249c49685af226e208c56b87f30f6e154c37786a92326496c156943a86b708dc19c8acb04722bd48a58abd071e1dfc8e683418b3e0d6c9824339846e0ce44078f98867308dc08b823706de29cc57a8af3067251bc5564339a2ce249c448950f2296062455e83ff068108de578823706722b2c0f98a7325de3f641bd8af307274cbc00e917c86f7452c55e9193153607cc53983d307262a1c13982e103da0dec5564393a2962af497781891fb210545748361155a3924493889108c20e1e3ba946286c351fc49980b101090ce611b83a7101a10aa11bc35d15e22bd41b08acb03e629cc11b8af307a60ce4543827305c207b4556914b157a0deea888ae883db24cc97480bd03da2b8219cc1f314e60dcc19c8aac86e751fc8a989330302173c06a808503d20ef40b48088846f07cc5398af50c064cf45568ae90b5a21bc3bf823686e307cc11a8a7286c32bd41b08af086db17f441d4363922e45cc93e4361880e44d4556918b15e60ce606e8237a2962af208ac4070f8a04540ac81ea81af035c04240e98dce08dc2fc8e37099614e419c91d70cea03a403b8093269e119c117435da3262a6a1adc75d15d10d66070951c869f19d491643418efe453a0d5c6ff03550bd617a932e832b02740ca809700190186030859a85e713c492540c187e603049ba82f304f5067e0cf917d01cf035c073800c865f19a43338342865b0e2c344432981620714a238049001908063fa87f70eea1bbc10040098226002218bc317033a4de49bd809f077a0ed408381dd2a82038218bc17f02f20bac9bd40c180b2030491b834285eb05fc0bc819d01050bce9df834285e349b4203917d265e00740f442ef91de0b848ab41e5810a0792175c107020a003216dc40700e50b66208806503c90b2e997917d271a0b2a16ac08525dd0b2e06b8232834f041c0d342c9a5de45f4997801d1fb10b0e0c4950e85833f6428c8590857300042ed42af882a01ca14dc80b0e1235a42a193e30c32496c350935881a30fbc89680d503ba039406842838bea0a0a14cc5f723990a0e408861c84eb1d7c1c885ed1035094640592f2849306240b3423d88a248b400b844e81f703ec7ec4235a2fa4e3499780d5046705e404440fb900e03ec998422d8efa52c48d3422b85ca47a210bc4650b2e508c8c6855d0abe1c74a8a8077089a01aa107c8a129b1081629e82048417205c1d542078bee187a102c5b924a5080e36583428403119499d947882af17cc8cc40a5814a055a0ffc75d0bd247f49ed41e182d607120efc0811f390756a0382f4830f013c25991ec82ef17d49d191890fc60ed41f686750f3a1ffa06ec5e31c7e49f2004c4cb0bf601ac06e83c1077607a400481dc81bb03742ed411587ca04520acc3f326a104ce29b8772815f14dc117401d803a02ba04cc01d0131049e00e812680c3007403040d1803a0342065c01d0195047e00e8132822f007408f40e1803a0382069c01d01a5002600e8008821f00741964093803a024a047c01d011d023600e808c81eb00746974089803a0222042c01d0109020e00e808280fb007403e4079803a01e203bc01d00ed01ce00e807281df0074a2e406b803a01aa032c01d00c9016e00e805a809b00740264047803a011a022c01d0089010600e80408073007401c4063803a018a00ac01d0029004e00e801280230074008400d803a003206fc01d0d821a6ca05409f83b20ed40f4403b8bf2536a015c5530c41009642c93ac803b027c0158187003a03bca98860701ea0094100810f01be047431d82030c9a206408b82e113b20d8c051876b138a09a43af803a822f181c40c80df144254cc1ee85e3144a190c32682010f2e27d493e877f12723eb489c825081df061c303802b01ea03bc31d802b0c9a027c1b1876b004a045a077c0ef1031007631d802b0c9a027c1b1876b02b2061c00e8607004a07d4165896d045a0e442f1881b1fd60fdc1b64159813e03d44ab8187005605640758a110a5600941f7942b0536007430386430c76080c32682011032369c80a81e10e5610341b1823504d21e5c3b581c10531056607a8a21003a181c01289ab07ba03bc51288190c0636941b1914b05062782017c4012281007607a80250406037c00e895705c60b644e5401d81ea037c1408159004a0074102802f05b61e3c4b6897105d6104430181770dde1fdc49c9139040e09d20c3c09f01ea07540ef8a1d030e0b6c4b44187804a0814100835d021e061a0fec10d05b9077e2a1809f0bee494c30f81fd076a07740df81fe83ab00ac04f81d503bd081e1b9896c83ab18ec32683630ed617dc0128203040207f41da81dd03aa40ac0ff81bf0376525c92941ff804a080c100826704ca1cd40de925283fb0094101820103d247348fb81b704c9077e07a80250c761934077836310321dac119902a805700ac04f4187857228720acc025055e1e4201dc025040608047ef8fab20563a5c06f803b1072)) (q (ReplayFast.packedGroup 6 0x84c15987f9287a4e7a159c1cd124e24c489b88250fe6074c159816b0761076e11c814a80c7052c8a5804301f64cfc031839d03b61db40cc80970f32079c03f813d1c863a54725837b06ca0b9462a430199420b94603416d968e0b9458d414b808603ec0a5816d23260c045db82e318050c0618081f116160b8c58d430185be14120b6c2370297010c0a5816d052307d40f78b6a84532dec1728b9882db32740f88b468297464c0a54065882209fc032414b81f6010c0a582e503ea300a0a5c04301f607b41c38b9881f7052c114881701f605b45dc8043022e101ca87914b047e2db49878c7700320ddc6658c4702de1bf418a88470522301417f917103623a8a148c3db039a09cc14883fd113e1f0c66b422981f6327c07d816d17720f3c0a580430602335c196914b18ee0fdc99f8c47062a0e3420f88ab068e08a2180c23902950a4606183a12652311c07b8775239e1bbca87914b03120a4463b414b81f6010c669824b060203ec66980432926335c3018ccb2296002463b8cc324fa14ac0a543a181f23f621aec81724ad05b611b816c81a307bc0688b6c82db03ec64f816d00860eac196c1ef16d90c0607d814599a60514021416d81f6010c0b68cd306ea092e0f88b6c82db334c0a2c1f5193d03ee07d8145047e05b20abc5b902ad05b607d8145102e05b40e78043080e495c987801906ee076c3b68f0c846f0f8c180916e82db03ec0a2823f01f605140218117046e2d720a2d193008605140f7814507a603ec1d9832d06ba0cb4021933f001205b41d58339074105b62f485ed1975051607d804317ca0ecc650840107762d1c2f8914b18aa1dfc1e284d30a9a05342cf85b9192a320c3ae88cf124e24b4497913711ba208c41e87f30fea1ed437786f30b821ab4265851f0ade15ac07c81d102da12341258144878b0ecc650804301f60eec5a3914b18aa1dfc3cc8c8d018a150c1e285b9192a320c294843d1dea163c84343c581f6010c1d98ca117ca0eec5a38c8d0a863dc45cc80c5229631543bf87990802186c3108c950eba233c49391370fe61bbc895925b0232044c1e28409027e103c92194df092e1cdc72a440f860a3b02204d0131dea1cdc1e3c49724850f1664a8c8308d616bc294943721b50eee6508be5267e308c1dcc75f07b210048a58c550efe0e3418a83471232249c3dc88b30b3e17b40a68c8c876708e407d435da2962ce41c7835d083d0eae2fb827f07de018c0ee802104650e865e48c391ee22e120edc75f0eba30fa07dc1db082e464c07d41dba326076a0f1c6b505f606549c841db8742076c02181ef16d6300c0f18cc906e6452c622951118e9078e5db8f7103c50e860ed81f500850cb61fd832c873b1054039827f87de547a07dc04303b603ec601839d16d617c41ef840707422edc06183ab19aa452c63a94bf108631141c6827e8757101c8a592ef1fb231d40c480f9101a4b849878d690dde31143ba82908743101c1ce8b6b07be17c460183e30742335418486c3084644d463a8389188a52fc13fc315116609fc49343a1a29651a42038073074e0c040d2439d9992300c0218375176e09cc3ae93fd03c7002466040fb8086178c0f881e31636101c1ce8b0b04e603ec5b7914b167203744218b2881f7101c8a58fd9101a2ce497080f9261e0ff4377892901f50e7620383e306121d9489a86c316de2ca406e8b3883c70dd4a4980090086452c1ce8bad0a56078a1cec3dd073a1b447b88bfb180e3a445ec439d997633141b18c6a83c72ecc5dd8b910c06078a1c9d1731c91076e0218c9d17ca07c45a3839317323dc40ed4393808632740f88b47070f3274ab0914b06e6315461180dd071a32841a48415070d0e0606a85cf011202140b441db8012323206bd38b16dd00260ed85fb0012079c06b808a86f7301c3bf8bde86ef0ddc06380c516150dde5d680c316b90dd6203807302fe03949a143718f9246da068c5f701a10d76456941916c50d6e8138cb286834f6491b91a0846f205c20383ab16163dc411b413b82763a82199c40f1016512a17bc58f124645b2166c27705ee10443e382cd0e161c441e491790eae0ddc3cd432d87f2301a17ed1f3020508de8c98b1a803f504400f4229a32630120f6c2e72a9d03ee4598b28808707b40218af525de3f641c98a7301f62bc411481f3159508a611b804315ea3f640f681f7159607cc1648a7283ef10543e283e705fa20249f982cf266a35a2021c1ed257607b4578804303ee0dc456541f7846e010e57881ed04522b2c0f98a73267a2ab41c881ed04522b2c0f98a73265e05ac99e8aad150e0f3c1fd804305be107c45588ad226e222c892877503ee1d6c19e41f7879e0d1419a8abd0626066c206839f070107b60f68305008507b657982291596010c16f81ed15e207dc4058af507f6452c55e8ae9071e17a441441f780860b7c11c914b15ea2af457483fb03ee4cfc1968aac83ef452c55e8af503ee187c2f987990efe0cca0f6cacb150e010c16f85e306f607cc57a8a7307f607b455683398ebe0dd20f6c3dd00860b7c0f6827306b90cce5398a8715c200640648f0e846f0c040214229861a010a0fbca8714e6010c399854d15c20064114404380864aec11b4043846e010c11c8af480872bcc11b8341267e2ab40e7833915960f4c30383fb07221d7c0fb914b10a2) (q (ReplayFast.packedGroup 6 0xbac0468168834f1e641cd400d9f72066c0d38399001911762d78c84886b0f5421a816288af0d6449c41f783ee3f62227c2e9104e113a02bc3f30bfa4b6402b4093812601dca13440d911205ea1b8c77d110a51c214bc1c30b16072a082c30f01463caa006c105014600340e141a99fb210546b480f3016e1032093c8050352049a0aad17d267a0fcc9679365052e0dc436f876e82a30feca8940398606028c0b3810d0326066401c8154829305240a8886c889f0f5ca6a444d87ae1bf43b094c688971bf48d982e8889305ec42586fc82f705bc224410991160422006c17b03060032224c761068902962a080a4888f0e3418f4445aa1e0624302877d2586460c48b444385d246cc3a842918ab60a42121c243234d00fe1fd803e88831dfc21e903888730fe419c41618bce0582084c8ad02c5032e1f680ca812b042404a43b1821a0ec221bc1df0a3d083e3e1855b041d10d62e288aa88670f5c453442f8a7a16cca28442da0fe43542458e7682fb432c353817c86931e041a4432387d20c8a214c5c90b010bbe08682ee884b201444081ab1ad203cc34d8040881b1a6c00f432b881a03ba101c75b040503be3e285fd271a03bc997412190261e64195411b823604821b5c89106d51086186918a88131f1472091d70bb6102403b84692a7d106e2d680ba8833149c2958ada882709cc3a9435988021f0ca9542b589d21d02150c2b505423c5c15b8f12812b02540ad41a3834629e40648a8c856b40447e882b51e5108ce00d8358833f05fc1194115aa5e04520cbc197033d0d961e68364881f12748d24127900a06ac1f684090082173c3f286df008a049c3ac440987da01043f3439598b223bc5c542ef8a8e21b20f5c27303d509ee1c7927d225e058e1e7816284470e3c106c3d305dd07ae1ed81cd062a083205dc6030729022e0f583bf0176022a02bc22300ae014c13d43b987fe0ee2201d05921f109562018254877310045484387a86e1aba09dc3b90b35011e0238376824304841c3813b1e3510169be87e4878b1ea43d790ee877718dc8bb43b98aba1e5a1d9c0a902e50ec623288c087431c741364397a01640342448ff0870f0484796437b855a49842cd43778b6e03f21b2c3d907ae2d2a1a3c495091239720d4c70f03510cde6298c51087a313a198c3e904260c141cb945929220fa4a00432d88ca508a191d4670dc50c063d290f285fb013c02c81c485b30e949fc42cb97a20e345e042b384260c1489842aba506309c3ae8c2085272b245678e49154904be2f185df15d90486149812f02423bda149cec320290a463ae856e84af4db415887d720dd092e1fd8401271d08ee035855f10ba165a117d03b1cb211d482342298a5a17fa05dc5d1017503562ae929281a3035406842179922322c7248c1e841308ec97142038dce0d0a019c3bf106e00ca100c81324ad07b693e877f071a221204cc5b7001a02649a441e18a7e08020a5c14b04fe074e9bc83bd26f60674089808904664c6a0a5d3f1029607d42b481f1169a180c9c08b3124fa24fc46681e10b6e074a0f0c30503ea15a40f88b4d27022cc493e893911164de41df83b526f606740f081c5039205ac1c483a51642037418a8b4b0dce0aa415280510412490c0b6833683c307d42b481f1169a4e04598927d127e233430180a903a718f429691d11689052e9bc83bf076a06742b493812442052c5358a6914f20e3c3bf927d0c0624ec49f8823119a074c2cf85b70c1e1ee431e8a7106761d6c3ae94ab14ed074e1828a7924fa24fc466893b104624e444586030efe29ac1c7922103a60e9453380dd079a0c5453b86e7054a082412b81e10661074e30381c9015218f42d8860f20b61ee419d881902db1d6ca55414b8ad207cc5689381156a49f449f88cd127244e4301922102da167c2db860f0c7a052c564416d8ad207cc5689381156a49f449c888b109248849bc83bf076a06740b681c5039205ac1c483a5154a03741eb831506622b3c0e982090dce0aaa0b6c56903e62b449c08ab524fa24fc46689392272180c91080a90c7a16c4564860f0297233c19d80e9159d051629f821681f7018c409807c81e3018c2fe807d0f8a101c922938d01df4964077407d80c64aec03e40e5a9424b22059c1b303cd0246011846a80fb018c0218091193a0a441658063267a3114664932f02f20fcc9c6917d0f8a010c92580fb18061044032807d05b22edc0788c75036206cc17380b307160f2419180e481f7492c99e8c4519924cbc0bc85fd271a45f43e282e5229608cc0418c75016a06c40d9838b1f36039619e87de8123018c02181f503e22d1c0488063192a177c1648ca10f86010c646852b267a308c8be80bd265e05e49c685fd0f8a08d48a5919300e608cc0418b9918aa05b45f283f5016a0f5418a82731f36080c14940798996475c03c40918dca0d0c26783f30bf214e49ea84cb2592475c33a807701220bf411740d181ca0032031c04301f60b7c03180d102962ee41d3814505be0b8c6028405074e20fc125414b846e03420a2d17119a5034603180fb0086327c17382e517723014068814500c703ec16f80430296018c84f919302d9076e650877f18a905b60f6822880c708dc8c9804301f6052c3e082df2296018c0b685f107be04dc0f78be518aa0ff40ed83010efe0ee461183e9074a) (ReplayFast.packedGroup 6 0x1d8c1c6878106750f8649c8941227222c472483e1167a0e2c0b1442b871a113a210c35928ed106e5b6882f16e90f9605d8ca687c32c3c0f98b9c876f07c40fa8b44811b180404683ad817207cc0fa8a6887430e8453c81f315a10e860f881f516990e761928374872b2c240f88a8486eb464c006434d961e07c4545433b923a4752167ca7d1582090c55c406780ce4ad49d942c388aa46ea15dc1b725dd0a860f88ac082fb432c0be86a7057619e212ac47b216d08ce7b1857d215107f62fe8f9b068504ee09d859682ab0f8412a41038d72130a06cc2e324fd007600e81c8814314e496440618b4e018a006c06101b2028400681fc811b1614417400daa5e00345e8808d162a1794a988beb2a6e040c5f240a181b201840508a8f0466036403080a117820dd403080d901422a3c0aa823383e22c4a0aac06101b202845e093f117922f1c5bb8a8f29262f3c3be8155179a0f74222415587ca4fc4203944d102617f40aa918b282a4f948c487990e6622ec0da80aa8143520454980a106e60a82050c0a117d62a4c0f88b150466452c12542b5905e2f5a150c1f1162907f6a978bc081b30364a9882a081b30a84a9782a103fa0184614860301c22c842f295371846169ca38893f119a036430742a183fa018415082b5046e2a9215ac2a103fa018415a839d046e0b3a15ac2a1029607f403082371852308c9bf82cf01d61e240758c1f184214ac2d0860f229623c474d8c0e85430a840fe8061154a524c15081fd00c22a9455993f100862aac3be9471127623941619158854307f415082b500c2524c16742b5854207f403082c92926309c5c08f710012307a150c33b080e10841ca81fd054207c41a642a186760a8429282db2296005c1d3830d013a38a402994a685430cec16d83a7013a0a8419d830d072a101c0fe85391c5208840f4819b23361a7c35982b504dd0a8619d830d08560e54150809d05b50a86136826507421cd4150941b1c510e5619d8363874e0d5a1afc1b52a1d0d5e186843e869b2bfc5968f7116490cee0fe806118520cec60f85e10a56452c610841b181d0cee00482cf83e22c8205bcfd9082a02dc1679129281109ee18e94b50ed107f6050810503f9076e3be81da83fb0184a4081fc841f1e0456141fd83fa17940e7827b15a2180c107814b00fa169ca388939127e44e4466860f074a0c1416c8ac5067603a43748acf254e0eda107c27b15a2100430187c303fa17940e68a7f07b609cc198807d0efa169ca388939127624fc41a88e5119a183c292914b0f322ad41d28ac90ab64d1c107857f03120d5c1af84c708b2079ca2d8fbc866306440ce937901060ef41da81fa84f707c40fed48103f901b69fe875b00d907f61988a6b169a180c1a68b430bc214ac13d814b03fa2d1a13dc52b0bc2180c58194a904e609ec59880bb0b5a2d1213dc39904f50d361988a6b069a052c0748b4d168e51c449f88cd0b4e180c5a585e30c1e14b416c8b40869b2d34581834d09322d2a1a6c3dd168a0d8c8a58b3086634cf4974833115a2329c6498c9b0a563dc41d68b9f0296018a198c40106e608ce301914b267a4ba4aa68607103224cc198807d2ac21e64119877d0c1e1fd449c91391c2604fc0968e9925623cea198c3eb26f2074c162c3bd03f509ee20083191f720d349ef80f90eea08943fa913f058908ce47888f3226e44e4417839518a107f62d3858528e106660b584b681fb0e3c07e412f871e2dfa030c10500c1038608693e102ce0ed40c9819901c208cc0458088820f169c2d68b628207169c05d80d98a4a07f2069c38f0735033e2fc807929550296a9b810d02ce064c0cc80a4811b454c49980d9019e023204dc1070306041c0ce809b0389029629d877301a64ce405291ac80c3018408181f5151d040e03081f502064cf40f98a64820707d40308a9f02060284550410387a62a648a58363152101860fa8061020604bc164823522962acc53d827b154504be0f98a66820701840fa81f314ce2ac4004914b15522a8c1c7820d14f6052c0318aab01fb1e04108406183ea04bc07e8417029601f4300933d24420fe421286e701d20cc43cc806103e629a453c8a7114de0e3c3c280bb06e2000c3ad84d71102083c0818db9038237ea07ed33d092d0186ab1859f07da0674aa5853f01fa119419681450b9e018224cc5f907da249471b94ab020601e4111c04924f104be24c81f506e654ec8a584a1025e0b840508a8514fa0d8c546412fa2964ba4250953b025e0fe42518063094a02845468ac304462b9a252c03f22860e3c55d44a39266060497483eb26f6074c9bc819d2562014c1de81c306a20e243ad881a89432a2c560827b01422bea24ec27b14d1126620b81f50c0e07cc8a58a69071e125c0a580630f0202841d288192971125e0f9914b14d2298c13d80a114f10f560c481858f0a20bc312915880db44640c2806c864f2bbc4178aba85f34ba417c8932852b17c43e083d501920a5447789271262227c412832688cf0c541fe950311250a1e18a83d5115a0a1c44594ea852b1b44064829511dd0a1e3e088ab115a227c89c828688bf117c1a3c467068e10b2233c483091e124473044639cee0ebc23e8e6888bf4a2473a43c380b2114a1bed4ed20d50bae1df83c3073e0df2083d37b03220baa046c0850b9e07a40f383bd020e))))) (q (q (q (ReplayFast.packedGroup 6 0x238c47488e52272226447a8e490c1e027c567852b042d027e0fa84611581002e3b090ee800f00bc0908007232600340f5800b2a8607b405d8603013e101c9f880f1229607a40c4811501ba14ac18540dd81ba31a208ac22718e5027e00381eb2326002c017812103da02ec0d69543001a0454078819d2702074c0bf809f0092070c0fa838919320c7c62941ad800e464c0f5800b005e04840f680bb021206b49f880f083db00345778a8515be2a64576840101ba090c55d938101e106b65bc8bf517fe23bc493914b226e0ad208ac00703d6464c00580bb021200341ce914b022a2e5c5c78b8905ca0a4a08ac1f519163dc464c410983ea2f8a05dccd1176a32fc7b88c00800f0484017839d0c0e177c084860303d6464c006800b022a03c49f8937b033a4de49c083b5282a173c3b6881903a60ddc00d817f013e015402980490652167c00380bb03ea08a41f28c58800f1d8c0d68f4f1ede42947d58e97090e001a05dcae51582106405d4185803605fc194809e822b00342d0914b022a061429581ed1c92249c89b882f28e22f520f6cbf9092e31ba0c2c5a10c06177c30781ad11e244dc417947117b904561dc82cf020320bc49d8823020d002e017812103d605649bd917d07e617f4a0b80b5265e05e49c687c5073a020c7cd81fd00164d9438b872f02010426090802f03d6042408a93f126f6510c6498ad1173e2fac0ac8f71194d04560f58121005e03c430085a12326003408a914b030a07b472481ad125a14ac411810718e107b63008cc718fa14ac083929925b506162d08afb06922b0a08ac02f024207ac08480f10b421f1499785fd271a45f40ac83f302f2505c05a811501062b440d981af1f360cf4218410983d604840179193082e0034084914b030a07d4550831b2a222b0a084c00d265e45f40ac816b017a3ee40fa810883d700240174109951a2a840848ac2830b07d457d412181c200ba084c27305c20f341c5810902c60d14456875b10e2514c1a141078ec2128a052c39f262d02365a6882f166100be0528105005e452c04683952326003408381cd03e207cc56f8abb15322b2413983fd03ee0a545764107a32604140468395005e02945ad8a7116320edc7b881f716cd02360178569020a464c04681f103e6010ca4985a1001a05bc2ad803d29a22b3a046d193001a00bc2b48105014a5014083949325de06242b4914b00fa0eb43c0860122b223a4472889911ea1184307955314d500be052810500320e740178395011a07340f881f315562b249f8804323260c9a046cb5b16d229c41db80c727e22d8c8c98b191ee22d9c8a58120805f0414052802f2326452c0f8808d001a4fc4021840703d607b40f48189030a110c53e41ed8346112a0f5c42b157102360f981f1073a0e8453f8aa5158e1f0c8c9914b15262ad412581ea805f041405294050542464c046802f27e2041c021806301f62d745b7852b07ce0f82017c3a114d62d0c5818b1500fa180c29594a904e64e049bd819d166203e401786ef0176167c2d5863d0a7e0cb2046c2a1020a0294a02808d069a452c203860103d206240f6852b14f20614534434d880e2d848a581e907aa2cd2046c5a1074229ac5a1852b22960232150c105082e07d41d08a63232629948a5849c831b169c1c687810c1e06341b4429d8b4e0d22149c38b02a107b62d0860f11e223848ac81e18efa1e0459f40a7a43e22aa052c1e10bbe029c0529221289a0eda0f0c39d014a07b40f881f303c2452c2b4804305262aac5648abb03ee2bb40308348852702940f681f103c207cc2b480430ab616848a5839d052607dc8c9800d02de00f421582a08527010c552842b156907860f681f303e2029414981e1093e2b220f0c6090b3e07cc0f881cd073a16842d5804327024de49f89443156a0fd41d08a7f154a18f4549835912720782149c1ed03e607c40e680a5073a0a4c1ca8aab15de2b249f8944d00862bb414e83279532452c5778abb08ae0c9a14ed3f100860e7455582ff01ba1d7c9838abb0712066c1189340852707b40f881cd014a0a7414993f10086156c8c9800d02de00f41a68afb153e452c2108ac0852707cc0f881cd073a0e841498a7f154a43a456787c3124e05bc01e855b00fa4e04a218ab50496104c549429d83e607c41ce85f9289a1b941d08a7f154a464c549840108360a7437785391c6e4b24a5093708837180c0e6893909320d642ad80b9270201f20f6c1ed0ad2452c052810729a2524c1ce84a900fa0eb41a484a483db02940f68b6914e20edc9f88b630b4e2c249f88b63080e180c1ce8b272326452c0f48b19166e06244178785127224ec1ac88e5085107b605281ed27e2041c8a593f1289a018c203844f232600340f481890efa456447188e5227224ec724841b1679113e9f8944d073a2c442278b2e87c3129c05d8b3883db02941d083e100fa16b49bc83b527020e7425483ad03da037425241eda9561d6c0f643e1814a0e84052914b07c112a653381f5164112965a581f514ed0f861d6882f0f0a24e449d913911ca208c8ac81892326003472484a5163e0f845a544a583d20ed4a55875b09470e34a794349871a0d22250c273086512660b78939127e21244189389119a1bf42b684c70c1e02f421d852509fd10ae18a842a892f1d8422ac38d06e1113e5b78b75167e) (ReplayFast.packedGroup 6 0xb941709551022a2a020b8c5e9087100f600580390472452c08b824b004200f40b0c1170012326c5cb8243191500f601c914b022e15c40058239052a1e642ad8007064a1f343b68763039e07e44289187022e452c1ec8009040a0bdc8518337007a40a42a190ef1c92050c4938ad101db0e342e2403d8ec617dc07692910a86167c398873721de00f4001911102e24772068cadf15762bbc2f6838b063d019e7298fb3200a3fdc348847500cd00e6003800b00722ff42f4876322962f6c0108781071a168c19d8b7c80cb001c6368f71172500e6003800b07b21f343e083250ae200e420b806510320584172914b0f3202349378e23205a41b4115825d048a22ac74c8fe1027e43cc3939121057e53c40684161800e002c57c803f15d5019601c800b2296019400382e525de062420b8325229649bc20a83f907b208ac45588910012518c3ba846104ea31b2032c007082e0c949378abf0f0208445754039800e002c03280390f9a0c942b880b30eda53b48a58799011a0426186843f20520d7c09e8e948167001c652802108022e6c12180b28073001c57c803928e10196003800b064a452c977949318ae062493783fd062a1e041b488911232001c9638c96807324e43138aea801700e408b800b00ca2fa411c8c0d0c0a00c45ff4065833e00e6003800b18124e341648c0b0c0a2ff401882db17cd002e004803902c20b940b2803900ca04240cf914b0ae21e6463e8cc70f020c941028543197214a43b6800b19a1067e192814a82c3042403285f7022e452c192814b194e31641c691cd0b3e0aac1b8414b8bee45f49c688110a9e081c9b292cb259d042611c8064816700246474065807201940598007082e0f34192857122960234937822b115622bc89b8823021218149524109800e440466740d182ca31ea059c007079a105c192914b05924bbc63c926f03121e042308085912a22bc1154065800e0194192808519463364a768ccd0b460dc41c48356810b00840048007265e05ac1f985fd282a3ee4a4c8085080e204c45d81b1084d02160038ca5192e05846474065800e0b24a498ca28073001c01c8a9f153a0b2408b8aa115320344549403980ca17dc0a58251010a0fcc99780390a9e0a0ca0a80b2810b2bec3028084814f062405381088297019408b914b156a2b3c1648ad115921d842d1845480cb001c57b82c915f21814178806515990346302803081731df4107408d800e5302045c55b0b4600f2042c25115f600c45764065800e00c457540399022133a006c20306e1001e8c98085001a01940fa8039000e052c021860103e6067c0188a70810b00e4003806503ea07cc045802114f101961ba9193000e08dc003803900ca07c454981cf01160e840a5804328e224e441882e9159101968c98085000e01940cf840707c600e43e6814b00c6022c006808d06121b0c211879903c203443068143027e40740e08e54811b01940cf800d064a00e42f1808d127244e40f5408d8072022c53c87cd000e052c031882f285902168c9803900ca067c3e680070296018c045800d22962d141c9808c80cb067c04280070402001c05c8065033e04740e980cf1685074e032811d000e052c03e81d9033e180c04585e10a56183c47891372296023205cc065023a052cab1408584fe2d2a032c1d900ca0ad4042881324ae001a042c1d9053a0196042823503da02e40328006817300e405c81d3008502e601c800d265e05ac1958ab5105e24e405c8831159251cc43042b594ee54bc5a5429d807229aa11ac039159d076611a81d9011604741d0827f846e001a11ac03901162bec53c8ad103db0db400340cf81d2037493a80ce83b30764042c40724da07a4089808504fe001a0ecc08b194e08d4003408b81160dd20cfc021000d02e60758006811754c40cf808b229615a4977807d0312180405c81f503e629a40f68a708173022c0cf856900fa18049778189229602e40f681d9076e29c20f6c7812586239c08341d983e210ac564419f8592067a0e9c14b000d067e0458039000e052c0cf807d0042022c01c914b03a607d40f9829d14d1074e14e80b8833f001c0e9808b007207cc0cf41d3811600e456781f1033f008425240d18bc607b2045c765000d00860e98179033e022c01080d083a709fc03983bd07de07641c081dc811705fc0bc819f00d6022a0c2d37b03a606740c240798bf2037403c40d783c2035a150c8810dce1d3c202879a852b1df43c08c5a85271004a67424b84962fac1fe8c5a808f157c02340318b4600c20edc7ed03b50a461c88434845317a414842278bd2484a084c3cd0211085e302934683fb167c1a341f7801a2f2a0bbc80702ed00e601c800683db180418541eb9166299a0d6c1d5000906360c69547051a3ab20c6cfa30e7e406200ec01d039504863af8761197904563b0950682130fdc49040dd8a72528a05dc3150716494204fc1a315cd01867b290dd0aea42ca017c3cd0525001e0178007059215a4977914b0312002404f812101e218041ba9193022a02eca49932312622334aa1810900c2183c2958abb150a037456441158c02550c5768bff197a31cc295831507fa0632084c109153103761c5820c81770a74634409f805e001c00492ef0312452c20a856905920e748c9800d024203c4a4985a10c02177ca31877522b2)) (q (ReplayFast.packedGroup 6 0x3fda02bc5af15da2aac0688a988023004402b407580120bd407840578806416482e87ab222100463ad88f920b243ec3d8905e8017008400480f10016004402b807504c6001c3b694ed033e098493780ef205606840a58137032a13e40588f0c80eb002c00881b100af0024078932f037a06bc0e9832f0e5206641a14011800e002c010800901e2004402b876d29da4e04a21814b01a63a5c00394ed0eda04fc09e90f10e72014a02bc0110361004e82781431fd500460058021001203c42fe917d065e00449b280ad0131004600580110e520d0a008c00b065e0024078876f0aba1d3c0088013032e1662009c00b0e6a1c74010917d07e617f40ac9417016a147a008c00b00221cdc39a832f0ede1d3c3ec938d269e4cbc0bc802100ae45f400480f1037e06cc13280d501ce021c161401180160cbc1f985fd001203c42db801126ca4df405680128023002407885b700160cbc39486b1123e0d0c008855d0e9e4a4a005c007014a002c0dd81c102fe0e2403a80210eda53b40ee80c1222644240ec81eb174e30c456c8cb5195632dc17383fb0d1107ae247848921e2429407f804f2421002e00381dd02fe02941c4807500420024078876d29da3a5c889938126f2510c1fa814b01a604c409f8f0d21e203fc852848d001632120bfc0a9000e01d4a76876d03ba002407885b700423a5c9c0937b033a510c0e2814b01a605fc098813f1e1a43c42a5926481d7001c5cd8ca3191e3dc45f340a5800e07b40f581dd00ea008400480f10eda53b40cf911324de03ac0d0809d014a07c43d9910883e306f42c390d108f211cc87890a501fe4842052c007033e49bc1c180a5048e052c02941ed815207ae0ee8075001203c40f585b7000e53b43b6819f22263a5c07780eb090204fc09290d121e2143c79c41eb800e077403a800901e207240d0926f033d077603a81b1801203c42b4881880eb4cbc03a81b1037e45f40bc83f3001203c406081dd2956039c9be938126f6020409d41dd80420024078815926f50306004856901e101d600480f1004201d49b292cf0cde02b48be85fd0133133c4438159016a102203ac09901824cbc0bc802100ae45f41f9800901e215a49c0937b033a056437294ab01ce1b1403a808104de1cec16140d5a2fa0fcc2fe87c502b2505c05a93668027004c06a876e8133002407885b7265e45f40f5800901e202a48be938d265e05e404c80b50b6e17f43e281c9235207720f5c1bb08ca077626182f309810766003845d192d074e197936507e617f400480f126fa02b400993731c81002e0038ba7186232d40058c62839f117c0fe81cf085a121c84541cf892650e20cfc0070eda0df20ccc76f0aba1d3c2cc4161800e0584642414b829605c6003941c82c3001c64b8ca518ae1104647414b800e2b3454482e1153904260038c8515b20b945f840ef800e2abc1c88acc81d7001c64283911861034e0038aaf153a2b3457b8abf2a222baa059cbed17862f4c1138bf2810b406c09e8e8480db2a945678ac9044e2ad2029c0072a4d00ae2dc802a80170b9c0054039843607a2005c3d9083e206c2df82868013464c00481170016002499f8039178208e45e780d3179a00fc5e340398012045c004933f0016452c11c806d0f9a014c1e9803905ca0f4c042803f22860e3c60a4085988603f460d405380da002c0048239229617dc99f824b1852469c0298939170244e443a816080db01b4005800904720214172914b267e02cc0698c4d18324a3412740d380124cfc0a540b387560022042d33f02962ac2036c00900164cfc0a58c268073002499f800b15662a8c01c838f14f60b840a8405387de07740cc8c208073002499f800b156217dc1f780eb03ba2aa490b8aab02d617b43e985a323f608a200fd47d0fa5003600392e9191e2e6c171827300d90026003800b0ae200240fb83eb267a24cc9748c0917ee2ff48a58bdb0f0203f45f38407074649b4039837305f2530c5be91eb25a61b44a0780028013002c0068009003e101c4218007229615c43cc808d0f9a2abca76876d0211007e2b8800b229600243cc808d001a1f3440c801f25d200b4059802101a60192016c007159a00e4575401f800e2abc60b8c4b24de309417283d302a1002620a8fd925de00343e6857100120fac974893306c2499405b9463003e50dca064009800e00340058aaf00422e1c7b8800918750036005800d080e210c00380ef1891003600385710016452c0168799011a00f4006933d18f22064069400d800e00f45578c171896312493782e502a231041e785a3001a2e1a016c0070016452c3e382c925de3f6420a9469189231e41b083eb03024ba44998781016e4ac493283c900a60c4c04283a3005a09ec89d4085800e0b2462492ef1fb20d845de83fd03122bdc01e838f079e02141b44115800e2baa045c007192d00f60038ca3267a309201cc00701fa2afa005c08b007a00e408b914b001608e414c859f18022f8c5eb86050ebe0e44331408b801200e4005876300420c9411c85e9007a17dc08b914b1c92022c496816b239a208c8b681dd29760ed493a807323ee4ac4029811526120ce416f94a6822b2f4416594f2807b002c01c8239007a045400483f922960344172816504ea32fa08ac00b007a008401c8009040a17a42fb8e49125a23748e6859f02e2) (q (ReplayFast.packedGroup 6 0x464c07b8a63295202b45878b090bd203e2056c0ad102207f207bc0f7015a005458880f3160607f4a9983531602167c1c7877f10222c3c584810d8eba17a426c40f7815a03cc581801516222bfc0fe85dd0bea184c5879193161200fc07c8b0b2952026c53140ad81e62c0c0fe80f714c6047c5878fdd2a6604340b38545015a230431085891615047e0fe80f7261a298a07bc1fd2aca07f42a1811d01e62c1c00c80f702362c3c2f680f91611046e95d81fc81f303cc581801516220fec01f875d1616206c1c79381160103de16f811b295103ce0fe8aff01e62c0440b815481e74fc400a8b1116161df4302950f031220bc49d88e525862c2200ac1fd01e6203c07c80f327e22c2c08881fd01e6005458780f70eea2c242f492c70cc222ca088c38d22962c02079cb03082a07f441b914b16024de41c78111161e201c903933101e616e48fb82bb02ee46b41178b04822310549bc8b0b229602b207cd52515fd03ae8a5827a81cb14dc2f980e527b1036611091ad0265033e2f992c8816f068c0618b6080cb0024078405381da2222006d14b001a0e2415f805304ea019429a9469055e02742de821d2275019614392ef032600cc05b811f03060a1c9778193006602dc08f809d0396167c03240b7850e4f7440280ea80cb0a1c2b48245001207e411a803304020f6c0e687811fb203e49778189082a1f1c8c981d101d605c405b83fd04e63dc41f683c90626019437780d9057a21e42e185c7295d019615a80f2801b00348a58053857e0e3c15980d300664cf400492e904ca03c4032944304f500f618c800903020fac99e80f104fa54f40d083830482070a006c2870712452c15f83250066464c0e88053001a00f2029c287006606c413a82010efe07e406180cf103203ac29c80531e1e43cc09f812d1d32088c79d40538f324dec9bc808f00a5033e1438033040207e406183ed019e0064088819126f64de4162806a822306c413a877f0f320914088821f0b5216ec77e4111815238d409f853f1de90136205823105f6066ca7e84f905d60c8408892f103c6013214bc19126f64de414b806b077a51ea0c7c1b30492087c13b80fd04a1045e08b805a800f001c0c742c3800e14ba15fc00724dd0ad600388ea8567001c55f42a9800e2a72151c00716f90a760038c088533001c5b84287800e2b3213fc00715c509ee0038bda84f3001c59d4277800e318a13ac00718ad09960038c7884a3001c655424f800e2ff2125c007176d09260038cb0848f001c5b54245800e3272121c00719a508d60038c8e843f001c642421b800e2e1a10ac007155d08460038c24841f001c6244207800e2a22102c0071779080e0038bae8403001c5cd41fd800e2c320fcc007169107d60038b7283e7001c5aa41f1800e2d7a0f6c007165507ae0038b6483cb001c53a41dd800e2bda0ecc0071639074e0038c0283a3001c5f341b3800e32d20d8c007194906be0038cd8834b001c57c419f800e302a0ccc007177d065e0038cb6832b001c56c417f800e30c20bcc007174d056609d8705284502c6058814729bd016e2fb9153013100d60038ca3006a016c2da8c9e8293248c02c8340806b001c6519065000e05646438ca301b6324464c81790c3616bc01a817f0e621c940a4802682ff028c72640ef8b5e03ba0bcc0070a8a328a0acc15902f2016c64f4179800e328c2aa83b082b3001c1bf8ca2806b001c65185f3108210ec2fb8b4b192211b4228858f118e4ee40278159173a03242ac8ef91c5e124c01a415986060a9a077d07d006a248c0e88f4280b7001c651805b0472329a02dcc990b46156c8a58c590f02181402d893b11ca09242c0405ba29620bc62c4053877a0ed4a9e4035a0fa163c7754031800e2f9c0f78b1c8053008411b803300b60c14018806b000e047401482d500e60ed41df80350552490c0748539103253b43b690f10286014a01ac007023a1b9c374881929da1db49218053026e3c32018d14b000e019c010823700660214182811d24de00c406a92ef082a15a40c4807d27ba034c402878101ce00d49e788b304ee1c2c16b8927044a0daa069c007167607bc62b4085800e542a033c3050dd2538201ac007023a008411b803101aa4f742b4807d082a4bbc10a809d006a005c182803328d20994134946303721ae41518f9d0e520a9c02a94ed00ce02142d481088063001c10a809d060a00cc11b80210fda00c49bc83b5077e0a94373881929da1db4029813d1d2d00c600387ed042a0c1408e807d290a1e6406986e700620a9a069c81929ba40b202dc305006608dc010937b1f723f643b3805a817b01ec235405b823a01f406a8799011a056437383f1055200c605e80070062325c5a4844b184900c6003860503de2d940188b2a8067001c11b8021023a034c01980d5060a016c0688fb90f32521407782b30dce056640c902d02563cea077c3bf04f20792068c0d100b70c141f483a529ca087c0fd86b3063a016a068c0d1077e01ca019c02101a60fa41d2811d1fb24bbc8a58193060a0b34a3481a500660342073c00710ed03560038b7303de3292069c3e926f20ef40fd83bf004204749bd80d1860a0acca209160818314540af40b5829a30f2056cb0901fa2c02052c0ed08190266010800901e2002c2da85f726f64de41da814d2829021e810901b0912) (ReplayFast.packedGroup 6 0x81c0a5841128861e6405a821507da0e9402b8003051a045476580b702da006202bc1050e521f6437290690032015c76240b585be073418a843306ce09c4142822526d6000a059c105050e0acc003801b03ca069405292a51272222c059821502f60452059c6e7020a0a1c1598007003607941e8800d07ee069405292a5128222c420f82df2aaa041408a80a50eb64c042d782d90329006e082801a80e3041400d8105016621fc44085dd00e20fc46b484250ad20a82038c1150eb601c2059c105022a02cc3ad810503ca0acc05b81ab020a07942b4807d016a10ac10a40b78bd601c614381a500e2021a059c105040e0a1c0f282b30076006402b84490166085205ac3ed024e46440d440b3820a00341d28ecc814b1814043409f8082015c101408f8026090a043c013008501de009807c80df1d742d19304807b0e6401e406d825a055409981671cd501ae31b82c680bb205c40681ae80af015c13f80c903c9015e06380c303e1014e14080b7013d012e140804b15a6030c5a740518d2e4da2025c04115a5011e2a1925b2521011602281d1080206c2022c3fb07f2067a020c0c5018e005200dd33d0131004e9f894432a6e004c2da856927024de400d833107ea00a40058085014a00c406a80d3062a07e404582010f8605da00dc01b26f20ed41de937b008206440478351043201aa020c0130b6a54dc9f88287270215a4a2180a480374de41da937b02324e042b4819d0036142c287804106624df43628f110b3a173c2ae855f1c82011403586690cee462439d809d04d101069bd9379076a0ef4020401ba6f20ed41de937b003601063b6819103f601aa00dc0130b6a54dc9f8801b267a002a00dc0130b6e54dc03c834f2a6e01e400d937907820efc9bd93810ad24fc400985b5001a16dca21804708d2160c28c885d0fc21f6ca1287430e7a010412f80a502c1011ea9b807900364de41df83b526f64e042b493f1002616d4a21819d0b3a173c2ea855d0abe146c03587010e0a01dc02280410cee462439282a50316006404e8e2880374de41da937b270215a400985b70b6a54dc1dd86c50b0e52cca6b8191011e4cf403c869500d60a5c91681c1067e046c02e819500660062009c19d0336452c2b485432576004ca5981008027011c025819b0036510c0ce914b26f604641bd9379077e0ed40c28569030654dc9f88543020205641dd84690a321e5c3228012808f4de41de937b033a011a009c5430c4247342ee92bb029a452c0b5808f002607241c480510166014c0f782e516662d5c591951116a1014e56e8aa7156e111c56d4051839e096412f8729054a0064714921700ae491a009c16b016206ec009825b04a601440c0806d242e014c20e839680db107404340538a5207bc1c88b2480a34d2c05980e31f76419c15b8fea80271884a1a86ed00a2014c00980e3206e3dfc161906280270604130806d242e14a4090801280db40dc24190568027004c5588a8f1552083453d40138a52004c61b875d0169014e3368391071e2a8c2948c1280a30014933826103aa00540288391025d01467db8f55209a3f940f7806f0df5012e0cd819d0a7a0514168401b833a4dec9bc83bd0036011e0c981c48037510c0ce819b22964dec0c28569029a060ca9b93f102d6023c023842f03920e2400d806b00a201b40258b21154a307460f8c21018a10f4029406d98a2313c629833716622ad406280538b5e3b4a025c315085e0534025850f0b3604ec34a817d190231fc5628b41018a1132025c3150c3617742fa82ab06ca44f419a8ca700a62fa200dc19b22964fc49bd808f033a011c0e48389030610bc0b59379078206142b4814d2a6e006c09491c729d208ec36285dd0bea0aac03681a11c5203bc12f91e7039e321a023c19b26f6044c047816b26f20f040c28569029a452c0c19537033a4fc405881bb009608ec03593110bea011c8e386c5055606840ed838d01dd076e036904f02723b22077cb21154a307460f8c210a5203ba0d0cc51066e2cc455a80c51dad064e98d819283374fc4a9b819b001615a4a21938126f20fd405281d1050e06c410881f904ea022c01487c3062a05dc10040a5834207bc1e882a9034a085415980a50229068600581e503da07640fa827900520a4400a419b833606749bd808f0389066e9bd81910327027403541838ad2067417e818283170a1c15482b3034a081c148821483074dec089806b008e4e0409483bb269d01e60748078830306048189033091e40d20c0c1812092121482a41818912120c825417787ae073413980c3113e211c37e416782aa11e47404155825a04cc24784771cd904ce249849104a904b623183af092a11fc855411f8ae615d47b5411b8236095c158830681df10f4077411b84ae046c243846f1cd9046e730847b20e504462e8861e82034c447a940f98b46156c116407187f6469c49d88e5042e168c302855b0efa15fc0388823127220c446c93010ad61ed41c7818b0d0611cc10440cd8bea033207bc05524d103ce0ed8295194102b65f080fd17a5026e2da809a802b03cc0568015162207f48a58b0101ee510c57e811b161e053458385ed088d03de58580ad22962c0418a80151622044492881892a1e07a45818411020a0594a548a6281e702b400a8b1103fa2c248a585b51602040458540ad81e6)))) (q (q (ReplayFast.packedGroup 6 0x1762d1805c80a7068c029404d8bd20132064c3fb01f1031e25788c6818b051c11140c3823a045a060c11d00b5026608e8098806b00d456740bb819a02b205cc0cb0159024e1828092816f19ac1e140b589060072059c11f1ece15f487d40a58be60a9c2a4850280ff3d8485b8577218d017625b82290eba17a41d488dd223900c608e8031015a002400980628063520402e9481006202b4a4080e71ee201fa029c0531761027e34b80c108d5026e0e784c50039023e33891f48017002c14e40778eba1d7c621406d8172010a02bc15300ae3aa41458ee280af0a241468f8e8097130c036801c807b12fc08d801c8063464c018402d887a0072003c02d009600f4003402d822a00b4143805703ba0acc07e807680af012c99e8006809700b404c8006803b012c00e821f00ae3224405804b003a015c9ee8c8880af012c00e80131906015c0528c810bd6452c04f808f190e0f7c026408f8096007495d821e809b1d7400f404b8136012c026840724ae4c3c5c1404d8096026c02b80a527e2495c8a58ba5013e10ac5d1404b809a015c05281cd0502023c18882ff01660c949f8836f047e452ca8780630096006404f81891eda1db4215838d0f02344c2338bec8167023c17f831105be013404d840706de08fc9878c331856038c55384e31785023e02691710136101c8fb92a2809b015c04d808f0dea0132047c09b080e4c3c0bf93f10492015c052808f0186112c12840ada2961f3401d409b80ae02948a58817007617c41ef880d032e027c9f88249003e1d74128408f846e05e202bc05706c6038402d4057803a0d8c10f40458a6e039445b80d927d9007600e95310136452c04f801d0ad2105c02d807d014a07bc0228adb01fa2b52022d14b013e10540658aa708562b5200ec0132296027c02b80a503de011456e801d0efe0e3c047841700fa1e648d389411162026c141854f10222a04836816323ee104454a40458136452c04f804505a60072022c0130089015e0708057013704140ca81ef014a00240098248803b0fec20b838f003a026c0d9819503de029405a800922a601f412885dd28860424414409b803a026c05281ef15b62b5420b803f00ed026e00e8057a67e02d200ec35507f6105c02b810b003a026c05980a50a2e02b414884470bd22e8a056c10b062e02b2059c5f1299e111ca9b8bee81370f340858bf3052203b46568ba9111200840bd80a480af06cc1c78355082e015c0bf8251031e089c18b80b280af105c3f688190efe0e3c1aa9537034d007600e8c33185a00fca9b8c2e803b042c2ac809b0efe0e3c1aa87ed082e1e64056936101460e9418782dd003a3fb402b859f05c22ea40868ba2816b105c04c4045808a065c1b1836f080e029465c820b102e08fc5d5930f195232bc4278c34808b32cc02280a51912065c0f7914b15ba027c1698cb901fa32ba022ccb3032e17dc8a5809f008a00248a98c35071a0d8c6448caf0b4604341698cb8815b2fcc5f680ad17dd02ce0bf825102de02960f9823903e6452c04f80b316ae17d405b8fa916a61e0430e859f016a0dbc5a0838f07ee2d6430280a526020f2ca9640b783e602cc4088b56816b02cc5ab82d303e502ce0598b4103e602dc591950f031202d45a9914b2652027c0f08b59105e181449d88e525862d4205bc3d9016a2d4c8a5809f16a2245c3308106816b02cc9f88b408167004c5a9914b013e03f45a840a5a296027c4178941116229b41158151162e0b9c208862d160a07a4068818901762c8a04fc09f0216029462780b518ce02cc8a891a72a6e3182059c0a5189e02cc632893922724f6c62f40b5aa62027a059c09f05a609da04fc09f189e029613b836316660dbc6328407102e0d7411f930f171a3174608884f18bd027e20b8ab703de2ccc02d8276811f0fdc1fd8c6680eb041403e404586b61df43c08c668017524c005952f033e01d40ec9167124e44dc02291a70026074a03ac00b033e1d7c1ec953304f60c5c03a801f03a5002e154819f0ebe0f6400581d90be200c49f881d3003e03aa005c32506c6002a03ac5e9049d00b61b180068037006c09e813f2025006e72a81431cf9001e8a58007009a15a4021802d0075001e026801b034a0a1c0528007254a01d449c404d874e0794a408215013e17c44598927226e4b9440681a5014a207c159808f009a0aa204fc3a725ce0772047d471010d01e640b802a80eb44e49ed811480bb01d4100404183d607bc045403b80ba006c0209445007501d60f78014807701d437285f9023a03a40098539099638dc050807901ba52b49b8822100aa00ec8ef91ad055a1c94a91849a80eb047403a408583a60b8c1254071823a027a020c05d00360474a8294d1002601f400480d501a600a43c2801900fe010404283a500e1021608e9505002601f4004802900fe01048c981710062006406994d101aa1e1430280850f32345c0b281f909420802038c00d00e101fe11a81ef03e101c63cc8eca80bb006c08e8071061a0e9c13293f106c6101c11b8f9904860a6489a8205101a01743c08605039a083c219882f0f320ffc1c6827312763fb414e8895016901c60738009011d006e00d810503b9015e1d2935d0e0e01fca52401baa0a0414159828707ee00340388805034a001c00d81e507a20294952893b12822254458841f0166) (q (ReplayFast.packedGroup 6 0x1e6472a81311d8214e400c404d801a0c34026914b27e2524c046879900350136006830d0016524c8a593f1080e01cc046879900924782021c363001b0474006402fa1c6421408a90da804300bc0104041831a009c094403f821603ac05a8e5a8077054c04f4007800e00fc563836f15ca0d8c53783df229600ec9f88ab915ce010c0268ade807f105c01d8ae700c62aa4009807d007e2b948a58ab907160c5402f925100822a5a01fc03b15ce105c009803f00f9018e003806300ce010c2da828280cf2b7c003806300762b9c956893b1046452c55c838f29e61d6c40880ba80c72b9401d8ae70026018c01fc03f15bd017e01d8ae7000e0a442a78a82807708e400340319ce600c485a80cb02a600ec864817323da015402f830f255d017e02a8ee9026a3e4406590c900ce0024144828f20121cb4866403180be1534018405f8c223f72018c0f1007642d473980310016049409890091e4e3ba404b907b022e1ce486440319ce600ec01890b4807739cc065803b02a500c6003806f20f6045c864806f20f6153439587390e3e433480490cf0062098c739824d04b23f3402f8f90806345c4018802d958e00b4564406f81fe4e8c0b98f911dd243341479457001101761538009810e01bc53f8a8500ba101c004405d81162a340038815151601741d48444801300249878a7a8117002453d9329000d01be0378a8b229629f407e8a8480df01bc8a58a7c80df01bc53d857106aa0e3c3c0808b0f32001c408839a8117105405c406f8012001c02d8015229629f42158a84808306249f54009801200540208a8b22ce24b446e82e9150901061b780068077231c8644031883a411a017c02f016a0454806402f9fe202cc7fa40219fe6405c08c810d0a1e402a006d14b000e008401780ad01ce0f7c00680d50082034c009804d00f900860108006801b15a4a9880070062524c04c914b007600bc00681ef011609d403782448063105405c9493000e4bbc7ec815d06c200c20aec00d000e00bc8a585690082039c0f7827500c601be3c0806e82b305640ae412d82d604b405a80eb20e905ae86b908d01ba42e20b3c28f0251027e04f908882cb0ed470741018a1e079a074c0e920fa3974080906e81d3059400e80e92151059673480e11ce905760ae908082c71f740f341618c2a0ae20aed0ad01d239e2094c129172905660ac80dd01de398a0acd075022639ba0aace2b09be39ba0a9c15301ba03bc73341539ce6044c83d4151a1c2044c744414b821a045c73c4147828e052c07c81071d05052e73780cd2171051e74490f50202430a0a2ce93219a03a4850413d82763a0c73181151d1104ee09d908d019a425a09dc117003a43d2097c12f1cde3a0c0708e62825f04bc846810120e904be00e80e92171046e089810b2119029e0978e88807300e484a90df02263a1a01cc0392112042c7334039816a007473f40338b1e4bd40ae402f820a001c01c81f9001600cc0f6802f0ad2452c9778247014e09e2017c13b03ea00e40fc800b005d00ce003811b0066005208dc11b0277452c13c411b86aa00ec08d8133820a001a08dc11d007207e417383f7079e003420f88ad2272046a017c02f026500e61869493229609e401c838d28de07b201cc40703ea452c13c913503da0c540098039048d04de825903101c640f2099c013048d046e43a81ea813f39fc07490b48103020404f41198236046407181151ffd018603082330aee15cc7ae412b9da23bb408a8eea81e7399406e8e708187421c85980e91cf9025e02a84f124850086010803181324ba40184085810a46b491840858ee6489428e402991b604ca005c11d05be002c061914b005202142da82bb036e1e640f3950f03d2035c1da83bf026e050c04b85431de9025e04e80b124f217cc2a686e9054a0ecc964408580164c9c009800b029a00a48a580c3012e02a409b8143010a0e148d682c10a8644ac06b80b11de902160058239026e04ac01480a90026002c0a6914b018602140c3879901ae03cc09d80b11e4203847994085826e04ac01480a90026002c0a6914b018602143cc80d701e604f407c80e1213504f687d80e3212503ce77380b11e49021601480a9013a002c0a68450805303cc014800b2296030c2da91f7080e105404240f38016452c06180f31016205c009808481e74a8c00540858f3204f40a180d70a8639f2014c00b05be45c48a580c30472150c009879901ae006a005c0292326047416f814b28de101c8c5808505c6002c0fb4085a32604740a593f1010a0b7ca3783630546005410d82051f322034149819880ef1e043be807718f9035e07981ef01ad04ee77e80e11db104ce7cf83828253080c0828a83082e07bc060801480bb469c02e893902d644e44298129122d04be73b84df1c6103c62fb80091f5203c2096d0ad01c24202094c3df07ba0052093c80b0055048607680e32109047e84c80b521f1015e0d6818d01d6015a08dcff52002038480b41199fe603e47f7401d8916007208bc48d00390456244801c8227121c00e410d890a0072085c491003904262d4801c820f120400e410188fe007207cc47d003903be23d801c81db11e400e40eb88ee0072074c4750039038e239801c81c311c400e40dd88de007206cc45b0039033624a801c8197124c00e40b3891e007203fc0b300fd) (ReplayFast.packedGroup 6 0x92007c0e3001e02243d7805f01ba431a014c0e1017a00a40eb943701ae010c09c81e701623b12021c00700da000c0f380b10085011e0b681c100e6049402388db017a075c1c34047808e01c409281050382054c03e81b700ca01cc04181e700c602b407080b1023e3c3c86990a7027203648e54083808e027a038c071008f011c46d8d68808f1c240234071836e04cc2e780712ab20274041407182d603840b68125020a07040a9807d036e01cc3b6809f00e2075c357409f824a022e8a5879880e3548418080708113003c3d28088810f05ac38e80ae8103132c21b80ae80e3429486880dd21e101a604590e51d1603bc863406781da04e4715405b80ce01c402d80ef1d19019e87390b5020e39fa02dc0ed00e1003e0078136806f137c0b340259d6a037475b400f801e03740869040804710747fc401d822e01aa007d03501da40ba004c009003a003c0128158803b0024007801d1cde39e40768e88803b007406580ef218500768708107215900260078009003a051c069910f020e433200ec01d001e04bc0698144803b03f44634009801e0074097803709ca008c0a380691c66019c12f82591ca20294723828909e6002201bc00f003a051c463812e8047003c00e8147025e03f405b81ca803b034c749400f801e007421d813d0046016c0804023803a003c0a58150803b01bc00780370046007473c80b51d0602ec749401d801e00dc011801d0226435c05d90ea806f33d40898de88047036c0408162801f003c01b80b9004603f404380cf00aa02448f6809e812303f406784cb015a057c04840b99c02371c335810e804701bc05c40179f3a005c01180be817302e401b90810236049401b9081001e425c7ce80170046046c05fc7dd010502e601b800f01e6231c04fc09f21c100de0078e631d120096335922d0cd602fc043400f804a398c0078e83016639e401b8e8f01fa0d3a01bc00f0f5a3a0a007c0f3006e160c67a800e806f33d4048823c804b02e406680cb01ce435c0b98fa301fe3bec28780fd02923cc41a78f47006e009487f40e7819603cc0738de901f6160c00740fb81e6039c6f48091810e003c02a934f0c6e18cc048856281e7049411e40e781a605aa05cc6a90276032c84080d32141016e05c8f510a12391402d40e189624bd2061c139000d022e0458e71019642ca04bc0c301e6044c077907880e343240658e72806701c4033830f012e00ca03bc10b01e101c6038806700ed03467758ed301ba3b7a051cedd01c23b4204ac1151f4101de051809a80e3019c051803f0026056a02dc1610bb601c407340218e621ca402d802101a6004c0db81b9277200f47cf826c80b70084069810b0e52045c08c87170e624ee4009809501f6034403b805a823f019408f4077802607040de812100ca3e7c05e88db04ce1d541c1821301ae485c00580771ff2404c086902281af035c8519111021a43ba090c66f23d61db427792d281a300840698013012a4ee43988729007a03447cf81bf04d9034606980130e52019408b810b038603441cc879901ae0232068c0130e5200f47cf8731022e452c3cc817d011a13a4714806c812b008406980130e62046439480d11f3e0254235875501464f049af40d18042034c9dc872901a1022604480e381c6043406e90c481c741dc076909881a3028c01e4089a1c60484858405b837a146c2ea84d103d20ef40b4809d011100be85990e501c6421a010c10b02ee4ee4397872902321c5c398812d006201ec009805b08d61d54a1b8135005e008400580d1242d05de38b82ef02ed04b639787292772026a08ac10d1f0903e6769810d1df103a609c8031000e137c096872901e100c607c803081ab02b4280872901a900fe074803f01d2045472f80dd1cd5056e18781d703be056a02cd1ed030e01640e5411fa296035e06b806c822b03a4077811320e10106153804081f3045405980f8822b045407580b520e5045683f80e1215503e601880f9022a41ba017c02f023e02cc086909082ff09ac13782fb055905f63988268806300c483e907101da422a018c0312152038c86a403181ba043485b400d80620032067c0cf001905860b0800c824f049c006414f829e003203cc0790019016e02d800c814b02940064045808a00320bdc2ed0019003e007800c808f011c00640e581ca0032088c111001905e6199800c805700ac006414982920032060c0c1001905de8e6800c82af055c00640af815e00320b8c29b001905be92e800c82db4aec006416baaca00320aed3e70019054e97f800c829b0de40064135a2560032099d291001904a68d0800c824b16d400641199022003208bc80b0019042e40b800c81fb14dc00640f18c420032073c61d0019036e30d800c81ab186400640d38c2e003205dc613001902e6308800c815b17cc006409f821643d204cc14d0019025e06d800c811b023404b8e7d021a3a2a04bc11702264392046d09b1cca032c843408b81da041c73e4087a7b20032039c5b9001901c600685b9000101be2a1800c80cf151400640638c3e003202fcf59213615f4839404d9f3a005c934400d801a04ca021c4db09be3b6200cd01301ba3fe2006c04d001a0c3402182370016452c9f8840700be02343cc801900e614e402480711d81017ea49800c803300349f8914b046e002c186811d011a))) (q (ReplayFast.packedGroup 5 0x77c01c81290066008439b8123000e0424013400f88a619d40078010802f000402c400b800205bc0058049002600cc032817501620212005c013002e0064025800b01e1006601f80f70095005e009803300ca0264019817508d63e7431981c7013602c40248084802b0e940bf400f80d605e4a07400d95de2b4457d85a30ab607fa004c139026239f2002c605000a03245388aed15760f4400f4005959200d453585a3260d00060928073000a005c0928073000a003c0378111001a00240a78000801b01bc6b487090d4250fa000c07301e60494082806f0002047c006400f800a01cc00480f3024a041403780010216045c08f8017001b022c0464009800a0494082807300de0004032814d02d6042c08f800b099602b40378009019e023436d86e101e900260568f9f02e609a4182873100890016092810500de00040398005015a05340b58087295a02bc085803d0e2e53ec08f805500d201ac9a74005824a0414037800100e6001406380090216045c08f808b012d00260008073000a031c037803a800b01bc000810500e600f491693b9069e248c2c78009000a003407680cb00ce0554003400d8012003405380c31c61003609f80ef000e137c770400580e601bc000803d02e605b4092810500ca00140068e7721c63d147769227051e485c1918014801b00040398125001a041c73d87a1001e016a006c00100e6049485887a1001a003e00e806880171c74040400180de0494082806500e6000402380bb0016003c0058047036e0494082806500e600640478173295a02bc072872502ca07a200cc105008e002c00c8025022e04940e08153036e01cc043807d023e008a012c0bb022e01cc000812511b601ac8fa84cb0142037c0574019808e045c092808b0016011c08b8125020a07040a9811f20a2006496281870049006603981250382054c08b811f00ca000405d800f010e00ba007c07b235a103c04891db26e21ba4062400b808e045c0b68125020a07040a98073001e006400580bd03ae50dc08f9051004b0f14872400b81c204940e08073023e002c130802e80170494039811f20a2421c809800b083a00b200cc047022e027a007c047022e04940458073024a011c0828021022e05b40e0815300fa06dc0328029001e1d6c08f80e10b3e000c00c82610047008c07680dd00bd008e83c810d218d006600c9079200e411426d8143083a2b1a00cc0ed01ba00643da8dcd20723d6c6e780230286246448d857b0af22b2400388310281003e092807300ca07040db802901c201f40078261024a01cc03281c1036e00a407081b7024a0194039914b03ce010c058800b0272) (q (ReplayFast.packedGroup 4 0x1cc08f80ab078e00249158e34800f1e6408e811f00350016000801300f201d2001c1050002049c0b6800300021ae4039853f0152026c21d80790019000e0008157000e002c2f680010d7201cc29f80a9013621040b68079000611640098065229605fc00a8389242e0012005c00308b200040b68079006a002c57d860501922bb2005c1270001000e000853f00e602a4081400180de000c00080770016004c0788117001e004401f804b0e521cdc0b78e29053e005a008c03300fa0e7c0da82630f320062007c00101e2046400180130022003c05e825d013218fc319869d00a20084049401181e2077c38e8134801f004c000809b013208f2001c1530026000c0078f9f00220a7c026826b009e0d2c05e401180020262007c00100160044007401980fe018407680b3023e42fa008c0ad27aa02bc38b815c801f000c00080110096013c009800e802f00cc02b805c8023005c001c013000200cc032800b000600c401f826104b6004406880a301d602d476740118002002c0188013006601f4008810901aa010439490de802300c406a803301d1000e019807d02e204a40bd801101360e1405e863f0c661a7400c875500a2094c00e8053021246d43be8095006e000a00ec12b01f202cc05a8ed480330c1404980210e890046019807d03ae) (ReplayFast.packedGroup 1 0x200ac093801322961e6429f80730132001400180790152001c39b80c1023a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36815 : (runProg 6 (evenMask 217) (s36815,get4 s36815 0) p36815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h76 h79 h80 h84 h103 h106 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36815 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3261 u111 111),Z7654,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4492,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5571 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z6656,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z127 65),Z3547,Z7743,(R u65 Z127 65)⟩,⟨Z1095,Z4803,Z1095,Z1095⟩,⟨Z1828,(R Z5710 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6863,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3794,Z7825,(R (R Z324 u15 15) u39 39)⟩,⟨(R u84 Z1238 84),Z5090,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1973,Z6052,Z1973,Z1973⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7026 u64 64),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u76 Z497 76),Z4142,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1409,Z5432,Z1409,Z1409⟩,⟨Z2212,Z6420,Z2212,Z2212⟩,⟨(R u60 Z3009 60),Z7522,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3328,Z7675,(R u65 Z24 65)⟩,⟨Z927,Z4546,Z927,Z927⟩,⟨Z1650,(R Z5601 u106 106),Z1650,Z1650⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z6708 u64 64),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u84 Z183 84),Z3591,(R Z7762 u64 64),(R u84 Z183 84)⟩,⟨Z1140,Z4825,Z1140,Z1140⟩,⟨Z1851,Z5742,Z1851,Z1851⟩,⟨(R u113 Z2615 113),(R Z6900 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z356,Z3863,(R Z7851 u64 64),Z356⟩,⟨(R u93 Z1293 93),Z5116,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2028 103) u111 111),Z6128,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u120 Z2873 120),Z7135,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u76 Z548 76),Z4188,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u84 Z1450 84),Z5464,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2243,Z6484,Z2243,Z2243⟩,⟨(R u60 Z3054 60),Z7546,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,Z7699,(R u1 Z42 1)⟩,⟨(R u84 Z1018 84),Z4616,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1733,(R Z5633 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z6770,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z251,Z3642,(R Z7781 u64 64),Z251⟩,⟨Z1165,Z4847,Z1165,Z1165⟩,⟨Z1868,Z5802,Z1868,Z1868⟩,⟨(R u113 Z2708 113),Z6980,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z372,Z3886,Z372,Z372⟩,⟨Z1349,Z5138,Z1349,Z1349⟩,⟨(R u103 Z2063 103),Z6220,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 Z2889 120),Z7259,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u76 Z611 76),Z4366,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1492 93),Z5510,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),Z6540,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7590,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R Z7722 u64 64),(R u1 Z89 1)⟩,⟨(R u84 Z1034 84),Z4730,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1789,Z5666,Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6842,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z288,Z3716,Z7803,Z288⟩,⟨Z1203,Z4870,Z1203,Z1203⟩,⟨Z1943,Z5968,Z1943,Z1943⟩,⟨(R u120 Z2772 120),Z7003,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4022 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,Z5164,Z1375,Z1375⟩,⟨(R u109 Z2128 109),Z6364,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2962 60),Z7364,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z722 u77 77),Z4426,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1527 93),Z5532,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6596,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3201,(R Z7632 u64 64),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3294,(R Z7659 u64 64),(R u1 Z8 1)⟩,⟨Z883,Z4510,Z883,Z883⟩,⟨(R u93 Z1583 93),Z5579,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2442 16),(R Z6672 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z141,Z3563,(R Z7747 u64 64),Z141⟩,⟨Z1107,Z4808,Z1107,Z1107⟩,⟨Z1832,Z5716,Z1832,Z1832⟩,⟨(R u49 Z2587 49),Z6869,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3813,(R Z7831 u64 64),(R u103 Z333 103)⟩,⟨(R u120 Z1242 120),(R Z5095 u106 106),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u103 Z2004 103),Z6068,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z7030 u64 64),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,⟨Z1413,Z5441,Z1413,Z1413⟩,⟨Z2224,Z6436,Z2224,Z2224⟩,⟨Z3038,Z7531,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,Z7685,(R u65 Z28 65)⟩,⟨(R Z957 u20 20),Z4554,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1656 u80 80),Z5607,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2493 49),Z6719,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3613,Z7769,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1145,Z4829,Z1145,Z1145⟩,⟨Z1855,Z5760,Z1855,Z1855⟩,⟨Z2628,Z6950,Z2628,Z2628⟩⟩,⟨⟨Z360,Z3874,Z360,Z360⟩,⟨Z1321,Z5121,Z1321,Z1321⟩,⟨Z2043,Z6144,Z2043,Z2043⟩,⟨(R u120 Z2877 120),Z7148,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u79 Z556 79),Z4322,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1468 29),Z5471,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2250 60),Z6496,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3061 60),Z7559,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,Z7705,(R u65 Z62 65)⟩,⟨(R u84 Z1022 84),(R Z4656 u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1750,Z5645,Z1750,Z1750⟩,⟨(R u113 Z2517 113),Z6809,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3649,(R Z7786 u64 64),Z267⟩,⟨Z1180,(R Z4852 u106 106),Z1180,Z1180⟩,⟨(R u45 Z1880 45),(R Z5838 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2731,Z6989,Z2731,Z2731⟩⟩,⟨⟨Z382,Z3992,Z382,Z382⟩,⟨Z1354,Z5143,Z1354,Z1354⟩,⟨Z2067,Z6244,Z2067,Z2067⟩,⟨Z2893,Z7276,Z2893,Z2893⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4376,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5515,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2308 45),Z6556,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7598,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3503,Z7730,(R u1 Z99 1)⟩,⟨(R u84 Z1038 84),Z4756,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u103 Z1808 103),(R Z5673 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2550 113),Z6848,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3724,Z7810,Z292⟩,⟨(R Z1222 u20 20),(R Z4883 u106 106),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1956,Z5988,Z1956,Z1956⟩,⟨(R u120 Z2776 120),(R Z7008 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4030,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1383,(R Z5177 u106 106),Z1383,Z1383⟩,⟨Z2156,Z6372,Z2156,Z2156⟩,⟨(R (R Z2993 u106 106) u124 124),Z7380,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z4442 u106 106),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1531 93),Z5540,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z6612,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,Z7638,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3304 120),Z7663,(R u1 Z15 1)⟩,⟨(R Z907 u20 20),Z4518,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5588,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2472,Z6683,Z2472,Z2472⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3572,Z7751,(R (R Z166 u12 12) u20 20)⟩,⟨Z1116,Z4814,Z1116,Z1116⟩,⟨Z1836,Z5723,Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z6876,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,Z7840,(R u79 Z340 79)⟩,⟨(R u120 Z1247 120),Z5101,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u103 Z2013 103),Z6088,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2831,Z7087,Z2831,Z2831⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z4164 u106 106),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u60 Z1426 60),Z5448,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2231,Z6452,Z2231,Z2231⟩,⟨Z3044,(R Z7538 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z7689,(R u65 Z32 65)⟩,⟨(R u84 Z967 84),Z4572,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5612,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6725,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,Z7773,(R u65 Z221 65)⟩,⟨Z1149,Z4836,Z1149,Z1149⟩,⟨Z1859,Z5774,Z1859,Z1859⟩,⟨(R u120 Z2660 120),Z6963,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 Z364 16),Z3878,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1328,Z5127,Z1328,Z1328⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6168 u64 64),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2881 120),Z7153,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u76 Z594 76),Z4331,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1477 29),Z5480,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2259 60),Z6512,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3068 60),Z7571,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3470,Z7710,(R u65 Z66 65)⟩,⟨(R u84 Z1026 84),Z4676,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1760 u106 106),Z5654,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2522,Z6824,Z2522,Z2522⟩⟩,⟨⟨Z276,Z3690,(R Z7795 u64 64),Z276⟩,⟨Z1191,Z4858,Z1191,Z1191⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5852 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2754,Z6993,Z2754,Z2754⟩⟩,⟨⟨Z395,Z4000,Z395,Z395⟩,⟨Z1358,(R Z5150 u106 106),Z1358,Z1358⟩,⟨(R u120 Z2072 120),Z6268,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2927 113),Z7312,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4388,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1503 29),Z5521,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z6564,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3180 u64 64),Z7608,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,Z7734,(R u1 Z103 1)⟩,⟨Z1042,(R Z4761 u106 106),Z1042,Z1042⟩,⟨Z1820,Z5679,Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z6854,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z296,Z3758,(R Z7816 u64 64),Z296⟩,⟨(R (R Z1227 u20 20) u56 56),Z4889,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1963,Z6004,Z1963,Z1963⟩,⟨Z2802,Z7012,Z2802,Z2802⟩⟩,⟨⟨Z479,Z4046,Z479,Z479⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨Z2189,Z6388,Z2189,Z2189⟩,⟨(R Z2997 u106 106),Z7493,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u16 Z792 16),Z4462,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1535 93),Z5546,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),(R Z6628 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3232 u64 64),Z7644,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3313 u124 124),Z7668,(R u65 Z20 65)⟩,⟨(R u84 Z923 84),Z4530,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u16 Z1614 16),Z5596,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2482 u111 111),Z6696,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R u76 Z176 76),Z3579,Z7756,(R u76 Z176 76)⟩,⟨Z1133,(R Z4819 u106 106),Z1133,Z1133⟩,⟨Z1846,(R Z5736 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2605 113),(R Z6883 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3858,Z7846,(R u103 (R u79 Z344 79) 103)⟩,⟨(R u93 Z1281 93),(R Z5108 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),Z6096,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2869 120),Z7111,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4172,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1442 76),Z5458,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2238 u111 111),Z6468,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3048 u124 124),Z7542,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,Z7695,(R u1 Z37 1)⟩,⟨(R u84 Z972 84),Z4588,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5619,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6740,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,Z7777,(R u65 Z233 65)⟩,⟨Z1157,Z4840,Z1157,Z1157⟩,⟨Z1864,Z5788,Z1864,Z1864⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6974,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R u16 Z368 16),Z3882,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1335,Z5132,Z1335,Z1335⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6192,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u120 Z2885 120),(R Z7171 u64 64),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u76 Z601 76),Z4346,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1486 93),Z5497,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u76 Z2286 76),Z6525,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7581,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,Z7716,(R u65 Z70 65)⟩,⟨(R u84 Z1030 84),Z4702,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R Z6838 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z284,Z3707,Z7799,Z284⟩,⟨Z1197,Z4863,Z1197,Z1197⟩,⟨Z1930,Z5868,Z1930,Z1930⟩,⟨(R u120 Z2762 120),Z6999,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4008,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1368,Z5156,Z1368,Z1368⟩,⟨(R u120 Z2076 120),(R Z6292 u64 64),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2942,Z7356,Z2942,Z2942⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4414,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),Z5526,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6580,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,Z7616,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3539,Z7739,(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z4767,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z5700,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z6858,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3763,Z7820,Z300⟩,⟨(R u84 Z1232 84),Z4897,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1968,Z6020,Z1968,Z1968⟩,⟨(R (R Z2810 u39 39) u56 56),Z7016,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u76 Z486 76),Z4134,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1404,(R Z5424 u106 106),Z1404,Z1404⟩,⟨Z2204,Z6404,Z2204,Z2204⟩,⟨(R u60 Z3003 60),Z7509,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 (R (R Z800 u12 12) u15 15) 16),Z4474,(R u16 (R (R Z800 u12 12) u15 15) 16),(R u16 (R (R Z800 u12 12) u15 15) 16)⟩,⟨(R u29 Z1555 29),Z5557,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),Z6644,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,Z7650,Z3242,Z3242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3263 u111 111),Z7655,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z5572,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z6660,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z128 65),Z3548,Z7744,(R u65 Z128 65)⟩,⟨Z1096,Z4804,Z1096,Z1096⟩,⟨Z1829,Z5711,Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z6864,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3799,(R Z7826 u64 64),(R (R Z325 u15 15) u39 39)⟩,⟨(R u84 Z1239 84),Z5091,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1974,Z6056,Z1974,Z1974⟩,⟨(R u120 Z2817 120),Z7027,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4144,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1410,Z5433,Z1410,Z1410⟩,⟨Z2217,Z6424,Z2217,Z2217⟩,⟨Z3012,Z7523,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3333,Z7676,(R u65 Z25 65)⟩,⟨Z934,Z4548,Z934,Z934⟩,⟨(R Z1653 u80 80),Z5602,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2490 49),(R Z6709 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3594,Z7766,(R u84 (R u76 Z184 76) 84)⟩,⟨Z1142,Z4826,Z1142,Z1142⟩,⟨Z1852,Z5745,Z1852,Z1852⟩,⟨(R u113 Z2616 113),Z6905,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,Z3866,(R Z7852 u64 64),Z357⟩,⟨Z1304,Z5117,Z1304,Z1304⟩,⟨(R (R u103 Z2029 103) u111 111),Z6132,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u120 Z2874 120),Z7138,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u79 Z550 79),Z4314,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1451 76),(R Z5466 u106 106),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u60 Z2245 60),Z6488,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3055 60),Z7547,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3422,Z7702,(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),Z4620,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1735,(R Z5637 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6776,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z261,Z3644,Z7782,Z261⟩,⟨Z1167,Z4848,Z1167,Z1167⟩,⟨Z1869,Z5805,Z1869,Z1869⟩,⟨(R u113 Z2714 113),(R Z6981 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3978,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1350,Z5139,Z1350,Z1350⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6228,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2890 120),Z7265,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4368,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1493 93),Z5511,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),Z6544,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7595,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,Z7724,(R u1 Z90 1)⟩,⟨(R u84 Z1035 84),Z4753,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1791 u39 39),Z5667,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),Z6843,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z3718,Z7805,Z289⟩,⟨Z1204,Z4871,Z1204,Z1204⟩,⟨Z1948,Z5976,Z1948,Z1948⟩,⟨(R u120 Z2773 120),Z7004,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4024 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1378,(R Z5172 u106 106),Z1378,Z1378⟩,⟨(R Z2133 u106 106),Z6368,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,Z7370,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z767 79),Z4428,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1528 93),(R Z5535 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),(R Z6600 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,Z7633,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3298 120),Z7660,(R u1 Z9 1)⟩,⟨(R Z904 u20 20),Z4512,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1590 93),Z5580,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2444 16),Z6676,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3564,Z7748,(R (R Z162 u12 12) u20 20)⟩,⟨Z1108,Z4811,Z1108,Z1108⟩,⟨Z1833,(R Z5718 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6872,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3818,(R Z7832 u64 64),(R u79 Z334 79)⟩,⟨(R u84 Z1244 84),Z5096,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2007 103),Z6072,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2822 120),Z7034,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4154,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1414,Z5443,Z1414,Z1414⟩,⟨Z2225,Z6440,Z2225,Z2225⟩,⟨Z3041,Z7532,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R Z7686 u64 64),(R u65 Z29 65)⟩,⟨(R Z958 u20 20),Z4556,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1657 u80 80),Z5608,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2494 49),Z6722,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z194,Z3614,Z7770,Z194⟩,⟨Z1146,(R Z4831 u106 106),Z1146,Z1146⟩,⟨Z1856,(R Z5769 u106 106),Z1856,Z1856⟩,⟨(R u60 Z2636 60),Z6951,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u16 Z361 16),Z3875,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1322,Z5122,Z1322,Z1322⟩,⟨Z2045,Z6148,Z2045,Z2045⟩,⟨(R u120 Z2878 120),Z7150,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u79 Z557 79),Z4326,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1470 29),Z5472,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2253,Z6500,Z2253,Z2253⟩,⟨(R u60 Z3062 60),(R Z7565 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,Z7706,(R u65 Z63 65)⟩,⟨(R u84 Z1023 84),(R Z4666 u106 106),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1751,Z5646,Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z6815,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z270,Z3651,Z7789,Z270⟩,⟨Z1181,Z4853,Z1181,Z1181⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5841 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,Z6990,Z2734,Z2734⟩⟩,⟨⟨Z383,Z3994,Z383,Z383⟩,⟨Z1355,Z5146,Z1355,Z1355⟩,⟨(R u120 Z2068 120),Z6248,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u49 Z2895 49),Z7285,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4378,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1500,Z5516,Z1500,Z1500⟩,⟨(R u45 Z2310 45),Z6560,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7599,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R Z7731 u64 64),(R u1 Z100 1)⟩,⟨(R u84 Z1039 84),Z4757,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1815,Z5674,Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z6849,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,Z3733,(R Z7811 u64 64),Z293⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4884 u106 106),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1957,Z5992,Z1957,Z1957⟩,⟨Z2780,Z7009,Z2780,Z2780⟩⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,⟨Z1384,Z5178,Z1384,Z1384⟩,⟨Z2157,Z6376,Z2157,Z2157⟩,⟨(R Z2994 u124 124),Z7386,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R Z4444 u106 106),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1532 93),Z5541,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z6616,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,Z7640,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3305 120),Z7665,(R u1 Z16 1)⟩,⟨(R u84 Z920 84),Z4520,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1594 93),Z5589,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2473,Z6684,Z2473,Z2473⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3574,Z7752,(R (R Z167 u12 12) u20 20)⟩,⟨Z1119,Z4815,Z1119,Z1119⟩,⟨Z1837,Z5724,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z6877 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3825,(R Z7841 u64 64),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1254,Z5102,Z1254,Z1254⟩,⟨(R u103 Z2015 103),Z6091,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2833 103),Z7099,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4166,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5449,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2235,Z6456,Z2235,Z2235⟩,⟨Z3045,Z7539,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z7690,(R u65 Z34 65)⟩,⟨(R u84 Z969 84),Z4584,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5615,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6726,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,Z7774,(R u65 Z226 65)⟩,⟨Z1152,Z4837,Z1152,Z1152⟩,⟨Z1860,Z5778,Z1860,Z1860⟩,⟨(R u120 (R u84 Z2661 84) 120),Z6966,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z365,Z3879,Z365,Z365⟩,⟨Z1329,Z5128,Z1329,Z1329⟩,⟨(R (R Z2055 u39 39) u56 56),Z6180,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2882 120),Z7156,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u76 Z595 76),Z4332,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1483 29),(R Z5488 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2273,Z6516,Z2273,Z2273⟩,⟨(R u60 Z3072 60),Z7575,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3471,(R Z7711 u64 64),(R u65 Z67 65)⟩,⟨(R u84 Z1027 84),Z4686,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1761,(R Z5656 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6826,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,Z3691,(R Z7796 u64 64),Z277⟩,⟨Z1193,Z4859,Z1193,Z1193⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨(R Z2755 u56 56),Z6994,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z398,Z4002,Z398,Z398⟩,⟨Z1359,Z5151,Z1359,Z1359⟩,⟨(R u120 Z2073 120),Z6272,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2928 113),Z7323,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z696,(R Z4394 u106 106),Z696,Z696⟩,⟨(R u29 Z1504 29),Z5522,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),(R Z6568 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3181 u64 64),Z7610,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,Z7735,(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z4762,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,(R Z5691 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R Z6855 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z297,Z3759,(R Z7817 u64 64),Z297⟩,⟨(R u84 Z1228 84),Z4892,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1965,Z6008,Z1965,Z1965⟩,⟨Z2805,Z7013,Z2805,Z2805⟩⟩,⟨⟨(R Z480 u12 12),Z4048,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1395,Z5186,Z1395,Z1395⟩,⟨Z2197,Z6392,Z2197,Z2197⟩,⟨(R (R Z2998 u106 106) u124 124),Z7503,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4464,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1536 93),Z5549,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z6632,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3233 u64 64),Z7645,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,Z7670,(R u65 Z21 65)⟩,⟨(R u84 Z924 84),Z4532,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u16 Z1620 16),Z5597,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z6700 u64 64),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u76 Z178 76),Z3581,Z7757,(R u76 Z178 76)⟩,⟨Z1134,Z4820,Z1134,Z1134⟩,⟨Z1847,(R Z5737 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6889,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3859,(R Z7847 u64 64),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 Z1286 93),Z5109,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6100 u64 64),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u120 Z2870 120),(R Z7117 u64 64),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4182,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u84 Z1444 84),Z5459,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2240 u111 111),Z6472,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3049 u124 124),Z7543,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,(R Z7696 u64 64),(R u1 Z38 1)⟩,⟨Z988,(R Z4596 u106 106),Z988,Z988⟩,⟨Z1712,Z5620,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6741,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3637,Z7778,(R Z244 u77 77)⟩,⟨Z1158,(R Z4842 u106 106),Z1158,Z1158⟩,⟨Z1865,(R Z5796 u106 106),Z1865,Z1865⟩,⟨Z2681,Z6975,Z2681,Z2681⟩⟩,⟨⟨Z369,Z3883,Z369,Z369⟩,⟨Z1342,Z5133,Z1342,Z1342⟩,⟨(R u103 Z2060 103),Z6196,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u120 Z2886 120),(R Z7172 u64 64),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u76 Z605 76),Z4350,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1488 93),Z5498,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6528,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7585,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R Z7717 u64 64),(R u65 Z71 65)⟩,⟨(R u84 Z1031 84),Z4704,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1774,Z5662,Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6839,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z285,Z3708,Z7800,Z285⟩,⟨Z1198,Z4866,Z1198,Z1198⟩,⟨Z1936,Z5874,Z1936,Z1936⟩,⟨(R u120 Z2763 120),(R Z7000 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4010,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1369,(R Z5158 u106 106),Z1369,Z1369⟩,⟨(R u45 Z2084 45),Z6352,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z7360,Z2946,Z2946⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4418,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),Z5527,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6584,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3196,(R Z7617 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,(R Z7740 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z4800,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z5701,Z1825,Z1825⟩,⟨Z2574,Z6860,Z2574,Z2574⟩⟩,⟨⟨(R Z321 u15 15),Z3767,Z7821,(R Z321 u15 15)⟩,⟨(R u120 (R u84 Z1234 84) 120),Z4903,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z1969,Z6024,Z1969,Z1969⟩,⟨(R (R Z2811 u39 39) u56 56),Z7017,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u76 Z488 76),Z4136,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1406,Z5425,Z1406,Z1406⟩,⟨Z2207,Z6408,Z2207,Z2207⟩,⟨(R u60 Z3004 60),Z7514,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4475,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u29 Z1557 29),(R Z5566 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2364 109),Z6645,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3244,(R Z7651 u64 64),Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3292 120),Z7657,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4496,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5575,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),Z6664,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3550,Z7745,(R u65 Z129 65)⟩,⟨Z1099,(R Z4806 u106 106),Z1099,Z1099⟩,⟨Z1830,Z5712,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6866,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3800,(R Z7829 u64 64),(R u79 Z328 79)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5092,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z1975,Z6060,Z1975,Z1975⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7028,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z502,Z4146,Z502,Z502⟩,⟨Z1411,Z5437,Z1411,Z1411⟩,⟨Z2219,Z6428,Z2219,Z2219⟩,⟨Z3018,Z7524,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3337,Z7679,(R u65 Z26 65)⟩,⟨Z936,Z4550,Z936,Z936⟩,⟨Z1654,Z5603,Z1654,Z1654⟩,⟨(R u49 Z2491 49),(R Z6712 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3595,(R Z7767 u64 64),(R u76 Z185 76)⟩,⟨Z1143,Z4827,Z1143,Z1143⟩,⟨Z1853,Z5746,Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6914,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3868,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1307,Z5118,Z1307,Z1307⟩,⟨Z2030,Z6136,Z2030,Z2030⟩,⟨(R u120 Z2875 120),Z7143,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u79 Z551 79),Z4316,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5467,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2247,(R Z6489 u64 64),Z2247,Z2247⟩,⟨(R u60 Z3056 60),(R Z7551 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,Z7703,(R u1 Z44 1)⟩,⟨(R u84 Z1020 84),(R Z4652 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1736,Z5638,Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z6798,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z262,Z3645,Z7784,Z262⟩,⟨Z1169,Z4849,Z1169,Z1169⟩,⟨Z1870,Z5806,Z1870,Z1870⟩,⟨(R u113 Z2720 113),Z6986,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z376,Z3980,Z376,Z376⟩,⟨Z1352,(R Z5141 u106 106),Z1352,Z1352⟩,⟨(R u103 Z2065 103),(R Z6232 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u120 Z2891 120),Z7266,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4370,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1495 93),Z5512,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2305 45),Z6548,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7596 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,Z7725,(R u1 Z91 1)⟩,⟨(R u84 Z1036 84),Z4754,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u103 Z1796 103),Z5670,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),Z6846,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z3719,Z7806,Z290⟩,⟨Z1209,Z4874,Z1209,Z1209⟩,⟨Z1951,Z5980,Z1951,Z1951⟩,⟨(R u120 Z2774 120),Z7006,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4026,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,(R Z5173 u106 106),Z1380,Z1380⟩,⟨Z2150,Z6369,Z2150,Z2150⟩,⟨Z2979,Z7375,Z2979,Z2979⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4432,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1529 93),Z5536,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6604,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3206,Z7635,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z3299 120),Z7661,(R u1 Z11 1)⟩,⟨(R Z905 u20 20),Z4514,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5586,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u16 Z2453 16),Z6680,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z164 u20 20),Z3566,Z7749,(R Z164 u20 20)⟩,⟨Z1111,Z4812,Z1111,Z1111⟩,⟨Z1834,Z5719,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R Z6873 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3820,Z7835,(R u103 (R u79 Z335 79) 103)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5097,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u103 Z2009 103),Z6080,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z7035 u64 64),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4156,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u60 Z1417 60),Z5444,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2229,Z6444,Z2229,Z2229⟩,⟨Z3042,Z7533,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,(R Z7687 u64 64),(R u65 Z30 65)⟩,⟨(R Z959 u20 20),(R Z4564 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1658 u80 80),(R Z5610 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2495 49),Z6723,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,Z7771,(R u1 Z195 1)⟩,⟨Z1147,Z4832,Z1147,Z1147⟩,⟨Z1857,(R Z5772 u106 106),Z1857,Z1857⟩,⟨(R u60 Z2642 60),Z6952,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u16 Z362 16),Z3876,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1323,Z5125,Z1323,Z1323⟩,⟨Z2048,Z6160,Z2048,Z2048⟩,⟨(R u120 Z2879 120),(R Z7151 u64 64),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z558,Z4328,Z558,Z558⟩,⟨(R u29 Z1471 29),Z5475,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2254 60),Z6504,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3066 60),(R Z7566 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,Z7708,(R u65 Z64 65)⟩,⟨(R u84 Z1024 84),(R Z4668 u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1754,Z5652,Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z6821,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z273,Z3677,(R Z7790 u64 64),Z273⟩,⟨Z1186,Z4854,Z1186,Z1186⟩,⟨(R u109 Z1905 109),(R Z5845 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2742,(R Z6991 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z386,Z3996,Z386,Z386⟩,⟨Z1356,Z5147,Z1356,Z1356⟩,⟨(R u120 Z2070 120),Z6252,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2908 49),Z7290,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4380,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5519,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z6561,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,(R Z7604 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,(R Z7732 u64 64),(R u1 Z101 1)⟩,⟨(R u84 Z1040 84),Z4758,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1818,Z5675,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6850,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z294,Z3735,Z7813,Z294⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z4887 u106 106),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1961,Z5996,Z1961,Z1961⟩,⟨Z2785,Z7010,Z2785,Z2785⟩⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,⟨Z1385,Z5181,Z1385,Z1385⟩,⟨Z2158,Z6380,Z2158,Z2158⟩,⟨(R (R Z2995 u106 106) u124 124),Z7390,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4450,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1533 93),(R Z5544 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z6620,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z7641,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3306,(R Z7666 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z921 84),(R Z4526 u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5591 u106 106),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2475,(R Z6688 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u84 Z173 84),Z3575,(R Z7753 u64 64),(R u84 Z173 84)⟩,⟨Z1120,Z4816,Z1120,Z1120⟩,⟨Z1838,(R Z5732 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z6881,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3830,(R Z7842 u64 64),(R u103 Z342 103)⟩,⟨(R u29 Z1255 29),Z5104,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),Z6092,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2867 120),Z7105,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z541 76),Z4168,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1440,Z5455,Z1440,Z1440⟩,⟨(R Z2236 u111 111),Z6460,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3046 u124 124),Z7540,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3370,Z7691,Z35⟩,⟨(R u84 Z970 84),Z4586,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5616,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6729,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R Z7775 u64 64),(R u65 Z227 65)⟩,⟨Z1154,Z4838,Z1154,Z1154⟩,⟨Z1861,Z5781,Z1861,Z1861⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6972,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z366,Z3880,Z366,Z366⟩,⟨Z1330,Z5129,Z1330,Z1330⟩,⟨(R u103 Z2057 103),Z6184,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u120 Z2883 120),(R Z7157 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4334,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1484 93),(R Z5493 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u76 Z2275 76),Z6520,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7576,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3472,Z7712,(R u65 Z68 65)⟩,⟨(R u84 Z1028 84),Z4690,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1762 u106 106),Z5657,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2524 49),Z6827,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3694,Z7797,Z281⟩,⟨Z1195,(R Z4861 u106 106),Z1195,Z1195⟩,⟨Z1925,Z5856,Z1925,Z1925⟩,⟨(R Z2757 u56 56),Z6995,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z400 u80 80),Z4004,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1360,Z5152,Z1360,Z1360⟩,⟨Z2074,Z6284,Z2074,Z2074⟩,⟨(R u113 Z2933 113),Z7345,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z714,Z4402,Z714,Z714⟩,⟨(R u29 Z1505 29),Z5523,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6572,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),(R Z7611 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3533,Z7736,(R u65 Z115 65)⟩,⟨(R u29 Z1051 29),Z4763,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1822,Z5693,Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z6856,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z3760,Z7818,Z298⟩,⟨Z1229,Z4893,Z1229,Z1229⟩,⟨Z1966,Z6012,Z1966,Z1966⟩,⟨(R (R Z2808 u39 39) u56 56),Z7014,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R Z481 u12 12),Z4130,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1396,Z5192,Z1396,Z1396⟩,⟨Z2198,Z6396,Z2198,Z2198⟩,⟨Z2999,Z7504,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z797 16),Z4470,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1553,(R Z5552 u106 106),Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6636,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3234 u64 64),Z7646,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,Z7671,(R u65 Z22 65)⟩,⟨(R u84 Z925 84),Z4534,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u16 Z1623 16),Z5598,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6704,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3585,(R Z7758 u64 64),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1135,Z4821,Z1135,Z1135⟩,⟨Z1848,Z5738,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6893,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z3860,(R Z7848 u64 64),Z353⟩,⟨(R u93 Z1287 93),Z5110,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6120,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u120 Z2871 120),Z7126,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4184,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1445 76),Z5462,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2241 u111 111),Z6476,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3050 u124 124),Z7544,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,Z7697,(R u1 Z39 1)⟩,⟨(R u84 Z1016 84),Z4602,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1723,Z5623,Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6746,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3639,Z7779,Z247⟩,⟨Z1160,Z4843,Z1160,Z1160⟩,⟨Z1866,(R Z5800 u106 106),Z1866,Z1866⟩,⟨(R u49 Z2682 49),Z6977,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3884,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1347,Z5136,Z1347,Z1347⟩,⟨(R u103 Z2061 103),Z6200,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 Z2887 120),Z7207,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u76 Z606 76),Z4352,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1489 93),Z5501,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),(R Z6532 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7586,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3493,Z7720,Z87⟩,⟨(R u84 Z1032 84),Z4706,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1787 u39 39),Z5663,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2528 49),Z6840,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z3710,Z7801,Z286⟩,⟨Z1199,Z4867,Z1199,Z1199⟩,⟨Z1937,Z5956,Z1937,Z1937⟩,⟨(R u120 Z2764 120),Z7001,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4012,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1370,Z5159,Z1370,Z1370⟩,⟨(R u109 Z2121 109),Z6356,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2958 60),Z7362,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4420,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1509 29),Z5530,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z6588,Z2329,Z2329⟩,⟨Z3197,Z7625,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,Z7741,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4801,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,Z5707,Z1826,Z1826⟩,⟨Z2575,Z6861,Z2575,Z2575⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3774,(R Z7822 u64 64),(R (R Z322 u15 15) u39 39)⟩,⟨Z1235,Z5088,Z1235,Z1235⟩,⟨Z1971,(R Z6028 u64 64),Z1971,Z1971⟩,⟨(R (R Z2812 u39 39) u56 56),Z7020,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z491,Z4138,Z491,Z491⟩,⟨Z1407,Z5426,Z1407,Z1407⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨(R u60 Z3005 60),Z7517,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4476,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5567 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2365 109),Z6648,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3258 u111 111),Z7652,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3293,Z7658,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4506,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5576,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2435,Z6668,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z130 65),Z3555,Z7746,(R u65 Z130 65)⟩,⟨Z1102,Z4807,Z1102,Z1102⟩,⟨Z1831,Z5715,Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R Z6868 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3811,Z7830,(R u79 Z331 79)⟩,⟨Z1241,Z5093,Z1241,Z1241⟩,⟨Z1976,Z6064,Z1976,Z1976⟩,⟨(R u120 Z2820 120),Z7029,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z510 u106 106),Z4148,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1412,Z5438,Z1412,Z1412⟩,⟨Z2223,Z6432,Z2223,Z2223⟩,⟨Z3037,(R Z7530 u64 64),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3339,Z7680,(R u65 Z27 65)⟩,⟨Z953,Z4552,Z953,Z953⟩,⟨(R Z1655 u80 80),Z5606,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2492 49),Z6713,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3596,(R Z7768 u64 64),(R u84 Z186 84)⟩,⟨Z1144,Z4828,Z1144,Z1144⟩,⟨Z1854,Z5752,Z1854,Z1854⟩,⟨Z2626,(R Z6916 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z359,Z3873,Z359,Z359⟩,⟨Z1315,(R Z5120 u106 106),Z1315,Z1315⟩,⟨Z2041,Z6140,Z2041,Z2041⟩,⟨(R u120 Z2876 120),(R Z7144 u64 64),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u79 Z555 79),Z4318,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5468,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u60 Z2248 60),(R Z6492 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3060 60),Z7558,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R Z7704 u64 64),(R u1 Z45 1)⟩,⟨(R u84 Z1021 84),(R Z4654 u106 106),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1737,Z5641,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z6801,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z263,Z3647,Z7785,Z263⟩,⟨Z1172,Z4850,Z1172,Z1172⟩,⟨Z1871,Z5816,Z1871,Z1871⟩,⟨(R u113 Z2726 113),Z6987,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z380,Z3990,Z380,Z380⟩,⟨Z1353,Z5142,Z1353,Z1353⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6240,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 Z2892 120),Z7273,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u76 Z615 76),Z4374,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1497 93),(R Z5514 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2307 45),Z6552,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7597,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,Z7727,(R u1 Z92 1)⟩,⟨(R u84 Z1037 84),Z4755,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u103 Z1797 103),Z5671,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2549 113),(R Z6847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z3722,(R Z7807 u64 64),Z291⟩,⟨Z1215,Z4875,Z1215,Z1215⟩,⟨Z1954,Z5984,Z1954,Z1954⟩,⟨(R u120 Z2775 120),Z7007,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4028,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R Z5176 u106 106),Z1382,Z1382⟩,⟨Z2151,Z6371,Z2151,Z2151⟩,⟨Z2990,Z7377,Z2990,Z2990⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4436,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1530 93),Z5537,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z6608,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,Z7636,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3300,Z7662,(R u1 Z12 1)⟩,⟨(R Z906 u20 20),Z4516,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),Z5587,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2456 u64 64),Z6681,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3570,Z7750,(R (R Z165 u12 12) u20 20)⟩,⟨Z1114,Z4813,Z1114,Z1114⟩,⟨Z1835,Z5720,Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z6875,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3821,(R Z7836 u64 64),(R u103 Z336 103)⟩,⟨(R u120 (R u84 Z1246 84) 120),Z5100,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u103 Z2010 103),Z6084,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2830 103),(R Z7036 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4162 u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u60 Z1420 60),(R Z5447 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2230,(R Z6448 u64 64),Z2230,Z2230⟩,⟨Z3043,Z7534,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,Z7688,(R u65 Z31 65)⟩,⟨(R Z960 u20 20),Z4568,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5611,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z6724,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z218,Z3616,Z7772,Z218⟩,⟨Z1148,Z4833,Z1148,Z1148⟩,⟨Z1858,(R Z5773 u106 106),Z1858,Z1858⟩,⟨(R (R Z2651 u20 20) u56 56),Z6956,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z363,Z3877,Z363,Z363⟩,⟨Z1327,Z5126,Z1327,Z1327⟩,⟨(R (R Z2051 u39 39) u56 56),Z6164,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u120 Z2880 120),Z7152,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u76 Z593 76),Z4330,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1473 29),Z5476,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2256 60),Z6508,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3067 60),Z7570,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,Z7709,(R u65 Z65 65)⟩,⟨(R u84 Z1025 84),(R Z4670 u106 106),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1759 u106 106),Z5653,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2521 113),Z6822,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z275,Z3689,(R Z7793 u64 64),Z275⟩,⟨Z1190,Z4857,Z1190,Z1190⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5846 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2743,Z6992,Z2743,Z2743⟩⟩,⟨⟨Z392,Z3998,Z392,Z392⟩,⟨Z1357,Z5148,Z1357,Z1357⟩,⟨Z2071,Z6260,Z2071,Z2071⟩,⟨(R u113 Z2921 113),(R Z7291 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,Z4382,Z671,Z671⟩,⟨(R u29 Z1502 29),Z5520,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6563,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),Z7605,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3527,Z7733,(R u1 Z102 1)⟩,⟨(R u84 Z1041 84),Z4759,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1819,Z5678,Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z6851,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z295,Z3756,Z7815,Z295⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z4888 u106 106),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1962,Z6000,Z1962,Z1962⟩,⟨Z2787,Z7011,Z2787,Z2787⟩⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,⟨Z1386,Z5182,Z1386,Z1386⟩,⟨Z2159,Z6384,Z2159,Z2159⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7396 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z791 16),Z4452,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1534 93),Z5545,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6624,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3229,Z7643,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z3310 120),Z7667,(R u65 Z19 65)⟩,⟨(R u84 Z922 84),(R Z4528 u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1606,Z5593,Z1606,Z1606⟩,⟨Z2478,Z6692,Z2478,Z2478⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3578,Z7754,(R u84 (R u76 Z175 76) 84)⟩,⟨Z1131,Z4817,Z1131,Z1131⟩,⟨Z1845,(R Z5733 u106 106),Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R Z6882 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3854,Z7844,(R u79 Z343 79)⟩,⟨Z1278,Z5105,Z1278,Z1278⟩,⟨(R u103 Z2019 103),Z6093,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2868 120),Z7110,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4170,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u84 Z1441 84),(R Z5457 u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2237 u111 111),Z6464,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3047 u124 124),Z7541,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,Z7694,(R u1 Z36 1)⟩,⟨(R u84 Z971 84),Z4587,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5618 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6736,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,Z7776,(R u65 Z232 65)⟩,⟨Z1155,Z4839,Z1155,Z1155⟩,⟨Z1862,Z5782,Z1862,Z1862⟩,⟨(R u84 Z2670 84),Z6973,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u16 Z367 16),Z3881,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1331,(R Z5131 u106 106),Z1331,Z1331⟩,⟨(R u103 Z2058 103),Z6188,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u120 Z2884 120),Z7165,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u76 Z600 76),Z4336,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1485 93),Z5494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u76 Z2277 76),Z6524,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7580,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,Z7715,(R u65 Z69 65)⟩,⟨(R u84 Z1029 84),Z4692,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1763 u106 106),Z5658,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2525 49),Z6837,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3696,Z7798,Z282⟩,⟨Z1196,Z4862,Z1196,Z1196⟩,⟨Z1927,Z5862,Z1927,Z1927⟩,⟨(R Z2758 u56 56),Z6998,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4006,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1363,Z5155,Z1363,Z1363⟩,⟨(R u120 Z2075 120),Z6288,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u113 Z2934 113),Z7350,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z715,Z4404,Z715,Z715⟩,⟨(R u29 Z1506 29),(R Z5525 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),Z6576,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,Z7612,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,Z7738,(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z4766,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,Z5696,Z1823,Z1823⟩,⟨(R u113 Z2557 113),Z6857,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z299,Z3762,Z7819,Z299⟩,⟨(R u120 Z1231 120),Z4896,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1967,Z6016,Z1967,Z1967⟩,⟨(R Z2809 u56 56),(R Z7015 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z483 u12 12),Z4132,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1401,Z5418,Z1401,Z1401⟩,⟨Z2199,(R Z6400 u64 64),Z2199,Z2199⟩,⟨(R u60 Z3000 60),Z7505,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u16 (R (R Z799 u12 12) u15 15) 16),Z4472,(R u16 (R (R Z799 u12 12) u15 15) 16),(R u16 (R (R Z799 u12 12) u15 15) 16)⟩,⟨(R u29 Z1554 29),Z5554,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z6640,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3235 u64 64),Z7649,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,(R Z7672 u64 64),(R u65 Z23 65)⟩,⟨Z926,Z4536,Z926,Z926⟩,⟨(R Z1628 u64 64),Z5599,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z6705 u64 64),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u76 Z182 76),Z3589,Z7761,(R u76 Z182 76)⟩,⟨Z1137,Z4824,Z1137,Z1137⟩,⟨Z1849,Z5741,Z1849,Z1849⟩,⟨(R u113 Z2614 113),Z6896,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,Z3861,(R Z7850 u64 64),Z354⟩,⟨(R u93 Z1292 93),Z5113,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6124,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u120 Z2872 120),Z7130,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z547 76),Z4186,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5463,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2242,Z6480,Z2242,Z2242⟩,⟨Z3051,(R Z7545 u64 64),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,Z7698,(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),Z4604,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1725,(R Z5632 u106 106),Z1725,Z1725⟩,⟨(R u113 Z2512 113),Z6766,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z249,Z3641,Z7780,Z249⟩,⟨Z1161,Z4844,Z1161,Z1161⟩,⟨Z1867,(R Z5801 u106 106),Z1867,Z1867⟩,⟨(R u49 Z2694 49),Z6979,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3885,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1348,Z5137,Z1348,Z1348⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6212,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2888 120),Z7245,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u76 Z607 76),Z4362,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1490 93),Z5502,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z6536,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,Z7589,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7721,Z88⟩,⟨(R u84 Z1033 84),Z4708,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1788 u39 39),(R Z5665 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),Z6841,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z287,Z3715,(R Z7802 u64 64),Z287⟩,⟨Z1201,(R Z4869 u106 106),Z1201,Z1201⟩,⟨Z1940,Z5960,Z1940,Z1940⟩,⟨(R u120 Z2771 120),Z7002,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z406,Z4016,Z406,Z406⟩,⟨Z1374,Z5160,Z1374,Z1374⟩,⟨(R u109 Z2122 109),Z6360,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),Z7363,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4422,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1510 29),Z5531,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z6592,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3198,(R Z7631 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,Z7742,(R u65 Z126 65)⟩,⟨Z1091,Z4802,Z1091,Z1091⟩,⟨Z1827,Z5708,Z1827,Z1827⟩,⟨(R u49 Z2576 49),(R Z6862 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3793,Z7824,(R Z323 u39 39)⟩,⟨(R u120 Z1236 120),Z5089,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1972,Z6048,Z1972,Z1972⟩,⟨(R u120 Z2815 120),Z7025,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u76 Z496 76),Z4140,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1408,Z5431,Z1408,Z1408⟩,⟨Z2210,Z6416,Z2210,Z2210⟩,⟨(R u60 Z3006 60),Z7519,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4490,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5570 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2381 u106 106),(R Z6652 u64 64),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R Z3260 u111 111),Z7653,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36815 ok36815)
