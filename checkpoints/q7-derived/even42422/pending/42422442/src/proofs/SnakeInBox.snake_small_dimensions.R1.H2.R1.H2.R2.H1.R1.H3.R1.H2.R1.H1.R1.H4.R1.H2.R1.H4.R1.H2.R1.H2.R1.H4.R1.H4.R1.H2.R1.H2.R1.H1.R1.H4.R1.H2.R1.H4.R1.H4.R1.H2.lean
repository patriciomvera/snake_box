import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s35679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 7305793441184017317910) (lf 57349)) (node (lf 6509830161) (lf 864790095440904244) (lf 6509830161) (lf 6509830161)) (node (lf 12416622761) (lf 7379508371979579588652) (lf 12416622761) (lf 12416622761)) (node (lf 1843401) (lf 891813891691561016) (lf 1843401) (lf 1843401))) (node (node (lf 4899086345) (lf 3350935) (lf 1108015258624950304) (lf 4899086345)) (node (lf 128104447402149) (lf 1008922877850550356) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115624304824) (lf 7084369478396991160372) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 1044909887320227848) (lf 1925351) (lf 1925351))) (node (node (lf 783713206178758790) (lf 3482023) (lf 1044949474571255888) (lf 783713206178758790)) (node (lf 11142328850567594852366) (lf 9371846788543219826704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15638012041) (lf 9371909869724328706120) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 792723703766220812) (lf 15772246187) (lf 15772246187))) (node (node (lf 100615985488007) (lf 878301993499017246) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702322573477) (lf 8265042151815214858270) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223433) (lf 828747553519894548) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386390102) (lf 936830091722489876) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1335443) (lf 3391773) (lf 828752495148040224) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 918834390481076278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 1071965573368102982) (lf 1827019) (lf 1827019))) (node (node (lf 1006739467) (lf 3457353) (lf 1071953479344177188) (lf 1006739467)) (node (lf 6789194545579406164104) (lf 7084261372214724771856) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681115943859833552900) (lf 7822338320538517733428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 8560036922513145774088) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316511015049) (lf 3359103) (lf 7674737348549831868472) (lf 97316511015049)) (node (lf 8781505959783715618958) (lf 7379454321087469649950) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 698134917183275016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 666610812324053006) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825475605) (lf 1144001175226966046) (lf 3825475605) (lf 3825475605)) (node (lf 31339772796967) (lf 7895981175048344272936) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309182611) (lf 1098963531296833558) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323415) (lf 828759098391986196) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 108863462883360) (lf 11074084997)) (node (lf 30239724199943) (lf 954870336271843392) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581245) (lf 7379508373079091216430) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 5460866824533992112136) (lf 1810645) (lf 1810645))) (node (node (lf 5167751181) (lf 3490133) (lf 8781587017975575740452) (lf 5167751181)) (node (lf 59926403964965) (lf 7379472327789397770256) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 7896107283534492270646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 8560172030501967134728) (lf 7986815079) (lf 7986815079))) (node (node (lf 10109185075051545919507) (lf 810737552788455440) (lf 9076843027138708570180) (lf 10109185075051545919507)) (node (lf 864788446912512144) (lf 6641611579735509680158) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8117504253868195217548) (lf 1107970729612066824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909393) (lf 1062927584633028622) (lf 909393) (lf 909393))) (node (node (lf 1279072875734892564) (lf 918841537642201128) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 135802102669463) (lf 8264952085320225423400) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416725) (lf 135250333057056) (lf 16443416725) (lf 16443416725)) (node (lf 1040507) (lf 9076680871163843870740) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617434119) (lf 3506479) (lf 1062957271447273504) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 1008916280780783688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 8265006131814288850990) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 9002677715489687502856) (lf 17114587351) (lf 17114587351))) (node (node (lf 2080514063) (lf 3408225) (lf 882806693846089784) (lf 2080514063)) (node (lf 103915460010125) (lf 7896017190651223769104) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 9371846814931498893376) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 6051171644292049518604) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087049461892) (lf 1008895936393117712) (lf 9076861061328427384936) (lf 954862087049461892)) (node (lf 29140480991253) (lf 9371756724247253647390) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879407054862) (lf 1107970729880502284) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1675403390463279156) (lf 8781695092272004923406) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 270367) (lf 1008900885470511148) (lf 270367) (lf 270367)) (node (lf 3825655861) (lf 8265060171711282511912) (lf 3825655861) (lf 3825655861)) (node (lf 16577650887) (lf 1044926383417786406) (lf 16577650887) (lf 16577650887)) (node (lf 1040481) (lf 1071939182068498454) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 7674737329858134196246) (lf 1106053)) (node (lf 319523) (lf 918833290969448500) (lf 319523) (lf 319523)) (node (lf 499763) (lf 8264952087519248678956) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 1071957876786708536) (lf 1007709) (lf 1007709))) (node (node (lf 110510650499207) (lf 3473729) (lf 792724804888477732) (lf 110510650499207)) (node (lf 101716168335497) (lf 1008923975214694486) (lf 101716168335497) (lf 101716168335497)) (node (lf 565315) (lf 7896026217641687826484) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1107960283042938888) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898509) (lf 3277173) (lf 1071984266475061352) (lf 44531361898509)) (node (lf 131403519221931) (lf 9371864802941729341456) (lf 131403519221931) (lf 131403519221931)) (node (lf 876619) (lf 9371900864724097204300) (lf 876619) (lf 876619)) (node (lf 7315497005) (lf 8707601870102859120652) (lf 7315497005) (lf 7315497005))) (node (node (lf 963857191810515078) (lf 900809546275553310) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973625493) (lf 8265060166213724373022) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 1044920335634071572) (lf 114912724066449) (lf 114912724066449)) (node (lf 13798732086115580952630) (lf 1107966880112705556) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 872488965) (lf 3522845) (lf 1044925280483049504) (lf 872488965)) (node (lf 125905692598437) (lf 1008906383028650038) (lf 125905692598437) (lf 125905692598437)) (node (lf 1466523) (lf 9371846803936382615596) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 1071971070926241872) (lf 1663131) (lf 1663131))) (node (node (lf 13624270987) (lf 3457357) (lf 7674674287159932289060) (lf 13624270987)) (node (lf 8560118009301034123400) (lf 7895918111459421437968) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412634141899923931268) (lf 7896161325630509187124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 891809492369981448) (lf 15906709733) (lf 15906709733))) (node (node (lf 114908697043081) (lf 3473791) (lf 8560226100085774745656) (lf 114908697043081)) (node (lf 97318524526737) (lf 8264898036627138740254) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323595) (lf 85221278220296) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 792716007318929422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261025489326342152) (lf 783718705078321192) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 65424767508503) (lf 7084333443002902364200) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 11812429856) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 1044931880506163220) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 130853695766560) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 1008911876090257472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 8264952088618760306734) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 792711608869699592) (lf 794719) (lf 794719))) (node (node (lf 95117487743109) (lf 3424599) (lf 9076861023945032040484) (lf 95117487743109)) (node (lf 11068532865973856059428) (lf 9371720687753653223440) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 40136939708425) (lf 8265060179407863906358) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 7674737322161552801800) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 864780748316999696) (lf 8781587036667273412678) (lf 12013723795)) (node (lf 3557187603) (lf 7527055295275178770462) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898083468) (lf 698140415009931276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 860241) (lf 792723703900438542) (lf 860241) (lf 860241))) (node (node (lf 18144022421519) (lf 1008913530189774888) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015642742935) (lf 7527091329569755938856) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 828752501791981604) (lf 47834326425623) (lf 47834326425623)) (node (lf 16376496316) (lf 8560226080294565445652) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 1044943972181000224) (lf 10134560903)) (node (lf 57727112241189) (lf 954875276826345539) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292319) (lf 8265042160611307880494) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600452128) (lf 7231799291609604079624) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 87420906365067) (lf 3539297) (lf 1071957878195994680) (lf 87420906365067)) (node (lf 8707709976289488486564) (lf 7527091316375616405520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012103) (lf 9371864829330008408128) (lf 15638012103) (lf 15638012103)) (node (lf 7047028777) (lf 6789068428839538032652) (lf 7047028777) (lf 7047028777))) (node (node (lf 5838659603) (lf 1143993478645571600) (lf 5838659603) (lf 5838659603)) (node (lf 64325255864357) (lf 7822239229252087496734) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 828747553117241358) (lf 6510223437) (lf 6510223437)) (node (lf 2007283) (lf 792716007721582612) (lf 2007283) (lf 2007283))) (node (node (lf 2214846481) (lf 810743601377476654) (lf 2214846481) (lf 2214846481)) (node (lf 35737953542185) (lf 9371900844932887904296) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976533143) (lf 1107976778201088038) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 7674584207470803320854) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 8781587010278994346006) (lf 1597573)) (node (lf 1368227) (lf 1008905279020490804) (lf 1368227) (lf 1368227)) (node (lf 516139) (lf 7822239236948668891180) (lf 516139) (lf 516139)) (node (lf 1007699) (lf 936856485035114564) (lf 1007699) (lf 1007699))) (node (node (lf 110512261177481) (lf 3227973) (lf 8560036937906308562980) (lf 110512261177481)) (node (lf 97318121808009) (lf 1144037461594194016) (lf 97318121808009) (lf 97318121808009)) (node (lf 1614019) (lf 7527136372163099492404) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 7305649318299359805448) (lf 1990819) (lf 1990819))) (node (node (lf 44531361882121) (lf 3252619) (lf 1108015262517346412) (lf 44531361882121)) (node (lf 131403519221903) (lf 8265105194513416765456) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 9371909876321398472788) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676941) (lf 1071953477733564428) (lf 15906676941) (lf 15906676941))) (node (node (lf 7896026205551422750854) (lf 954852741804097566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702322458773) (lf 9371900839435329765406) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912656949392) (lf 738675561106538518) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783975) (lf 7305649324896429572116) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 828753594659684384) (lf 1409392645)) (node (lf 125905692565637) (lf 1144014369366499382) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575925) (lf 9371864818334892130348) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1062977065811017832) (lf 6510321741) (lf 6510321741))) (node (node (lf 1140957195) (lf 3440975) (lf 7674728330355460833316) (lf 1140957195)) (node (lf 11745468587) (lf 6420223621556246741008) (lf 11745468587) (lf 11745468587)) (node (lf 5839069255) (lf 9371954894725486215220) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 1071953477465128968) (lf 16443613413) (lf 16443613413))) (node (node (lf 936828446616682632) (lf 711647910458277904) (lf 8781695115361749106744) (lf 936828446616682632)) (node (lf 106114751766697) (lf 6715389548831227346974) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510062301381) (lf 828747552714588168) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017663150) (lf 738668406630514702) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1302683) (lf 819747494782369827) (lf 1302683) (lf 1302683)) (node (lf 93696104730989123407855654) (lf 7895990182247599030312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 108862053597216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023657) (lf 7305739396888977145876) (lf 2023657) (lf 2023657)))) (node (node (node (lf 7231862348606289805445) (lf 3391789) (lf 891813885987192864) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 1144021520621748288) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523358271) (lf 7527091332868290822190) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 6124985639985762959368) (lf 8523604055) (lf 8523604055))) (node (node (lf 774698310208405636) (lf 3359067) (lf 7231952430489609371686) (lf 774698310208405636)) (node (lf 97318390292645) (lf 7822203192758487072784) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 9371900852629469298742) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 8781587002582412951560) (lf 16040927463) (lf 16040927463))) (node (node (lf 434197) (lf 900799095143686160) (lf 9076861042636729712710) (lf 434197)) (node (lf 16308936883) (lf 9371729702649489375262) (lf 16308936883) (lf 16308936883)) (node (lf 6376005647) (lf 96767426265100) (lf 6376005647) (lf 6376005647)) (node (lf 16577896691) (lf 8560027918612425900046) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613844549646) (lf 810742501865848876) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9076653869361651925158) (lf 9371765736944066543656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672278) (lf 1044925283906158628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089087) (lf 9076861015148939018260) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 1044949469739221024) (lf 11208351879)) (node (lf 31338833158153) (lf 1008918473160097859) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114325151) (lf 8265060175009817395246) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 8781325793804024987656) (lf 942183) (lf 942183))) (node (node (lf 96217938927759) (lf 3309923) (lf 936856486444400708) (lf 96217938927759)) (node (lf 8707709976289488437388) (lf 7527136352371890192400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 8265105220901695832128) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638012073) (lf 738667307118886924) (lf 15638012073) (lf 15638012073))) (node (node (lf 5838659591) (lf 774708756708950046) (lf 5838659591) (lf 5838659591)) (node (lf 93089501971846011145191444) (lf 7527136360068471586846) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436416017) (lf 936826796073680910) (lf 5436416017) (lf 5436416017)) (node (lf 2007253) (lf 7674521155976508391444) (lf 2007253) (lf 2007253))) (node (node (lf 53328528793617) (lf 918829992434565166) (lf 53328528793617) (lf 53328528793617)) (node (lf 106115288719541) (lf 6715398563727063498796) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430150857) (lf 108863463579718) (lf 14430150857) (lf 14430150857)) (node (lf 3293443) (lf 936845489583292438) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 9076861016248450646038) (lf 1597575)) (node (lf 29140078370853) (lf 1144021519816441908) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 7379562415175108132908) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 1107993270875504708) (lf 1810643) (lf 1810643))) (node (node (lf 900812293645844612) (lf 3211591) (lf 891809494249029668) (lf 900812293645844612)) (node (lf 101716705222793) (lf 6346391609265000529936) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 9371810779537410097204) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 792724803009429512) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389081661512712200) (lf 3449251) (lf 8560172056890246201400) (lf 10035389081661512712200)) (node (lf 7010555477762724118670) (lf 6420223629252828135454) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 11812429947) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 8781587004781436207116) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2214780937) (lf 1008895937332641822) (lf 2214780937) (lf 2214780937)) (node (lf 9002839869819446395028) (lf 6715389554328785485864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 891797948437413910) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 792724803814735892) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 1071947978161569824) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 900827140743299136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499765) (lf 8265105209906579554348) (lf 499765) (lf 499765)) (node (lf 761933) (lf 1099008061853302892) (lf 761933) (lf 761933))) (node (node (lf 3020038157) (lf 3375445) (lf 8560181053094384680996) (lf 3020038157)) (node (lf 15772016811) (lf 8264898028930557345808) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789314) (lf 7896071254737473241142) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 8560117987306438590472) (lf 16443547813) (lf 16443547813))) (node (node (lf 936845489248239752) (lf 774708755769425936) (lf 8560226106682844512324) (lf 936845489248239752)) (node (lf 7084346957107568115856) (lf 7822194193255813709854) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130306960629957) (lf 1044920334828765192) (lf 130306960629957) (lf 130306960629957)) (node (lf 909421) (lf 882783596853854222) (lf 909421) (lf 909421))) (node (node (lf 4093812749) (lf 900812295390167080) (lf 4093812749) (lf 4093812749)) (node (lf 135802102669491) (lf 7084360464600666636328) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832804037) (lf 127553751547936) (lf 14832804037) (lf 14832804037)) (node (lf 16443580601) (lf 7305793440084505690132) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 1107986671322202144) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 963880282359513160) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228243487) (lf 7379562416274619760686) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 7305577260705321746440) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828891447050372) (lf 3490139) (lf 8781532975879558823974) (lf 918828891447050372)) (node (lf 103915728511141) (lf 7084360451406527102992) (lf 103915728511141) (lf 103915728511141)) (node (lf 12101424440460528091144) (lf 7527172407557188288576) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577847527) (lf 9003056017858387312648) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 954852740864573456) (lf 8781713142954398154832) (lf 117110136283269)) (node (lf 8929043885775664726162) (lf 7527082316872943042590) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449665551) (lf 936833944040112140) (lf 7449665551) (lf 7449665551)) (node (lf 16577880243) (lf 1044931880103510030) (lf 16577880243) (lf 16577880243))) (node (node (lf 999886538786652302) (lf 918828892922937388) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9076653868811560468630) (lf 9371810772940340330536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577650899) (lf 1107975678689460260) (lf 16577650899) (lf 16577650899)) (node (lf 140204243271870) (lf 882787994900365334) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 1062977062656868384) (lf 13356032135)) (node (lf 10920940896786378424328) (lf 963886879429279828) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 106115691389105) (lf 9371900848231422787630) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 828737101985218568) (lf 1925349) (lf 1925349))) (node (node (lf 711647915559436422) (lf 3342697) (lf 936857585956028486) (lf 711647915559436422)) (node (lf 61026049777679) (lf 9371810759746200797200) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 7896125307828606435400) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 936825693675978764) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832446984211) (lf 810734798842003486) (lf 47832446984211) (lf 47832446984211)) (node (lf 93091568025198314593222676) (lf 9371810767442782191646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448841) (lf 698140415546802196) (lf 5436448841) (lf 5436448841)) (node (lf 16443547829) (lf 96766955618324) (lf 16443547829) (lf 16443547829))) (node (node (lf 4362346513) (lf 1008913530592428078) (lf 4362346513) (lf 4362346513)) (node (lf 12953526455) (lf 8264925065921484406828) (lf 12953526455) (lf 12953526455)) (node (lf 1761481) (lf 130853696135278) (lf 1761481) (lf 1761481)) (node (lf 3482023) (lf 7674674279463350894614) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 7674728322658879438870) (lf 90119)) (node (lf 6510092321) (lf 864790088998453300) (lf 6510092321) (lf 6510092321)) (node (lf 12953526441) (lf 7527082324569524437036) (lf 12953526441) (lf 12953526441)) (node (lf 123159665344712) (lf 936849887965347896) (lf 123159665344712) (lf 123159665344712))) (node (node (lf 4899282953) (lf 3375425) (lf 1099009158747635744) (lf 4899282953)) (node (lf 101716705222823) (lf 1144030864524427348) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115624304816) (lf 7379517383576880857140) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990887) (lf 1062924286098145288) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 3506545) (lf 1062963873080770640) (lf 1187857)) (node (lf 11142328850567594819598) (lf 7822338300747308433424) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560226109437932765320) (lf 9371954905720602493000) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071986469458493610) (lf 7305649320498383061004) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118208171532423) (lf 864780749256523806) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322573461) (lf 9371846796239801221150) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436416017) (lf 882790749048438804) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086116386390070) (lf 1044916484389994516) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1597587) (lf 3440925) (lf 882795691481792544) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 954863187500105782) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564843) (lf 9371810775139363586092) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1107994370387132486) (lf 1826971) (lf 1826971))) (node (node (lf 9597722763) (lf 3375437) (lf 1098975077108449316) (lf 9597722763)) (node (lf 8560118009301034123428) (lf 7379409277394614468624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111747289221) (lf 7896125296833490157620) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 8781397851398063046664) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697059465) (lf 3383707) (lf 8560181064089500958776) (lf 114908697059465)) (node (lf 8781505959233624260750) (lf 7527028273677414498334) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 698136016694919176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909359) (lf 6051198666989325418510) (lf 909359) (lf 909359))) (node (node (lf 3825377289) (lf 1144021518340046878) (lf 3825377289) (lf 3825377289)) (node (lf 34638441930791) (lf 8264916056523206393896) (lf 34638441930791) (lf 34638441930791)) (node (lf 8929188018558074372242) (lf 1107970730551590934) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310323383) (lf 882802293920530452) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 114361021104160) (lf 13221568645)) (node (lf 56628540203047) (lf 963875884313002048) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685058221) (lf 7527082325669036064814) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 630578716770140168) (lf 1810637) (lf 1810637))) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 9002947946860493013028) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 7527046280379342618640) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 8781532959386884407304) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 819744752043212816) (lf 9003074065242245660740) (lf 10134659219)) (node (lf 864788446778294416) (lf 6715398556030482104350) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8707800064226900869260) (lf 698136016963354636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893033) (lf 1071934784021987342) (lf 893033) (lf 893033))) (node (node (lf 1279072875734892556) (lf 1008898681950502947) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 100617327796375) (lf 9371756729744811786280) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 135248185573408) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007731) (lf 7674737328758622568468) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4764917767) (lf 3522863) (lf 1071964470836232224) (lf 4764917767)) (node (lf 1384489) (lf 1144024264971190339) (lf 1384489) (lf 1384489)) (node (lf 12953575583) (lf 9371810776238875213870) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 675614713043927048) (lf 14967038111) (lf 14967038111))) (node (node (lf 3154255887) (lf 3440993) (lf 891813893100847160) (lf 3154255887)) (node (lf 130304812884133) (lf 8264952072126085890064) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399367) (lf 7822338327135587500096) (lf 14027399367) (lf 14027399367)) (node (lf 15503777959) (lf 666609712812425228) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087049461892) (lf 1008885487811190800) (lf 9076870070726705397868) (lf 954862087049461892)) (node (lf 64324987412517) (lf 7084369466302363254814) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920488879407022094) (lf 85221680873486) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 13724904574675183108148) (lf 9076861011850404134926) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2214846481) (lf 1008900880973979692) (lf 2214846481) (lf 2214846481)) (node (lf 35737953558569) (lf 9371864816135868874792) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430036119) (lf 1062940781927301158) (lf 14430036119) (lf 14430036119)) (node (lf 1040449) (lf 1107967979624333334) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 8560181045397803286550) (lf 1138821)) (node (lf 352291) (lf 954862087988478004) (lf 352291) (lf 352291)) (node (lf 499755) (lf 9371756731943835041836) (lf 499755) (lf 499755)) (node (lf 778323) (lf 1107986673805738040) (lf 778323) (lf 778323))) (node (node (lf 92918464454789) (lf 3547567) (lf 6789149506826970382372) (lf 92918464454789)) (node (lf 128105521160359) (lf 1008923970718318659) (lf 128105521160359) (lf 128105521160359)) (node (lf 581699) (lf 8264961099116549947444) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 6125057697579801018376) (lf 1925315) (lf 1925315))) (node (node (lf 18143082831881) (lf 3309941) (lf 1099005864239333480) (lf 18143082831881)) (node (lf 105015240155303) (lf 7896161305839299887120) (lf 105015240155303) (lf 105015240155303)) (node (lf 614411) (lf 8265105227498765598796) (lf 614411) (lf 614411)) (node (lf 15906726093) (lf 6789149493632830849036) (lf 15906726093) (lf 15906726093))) (node (node (lf 963870386419851410) (lf 900806791725080606) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 134702591025317) (lf 9371864810638310735902) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556881) (lf 1062934734143586324) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783987) (lf 6125057704176870785044) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 1071946878649925664) (lf 1409359877)) (node (lf 99517145063557) (lf 1008906378532118582) (lf 99517145063557) (lf 99517145063557)) (node (lf 1400987) (lf 7822338316140471222316) (lf 1400987) (lf 1400987)) (node (lf 999920077649821850) (lf 1071971068778758224) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 13624500363) (lf 3490125) (lf 8560118002699601379364) (lf 13624500363)) (node (lf 8560118009301034107016) (lf 8264852992934283558928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670170696942895236) (lf 8265096207105371308084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 936845488643768328) (lf 16443580645) (lf 16443580645))) (node (node (lf 114910844559501) (lf 3506559) (lf 8781587028970692018232) (lf 114910844559501)) (node (lf 106114751783081) (lf 9371702681051725103134) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912724082829) (lf 738675560167014408) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663206) (lf 8559964868217642598414) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1261038684136980500) (lf 878297596123529256) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 65424633258023) (lf 7379481348182792060968) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262509879364) (lf 11812167712) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577896681) (lf 1071953478270435348) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 134152230699040) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1008913531800387648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592311) (lf 9371756733043346669614) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 5534689829625983565832) (lf 8523620447) (lf 8523620447))) (node (node (lf 112709673787525) (lf 3473751) (lf 828759099599945766) (lf 112709673787525)) (node (lf 11068532857727317475340) (lf 6641611572038928285712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874311) (lf 9371864823832450269238) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 8781541966586139164680) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 864770297789153296) (lf 8707908146763358076998) (lf 14161207443)) (node (lf 7717953587) (lf 7822203200455068467230) (lf 7717953587) (lf 7717953587)) (node (lf 5436432399) (lf 85221546655756) (lf 5436432399) (lf 5436432399)) (node (lf 1657385143260479568) (lf 7231862345302922264590) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10551816850933027094542) (lf 1144006675268616232) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 135802505322663) (lf 7822239234749645635624) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 882795697320525860) (lf 65426780905495) (lf 65426780905495)) (node (lf 16376365244) (lf 8781587009179482718228) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 11208302727) (lf 3473717) (lf 1062958370958917664) (lf 11208302727)) (node (lf 31338833174537) (lf 963882481382768716) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114325175) (lf 9371846805035894243374) (lf 17114325175) (lf 17114325175)) (node (lf 15101321425) (lf 7305586267904576503816) (lf 15101321425) (lf 15101321425))) (node (node (lf 96216999387275) (lf 3162467) (lf 1098979475960266808) (lf 96216999387275)) (node (lf 8707655931444491223180) (lf 7896026197850478526480) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512009) (lf 7896161332227578953792) (lf 13490512009) (lf 13490512009)) (node (lf 13282128667113555558440) (lf 8559955859918876213260) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080563207) (lf 1144021517400522768) (lf 2080563207) (lf 2080563207)) (node (lf 64325255864341) (lf 7896026205547059920926) (lf 64325255864341) (lf 64325255864341)) (node (lf 663629) (lf 891797947900542990) (lf 663629) (lf 663629)) (node (lf 16443662517) (lf 6789077440436839301140) (lf 16443662517) (lf 16443662517))) (node (node (lf 4362346527) (lf 819750800632234030) (lf 4362346527) (lf 4362346527)) (node (lf 4362543157) (lf 8265105207707556298792) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 101166882185272) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 828759098526203926) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 9002947939163911618582) (lf 1138823)) (node (lf 1400995) (lf 1008913530995081268) (lf 1400995) (lf 1400995)) (node (lf 1007679) (lf 7896026213243641315372) (lf 1007679) (lf 1007679)) (node (lf 1007691) (lf 1044942876092203076) (lf 1007691) (lf 1007691))) (node (node (lf 756683911430455428) (lf 3293509) (lf 8781397866791225835556) (lf 756683911430455428)) (node (lf 128104984289445) (lf 1144037459110920259) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 7822284277342989189172) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 7674584199774221926408) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035172900632860393480) (lf 3277175) (lf 1099009162774216814) (lf 10035172900632860393480)) (node (lf 131403384971407) (lf 9371909838938003128336) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 9371954912317672259668) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 1098975075497836556) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214780949) (lf 954849988058832926) (lf 2214780949) (lf 2214780949)) (node (lf 6936804533563976614036) (lf 8265105202209998159902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734800) (lf 747682760361295894) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114783959) (lf 7674584206371291693076) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 882796790993436704) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 1144021519950659638) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575917) (lf 7896161321232462676012) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 1071984265065775208) (lf 794717) (lf 794717))) (node (node (lf 24740152582155) (lf 3457359) (lf 8560172045895129923620) (lf 24740152582155)) (node (lf 11611234443) (lf 7379454313390888255504) (lf 11611234443) (lf 11611234443)) (node (lf 6912925767) (lf 7379562420672666271798) (lf 6912925767) (lf 6912925767)) (node (lf 15906676933) (lf 7231952413996934955016) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674638247921714299016) (lf 878288798419763216) (lf 9076861034940148318264) (lf 7674638247921714299016)) (node (lf 97318390276241) (lf 7084324430306089467934) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306155323589) (lf 882790748243132424) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017630382) (lf 747675606019473422) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1269907) (lf 819747502097350696) (lf 1269907) (lf 1269907)) (node (lf 93696104730989123407855638) (lf 8264925063722461151272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509764628) (lf 108859906113568) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577798329) (lf 7674674278363839266836) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1105927) (lf 3440941) (lf 936849882931986464) (lf 1105927)) (node (lf 127004935774343) (lf 918844288233209928) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228309039) (lf 7896026214343152943150) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 792714907404632072) (lf 6376054815) (lf 6376054815))) (node (node (lf 918813498284261508) (lf 3391835) (lf 7674674288259443916838) (lf 918813498284261508)) (node (lf 130304007577771) (lf 7895990169053459496976) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120437257) (lf 8265105215404137693238) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 9002947931467330224136) (lf 16577798375) (lf 16577798375))) (node (node (lf 696341) (lf 900827137522073616) (lf 8707908152260916215888) (lf 696341)) (node (lf 12282388627) (lf 6715425577628246376478) (lf 12282388627) (lf 12282388627)) (node (lf 7449747471) (lf 828747552983023628) (lf 7449747471) (lf 7449747471)) (node (lf 16443662547) (lf 8707601871202370748430) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960982613777367054) (lf 819749701120606252) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9076653869361651925142) (lf 7822284270745919422504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248573974) (lf 1062939682415673380) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8523800687) (lf 738672804677025814) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13355835527) (lf 3473719) (lf 1071971067906097184) (lf 13355835527)) (node (lf 57728185999397) (lf 1144026466477916236) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581121) (lf 9371864819434403758126) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 738665108095631368) (lf 843843) (lf 843843))) (node (node (lf 96217938911371) (lf 3178857) (lf 1044942877501489220) (lf 96217938911371)) (node (lf 1433647) (lf 7822284257551779889168) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 9371909865326282195008) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 747674506507845644) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5838921751) (lf 783715955963707422) (lf 5838921751) (lf 5838921751)) (node (lf 93091568025198314593337380) (lf 7822284265248361283614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794705) (lf 1044920335231418382) (lf 794705) (lf 794705)) (node (lf 2007221) (lf 8559964871516177481748) (lf 2007221) (lf 2007221))) (node (node (lf 270353) (lf 954858789453594670) (lf 270353) (lf 270353)) (node (lf 101717107974313) (lf 7379481350381815316524) (lf 101717107974313) (lf 101717107974313)) (node (lf 1761493) (lf 114361021718608) (lf 1761493) (lf 1761493)) (node (lf 3318163) (lf 1044931880640380950) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 9003083047152732979222) (lf 1204363)) (node (lf 55528894341157) (lf 864791194952532022) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548467) (lf 7527136367765052981292) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 936857584546742342) (lf 1810635) (lf 1810635))) (node (node (lf 900812294115631238) (lf 3293511) (lf 936845490522816548) (lf 900812294115631238)) (node (lf 128105521225897) (lf 6420178585559972954128) (lf 128105521225897) (lf 128105521225897)) (node (lf 46734412161093) (lf 7527172400960118521908) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 6789149491433807593480) (lf 7047258181) (lf 7047258181))) (node (node (lf 79724190736521) (lf 3187075) (lf 8707746009480191049784) (lf 79724190736521)) (node (lf 8781505959783715651750) (lf 6641584558137745408030) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 129752774959212) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 9076734909961325903884) (lf 1957999) (lf 1957999))) (node (node (lf 3825475607) (lf 1008893184392585246) (lf 3825475607) (lf 3825475607)) (node (lf 9002857884217955877012) (lf 7379472340983537303592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 1044920335768289302) (lf 16309199059) (lf 16309199059)) (node (lf 16577650871) (lf 6789149498030877360148) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 1107976775717404704) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 918839888039215168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 499757) (lf 9371909854331165917228) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 1108015261108060268) (lf 15101305045) (lf 15101305045))) (node (node (lf 5167521805) (lf 3391829) (lf 8781541981979301953572) (lf 5167521805)) (node (lf 8633859947400709554314) (lf 6420241635954756255760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 8265006136212335362102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 8781478916191355863048) (lf 15369543845) (lf 15369543845))) (node (node (lf 1543675923) (lf 783715955024183312) (lf 8781587035567761784900) (lf 1543675923)) (node (lf 864788446912544936) (lf 7895981169550786134046) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121509793800333) (lf 1062934733338279944) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976913) (lf 891790796242812942) (lf 7449976913) (lf 7449976913))) (node (node (lf 6241296397) (lf 900812289283219496) (lf 6241296397) (lf 6241296397)) (node (lf 105015777091751) (lf 7379508369780556333096) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443482325) (lf 129752774836256) (lf 16443482325) (lf 16443482325)) (node (lf 2007225) (lf 7674728321559367811092) (lf 2007225) (lf 2007225)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 891820483057057824) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 963880277192015939) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8523341871) (lf 7527136368864564609070) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 7674512142180183867400) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828891648401540) (lf 3539291) (lf 8781587019075087368230) (lf 918828891648401540)) (node (lf 97318390243469) (lf 7379508356586416799760) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 7822320312737077985344) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 9076842994153359736840) (lf 16040911047) (lf 16040911047))) (node (node (lf 98966046916740) (lf 954870333050617872) (lf 9076861048134287851600) (lf 98966046916740)) (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407054918) (lf 936825696562053132) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1108019665060905138) (lf 1062946278613024782) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 999903581552459926) (lf 918841537910636588) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1515577) (lf 7527172394363048755240) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 96768164585510) (lf 14430134423) (lf 14430134423)) (node (lf 140204243140798) (lf 891795194289324054) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 7305658333200028598407) (lf 3473723) (lf 1071984262045827104) (lf 7305658333200028598407)) (node (lf 97318121824421) (lf 963886874261880899) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171377) (lf 8265105211006091182126) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990885) (lf 882780298318970888) (lf 1990885) (lf 1990885))) (node (node (lf 783705509597364358) (lf 3285391) (lf 1044943977013116998) (lf 783705509597364358)) (node (lf 11142112669538808283150) (lf 7527172381168909221904) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15638077641) (lf 9371864833728054919240) (lf 15638077641) (lf 15638077641)) (node (lf 15906726059) (lf 1044912086343483404) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832447049751) (lf 878300893987373086) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 7527172388865490616350) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 85222083526676) (lf 6510223437) (lf 6510223437)) (node (lf 16443416757) (lf 828743699054985236) (lf 16443416757) (lf 16443416757))) (node (node (lf 6509830161) (lf 1144009973803499566) (lf 6509830161) (lf 6509830161)) (node (lf 12416639145) (lf 9371729710346070769708) (lf 12416639145) (lf 12416639145)) (node (lf 15101239497) (lf 134152231018612) (lf 15101239497) (lf 15101239497)) (node (lf 3514795) (lf 8560117995003019984918) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3326217) (lf 8560172038198548529174) (lf 548871)) (node (lf 53330676293649) (lf 878307492533633076) (lf 53330676293649) (lf 53330676293649)) (node (lf 864792845495992488) (lf 7822230229749414133804) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778333) (lf 1044936279022436408) (lf 778333) (lf 778333))) (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 1108016358136594464) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 1144030862041055299) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115624272048) (lf 7527091336166825705524) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892547) (lf 1071931485487104008) (lf 1892547) (lf 1892547))) (node (node (lf 9346855575561) (lf 3539315) (lf 1071971072335528016) (lf 9346855575561)) (node (lf 97318524510375) (lf 7896125277042280857616) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 7896161338824648720460) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 7674584201973245181964) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 864777994370547742) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447589) (lf 7822338308443889827870) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223377) (lf 891797948303196180) (lf 6510223377) (lf 6510223377)) (node (lf 13798732086116386258998) (lf 1071938082556870676) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 891802890870751264) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 954870335600754742) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564827) (lf 7527172396562072010796) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 1044949473161969744) (lf 1728715) (lf 1728715))) (node (node (lf 13624254603) (lf 3391821) (lf 1107982276363206692) (lf 13624254603)) (node (lf 8560081976655523119240) (lf 7526983229984559317008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670172896167502018) (lf 8265060178308352278580) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 828759097586679816) (lf 7852564517) (lf 7852564517))) (node (node (lf 114910844559503) (lf 3408255) (lf 8707755016679445807160) (lf 114910844559503)) (node (lf 97318524526761) (lf 7822176178857304195102) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114947084) (lf 698139315229851656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 792714907807285262) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825475593) (lf 774711505823563816) (lf 3825475593) (lf 3825475593)) (node (lf 31339772698647) (lf 9371720700947792756776) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 90170355646496) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 891809493175287828) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 127555160834080) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 963875879145463872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548469) (lf 7822230230848925761582) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 8781280757807751200776) (lf 1826911) (lf 1826911))) (node (node (lf 95117487743115) (lf 3359063) (lf 9076734923155465437220) (lf 95117487743115)) (node (lf 59926403915789) (lf 7895981161854204739600) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 9371846809433940754486) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 9002893888271801679880) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 819734301515366416) (lf 9076861041537218084932) (lf 12013707411)) (node (lf 1466419) (lf 7084333437505344225310) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 698139315498287116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 1107963581577822222) (lf 7315726417) (lf 7315726417))) (node (node (lf 1279072875734794252) (lf 1008898686447255592) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 135801968418983) (lf 7084369471799921393704) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 747687708499165220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007723) (lf 8560181044298291658772) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 1107993268392067104) (lf 4765048839)) (node (lf 31338833174565) (lf 1144024269602144328) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114341567) (lf 7527172397661583638574) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 6051207670890045292552) (lf 17114587295) (lf 17114587295))) (node (node (lf 3154370575) (lf 3473761) (lf 936849889374634040) (lf 3154370575)) (node (lf 130303739076749) (lf 9371756716550672252944) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 7896125303430559924288) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 6051198665889813790732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 116560313360516) (lf 1008913528579162128) (lf 9076897092324469669996) (lf 116560313360516)) (node (lf 33538930286629) (lf 7379517371482252951582) (lf 33538930286629) (lf 33538930286629)) (node (lf 12322920488879004368910) (lf 738675560569667598) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 13724904574675183108148) (lf 675621310113693716) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 4362346527) (lf 1008913530458210348) (lf 4362346527) (lf 4362346527)) (node (lf 4362543159) (lf 7896161319033439420456) (lf 4362543159) (lf 4362543159)) (node (lf 16577650839) (lf 1071947981182058534) (lf 16577650839) (lf 16577650839)) (node (lf 8523620417) (lf 792723704437309462) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 8781541974282720559126) (lf 1204357)) (node (lf 417827) (lf 963869282075697204) (lf 417827) (lf 417827)) (node (lf 1007677) (lf 7084369473998944649260) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 891820488761327684) (lf 778315) (lf 778315))) (node (node (lf 110510650499205) (lf 3178821) (lf 7305658340891777351716) (lf 110510650499205)) (node (lf 128104447402121) (lf 1008923977362178134) (lf 128104447402121) (lf 128104447402121)) (node (lf 614467) (lf 9371765743541136310324) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 792723703497785352) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898505) (lf 3162487) (lf 1108013063494090856) (lf 44531361898505)) (node (lf 97318524477583) (lf 8265096187314162008080) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 9371909871923351961676) (lf 15772262603) (lf 15772262603)) (node (lf 15906726061) (lf 1044931879969292300) (lf 15906726061) (lf 15906726061))) (node (node (lf 963870385950048390) (lf 900827138461597726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 134702591025301) (lf 7896161313535881281566) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085524113) (lf 85222217744406) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880279) (lf 792723704303091732) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 1107975676205760544) (lf 2483101701)) (node (lf 99517413499013) (lf 1008913531129298998) (lf 99517413499013) (lf 99517413499013)) (node (lf 855787295240175770) (lf 7896125292435443646508) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 1098992668690514000) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 8781478931584518651940) (lf 7453250302387237781643)) (node (lf 1400875) (lf 9371657637358869921808) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 9371900851529957670964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1044931879700856840) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559497) (lf 3539327) (lf 9076734934150581715000) (lf 114910844559497)) (node (lf 97318524493969) (lf 6420241643651337650206) (lf 97318524493969) (lf 97318524493969)) (node (lf 112713566560397) (lf 747682759421771784) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983726) (lf 8781325797102559870990) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1261038684136980488) (lf 810740302842593320) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 65424633159703) (lf 7527055300772736909352) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200348022960848916) (lf 101165472088096) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023669) (lf 1107982275289464852) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13221666949) (lf 3424553) (lf 135251742343200) (lf 13221666949)) (node (lf 100617059377319) (lf 1144019869408149568) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592303) (lf 7084369475098456277038) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 666607513789169672) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552868493) (lf 3490135) (lf 1044931881714122790) (lf 112711552868493)) (node (lf 11068532865973856059404) (lf 6715398548333900709904) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453641) (lf 7896161326730020814902) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 9002902895471056437256) (lf 7986798631) (lf 7986798631))) (node (node (lf 1220629) (lf 878307490117713936) (lf 8781695123058330501190) (lf 1220629)) (node (lf 12282405043) (lf 7895990176750040891422) (lf 12282405043) (lf 12282405043)) (node (lf 7449747527) (lf 738675560435449868) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 7305649321597894688782) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960966121102950414) (lf 1144021519011135528) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 135801968320663) (lf 7896026211044618059816) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672326) (lf 891802896575283236) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 15839494332) (lf 9076734914359372414996) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 1071965570347876384) (lf 13355786375)) (node (lf 57728185999399) (lf 963882476215304259) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819226783) (lf 7822338317239982850094) (lf 12819226783) (lf 12819226783)) (node (lf 15101305041) (lf 7674521149379438624776) (lf 15101305041) (lf 15101305041))) (node (node (lf 87420906365063) (lf 3195235) (lf 1107986675215024184) (lf 87420906365063)) (node (lf 8707709976289488486540) (lf 8264961079325340647440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 8265096213702441074752) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257833) (lf 8781316788803793485836) (lf 15638257833) (lf 15638257833))) (node (node (lf 3691241495) (lf 756694358199435294) (lf 3691241495) (lf 3691241495)) (node (lf 64325524299813) (lf 8264961087021922041886) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448785) (lf 891790799799894030) (lf 5436448785) (lf 5436448785)) (node (lf 16443662517) (lf 7231799298206673846292) (lf 16443662517) (lf 16443662517))) (node (node (lf 6509830175) (lf 864786796906020910) (lf 6509830175) (lf 6509830175)) (node (lf 3825639465) (lf 9371909852132142661672) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 101166881923128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 882802294054748182) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 9076734915458884042774) (lf 1204359)) (node (lf 1466531) (lf 1144013272338382900) (lf 1466531) (lf 1466531)) (node (lf 417835) (lf 8264961094718503436332) (lf 417835) (lf 417835)) (node (lf 12765696389844770111562) (lf 1062957274601717828) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 900799099506311300) (lf 3342661) (lf 828759099465728036) (lf 900799099506311300)) (node (lf 128105521160357) (lf 1144037463741677664) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663171) (lf 7896071253637961613364) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069))) (node (node (lf 10035389081661512728588) (lf 3309943) (lf 7305793459875714990136) (lf 10035389081661512728588)) (node (lf 131403384938639) (lf 9371954874934276915216) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 9371954913417183887446) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 8781478918390379118604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675913) (lf 963857187447791646) (lf 1543675913) (lf 1543675913)) (node (lf 9002857885867424759972) (lf 9371909846634584522782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329702032) (lf 96767426347030) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114783927) (lf 8560027921910960783380) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 936839987327189024) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 900825489529700416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532541) (lf 8265096202707324796972) (lf 532541) (lf 532541)) (node (lf 6241820749) (lf 1108013062084804712) (lf 6241820749) (lf 6241820749))) (node (node (lf 3020005387) (lf 3490127) (lf 8781532974780047196196) (lf 3020005387)) (node (lf 15772000427) (lf 7527028265980833103888) (lf 15772000427) (lf 15772000427)) (node (lf 5839052807) (lf 7527136373262611120182) (lf 5839052807) (lf 5839052807)) (node (lf 15906676901) (lf 7305739390291907379208) (lf 15906676901) (lf 15906676901))) (node (node (lf 936845489248256140) (lf 756694357259911184) (lf 7674737355146901635140) (lf 936845489248256140)) (node (lf 106114751766673) (lf 7379472335485979164702) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 891797947497889800) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 96766552965134) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269899) (lf 878301994170105896) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 9371729708147047514152) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 114359611818016) (lf 14295916741) (lf 14295916741)) (node (lf 2023609) (lf 8560117993903508357140) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 1044936275599491104) (lf 1006706695)) (node (lf 100617059360903) (lf 954873083104755784) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 8264961095818015064110) (lf 4228309023) (lf 4228309023)) (node (lf 1040479) (lf 6789068426640514777096) (lf 1040479) (lf 1040479))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 8560118003799113007142) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 8264925050528321617936) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 9371909859828724056118) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 9076734907762302648328) (lf 15638257863) (lf 15638257863))) (node (node (lf 5704687637) (lf 918823943845543952) (lf 8781695128555888640080) (lf 5704687637)) (node (lf 16308953267) (lf 7084360459103108497438) (lf 16308953267) (lf 16308953267)) (node (lf 5033746447) (lf 882790748511567884) (lf 5033746447) (lf 5033746447)) (node (lf 16443662515) (lf 8781388847497343172622) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014031999119) (lf 864785697394393132) (lf 105014031999119) (lf 105014031999119)) (node (lf 9076626847213796245654) (lf 7896071247040891846696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 1071946881670430756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 115457101795695841518534718) (lf 96767089836054) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 1098992666072973344) (lf 11208417415)) (node (lf 57727112224777) (lf 1144026463994478659) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362543137) (lf 7896161322331974303790) (lf 4362543137) (lf 4362543137)) (node (lf 106994141370981130044981282) (lf 747672307484590088) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911367) (lf 3211625) (lf 1062957276011003972) (lf 96217938911367)) (node (lf 25841409253391) (lf 7896071233846752313360) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012101) (lf 9371954901322555981888) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 96766418747404) (lf 1925227) (lf 1925227))) (node (node (lf 30238650327059) (lf 878297595452440606) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593337364) (lf 7896071241543333707806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223377) (lf 1062934733740933134) (lf 6510223377) (lf 6510223377)) (node (lf 16443547829) (lf 738671705165398036) (lf 16443547829) (lf 16443547829))) (node (node (lf 532513) (lf 1008901984982138926) (lf 532513) (lf 532513)) (node (lf 12416639157) (lf 7527055302971760164908) (lf 12416639157) (lf 12416639157)) (node (lf 15101255881) (lf 127555161251944) (lf 15101255881) (lf 15101255881)) (node (lf 3350935) (lf 7231952421693516349462) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3490073) (lf 747687700647411744) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 864791188510081078) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548459) (lf 7822284272944942678060) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1044943975603830854) (lf 1810587) (lf 1810587))) (node (node (lf 900812294115631236) (lf 3342663) (lf 1044931881579905060) (lf 900812294115631236)) (node (lf 128104984289417) (lf 6641539514444890226704) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681079912863791333380) (lf 7822320306140008218676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 7231871349203642138632) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316511015053) (lf 3219847) (lf 8781532985775163473976) (lf 97316511015053)) (node (lf 8781442908838841073806) (lf 6715371534432717832222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132458639373) (lf 130852286586990) (lf 51132458639373) (lf 51132458639373)) (node (lf 909419) (lf 8781713105571002810380) (lf 909419) (lf 909419))) (node (node (lf 3825393673) (lf 1008913529518686238) (lf 3825393673) (lf 3825393673)) (node (lf 9002857885867424645268) (lf 7527046293573482151976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 1062934734277804054) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421719) (lf 8560036929110215540756) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 101166881374240) (lf 9463472261)) (node (lf 1368103) (lf 954868685058244672) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 9371954890327439704108) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1108015258960576620) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217707533) (lf 3424597) (lf 8560226089090658467876) (lf 42334217707533)) (node (lf 1417261) (lf 6641602564839673528336) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 9371810780636921724982) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 783705504496336912) (lf 9076734940747651481668) (lf 3422724115)) (node (lf 797232803100295312) (lf 8264916051025648255006) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130305886822541) (lf 1071941932593037320) (lf 130305886822541) (lf 130305886822541)) (node (lf 909417) (lf 936826793187606542) (lf 909417) (lf 909417))) (node (node (lf 1279055281669701644) (lf 900827139132686376) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 101717107859607) (lf 7822230227550390878248) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443416773) (lf 130852286480416) (lf 16443416773) (lf 16443416773)) (node (lf 1908921) (lf 8560172037099036901396) (lf 1908921) (lf 1908921)))) (node (node (node (lf 2617368583) (lf 3440943) (lf 936856480001851424) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 963880284506996808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341855) (lf 7822284274044454305838) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 8559955857719852957704) (lf 17114603743) (lf 17114603743))) (node (node (lf 1171471) (lf 3318163) (lf 8781695105466144456742) (lf 1171471)) (node (lf 130304007577765) (lf 7527082309176361648144) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 7896107289032050409536) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 9076861008551869251592) (lf 16040911015) (lf 16040911015))) (node (node (lf 116558232961156) (lf 963849490866397200) (lf 9003083079038570184784) (lf 116558232961156)) (node (lf 31339638579237) (lf 7896017198347805163550) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322848423588385046542) (lf 1044920335097200652) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2007157) (lf 8781532962685419290638) (lf 2007157) (lf 2007157))) (node (node (lf 999903581552459918) (lf 954857689941966892) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35737953558581) (lf 9371846801737359360040) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038151) (lf 828753601303609382) (lf 14967038151) (lf 14967038151)) (node (lf 140203706269886) (lf 936831191234117654) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1122313) (lf 3506491) (lf 1108013059601661984) (lf 1122313)) (node (lf 101716168335525) (lf 1008922875703066708) (lf 101716168335525) (lf 101716168335525)) (node (lf 869299194305118384) (lf 9371909855430677545006) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 891787497707929608) (lf 1876163) (lf 1876163))) (node (node (lf 783713206245908618) (lf 3375473) (lf 1062958375522631750) (lf 783713206245908618)) (node (lf 11142328850567594852390) (lf 7822320286348798918672) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027399305) (lf 9371900862525073948744) (lf 14027399305) (lf 14027399305)) (node (lf 16040943819) (lf 1071933684510359564) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488019) (lf 819744752982736926) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973740181) (lf 7822320294045380313118) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 81372115107860) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 882786895388737556) (lf 2023543) (lf 2023543))) (node (node (lf 6510092321) (lf 819754099167117364) (lf 6510092321) (lf 6510092321)) (node (lf 106115288703145) (lf 6715425585324827770924) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843413) (lf 135251742646390) (lf 1843413) (lf 1843413)) (node (lf 3547567) (lf 8781478923887937257494) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 8781532967083465801750) (lf 77978150488493595035746308)) (node (lf 303139) (lf 900818892459933748) (lf 303139) (lf 303139)) (node (lf 516157) (lf 7896017206044386557996) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1062950677531951160) (lf 761931) (lf 761931))) (node (node (lf 92918464454791) (lf 3440961) (lf 1108019656671526944) (lf 92918464454791)) (node (lf 128104984289447) (lf 1144030866671910996) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115490054320) (lf 7822239241346715402292) (lf 106115490054320) (lf 106115490054320)) (node (lf 1892515) (lf 1098953083653980168) (lf 1892515) (lf 1892515))) (node (node (lf 18143082831885) (lf 3178869) (lf 1062977067220303976) (lf 18143082831885)) (node (lf 97318524510351) (lf 8265060158517142978576) (lf 97318524510351) (lf 97318524510351)) (node (lf 630859) (lf 8265096220299510841420) (lf 630859) (lf 630859)) (node (lf 59930564993069) (lf 8560027917512914272268) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 819742003734659206) (lf 878307491057238046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447573) (lf 7896125284738862252062) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 936833944576983060) (lf 123709085556937) (lf 123709085556937)) (node (lf 13798700558169410289718) (lf 1098959680723746836) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1089541) (lf 3490077) (lf 936838887815544864) (lf 1089541)) (node (lf 95119098552453) (lf 963877534855512118) (lf 95119098552453) (lf 95119098552453)) (node (lf 1466539) (lf 7896107278036934131756) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1062963871671484496) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3440973) (lf 7305739405685070168100) (lf 11476787339)) (node (lf 8560118005452542083208) (lf 7822131135164449013776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7822338331541218279556) (lf 9371864822732938641460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 882802293115224072) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316510998665) (lf 3441023) (lf 8781541992974418231352) (lf 97316510998665)) (node (lf 106114751783085) (lf 7895963155152276619294) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082885) (lf 698140414741495816) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 675618011578810382) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330428900450144256008) (lf 878296496611885096) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 65424767508519) (lf 6641611585233067819048) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 91269867290656) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805189939383) (lf 936845489449074708) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074117765) (lf 3260711) (lf 129754184122400) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1008911880586788928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548461) (lf 7896017207143898185774) (lf 1548461) (lf 1548461)) (node (lf 6510338135) (lf 639585916024897544) (lf 6510338135) (lf 6510338135))) (node (node (lf 112709673787531) (lf 3408215) (lf 8781695104366632828964) (lf 112709673787531)) (node (lf 11068316684945203691532) (lf 8264916043329066860560) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259987013) (lf 7896125297933001785398) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 9076680864566774104072) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161191059) (lf 878301992559493136) (lf 8560226107782356140102) (lf 14161191059)) (node (lf 3691421747) (lf 7379481342685233922078) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 666609718919331852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893009) (lf 6125057700878335901710) (lf 893009) (lf 893009))) (node (node (lf 1302559) (lf 1008898681950724136) (lf 1302559) (lf 1302559)) (node (lf 135801968418967) (lf 7379517376979811090472) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 96768030367780) (lf 1761367) (lf 1761367)) (node (lf 16376496348) (lf 8781541973183208931348) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 936857579513495584) (lf 9597689991)) (node (lf 22542605918217) (lf 954875282128011340) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292335) (lf 7822320302841473335342) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 6789077433839769534472) (lf 1843297) (lf 1843297))) (node (node (lf 81604190059559036492267526) (lf 3514795) (lf 1044936280431722552) (lf 81604190059559036492267526)) (node (lf 6936768500368374268044) (lf 7379517363785671557136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 8265060184905422045248) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 792714907673067532) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 1144003925214478352) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 7527091324072197799966) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 96767426281486) (lf 1712209) (lf 1712209)) (node (lf 1675403389523623988) (lf 6051207677487115059220) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 6509830175) (lf 1144008874291871788) (lf 6509830175) (lf 6509830175)) (node (lf 3825655849) (lf 8265096200508301541416) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 1098969578946330662) (lf 135804116164759) (lf 135804116164759)) (node (lf 794689) (lf 7305649325995941199894) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1335429) (lf 3440913) (lf 8560226081394077073430) (lf 1335429)) (node (lf 1351843) (lf 1008905283517022260) (lf 1351843) (lf 1351843)) (node (lf 516147) (lf 7379517379178834346028) (lf 516147) (lf 516147)) (node (lf 680011) (lf 891820486613844036) (lf 680011) (lf 680011))) (node (node (lf 110512261111941) (lf 3195205) (lf 7674593222366639472676) (lf 110512261111941)) (node (lf 101716705222821) (lf 1144031961552699459) (lf 101716705222821) (lf 101716705222821)) (node (lf 680003) (lf 7379562419573154644020) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 6789140484234552836104) (lf 1990851) (lf 1990851))) (node (node (lf 18143082815497) (lf 3211639) (lf 1071986465498316908) (lf 18143082815497)) (node (lf 131403519221927) (lf 9371900831738748370960) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 9371954907919625748556) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 1062946278478807052) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386419851398) (lf 918823944785068062) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 103915996881045) (lf 8265096195010743402526) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 82471626735638) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880247) (lf 6789140490831622602772) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 96768163627040) (lf 4630585349)) (node (lf 125906229502117) (lf 1144014371850010678) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 8265060173910305767468) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 1107999867945271376) (lf 6510321749) (lf 6510321749))) (node (node (lf 1155085) (lf 3408207) (lf 7305793448880598712356) (lf 1155085)) (node (lf 3154485291) (lf 6346436645261274316816) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 9371909858729212428340) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1062946278210371592) (lf 15638241445) (lf 15638241445))) (node (node (lf 792713258540826760) (lf 734173610343907344) (lf 8707908139066776682552) (lf 792713258540826760)) (node (lf 106114751783057) (lf 6641602572536254922782) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886871693) (lf 96767426232328) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 9076473702282449567758) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1261038684136964104) (lf 878300894658461736) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 93694038668630720082395158) (lf 7822203205952626606120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879316) (lf 107762541953056) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577896633) (lf 7231952420594004721684) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221798021) (lf 3375405) (lf 882806686598234144) (lf 13221798021)) (node (lf 96218610196615) (lf 1144019866924638272) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592287) (lf 7379517380278345973806) (lf 4362592287) (lf 4362592287)) (node (lf 778327) (lf 6051198663690790535176) (lf 778327) (lf 778327))) (node (node (lf 112711552835717) (lf 3539287) (lf 1071953479478394918) (lf 112711552835717)) (node (lf 11068532865973856010252) (lf 7084333429808762830864) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259986953) (lf 8265096208204882935862) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 8560226073697495678984) (lf 6912794663) (lf 6912794663))) (node (node (lf 172051) (lf 900809545336029200) (lf 8781713137456840015942) (lf 172051)) (node (lf 12148170899) (lf 8264925058224903012382) (lf 12148170899) (lf 12148170899)) (node (lf 5436399631) (lf 747682759690207244) (lf 5436399631) (lf 5436399631)) (node (lf 111830139851395719213236274) (lf 7674584203072756809742) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10551960982613844549654) (lf 783720904101576748) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 7010591510958326464662) (lf 8264961092519480180776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12617996332616565440534) (lf 891802894427799588) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 134156258083004) (lf 8781695095570539806740) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 1107994367903711264) (lf 10134610055)) (node (lf 57727112241161) (lf 1008918477656555596) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325167) (lf 7896125293534955274286) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 8559964864919107715080) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 96216999387271) (lf 3260771) (lf 891820490170613828) (lf 96216999387271)) (node (lf 8707709974640019669132) (lf 7379562399781945344016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399365) (lf 9371900858127027437632) (lf 14027399365) (lf 14027399365)) (node (lf 15638241449) (lf 675616912067182604) (lf 15638241449) (lf 15638241449))) (node (node (lf 5838725143) (lf 878294296917508126) (lf 5838725143) (lf 5838725143)) (node (lf 64324987297813) (lf 7379562407478526738462) (lf 64324987297813) (lf 64324987297813)) (node (lf 663625) (lf 936833944174329870) (lf 663625) (lf 663625)) (node (lf 2007269) (lf 7305586274501646270484) (lf 2007269) (lf 2007269))) (node (node (lf 35736342749201) (lf 864786790463569966) (lf 35736342749201) (lf 35736342749201)) (node (lf 4362543145) (lf 9371954888128416448552) (lf 4362543145) (lf 4362543145)) (node (lf 15101255893) (lf 107763951951940) (lf 15101255893) (lf 15101255893)) (node (lf 3219847) (lf 891809493309505558) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3424531) (lf 8781695096670051434518) (lf 1335431)) (node (lf 1351717) (lf 1144013269854871604) (lf 1351717) (lf 1351717)) (node (lf 11585104751533025017898) (lf 9371765739143089799212) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827037) (lf 1071964473856475204) (lf 1827037) (lf 1827037))) (node (node (lf 7379454313395251101828) (lf 3162439) (lf 882802294994272292) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 6198817656675055681552) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728707) (lf 8265006135112823734324) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 8781388844198808289288) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389081661512728584) (lf 3342711) (lf 7674728341350577111096) (lf 10035389081661512728584)) (node (lf 131404458745999) (lf 6346436652957855711262) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162629) (lf 85221547401228) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906480301) (lf 9076626823570268815372) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825393685) (lf 963877533244899358) (lf 3825393685) (lf 3825393685)) (node (lf 9002857885867424759956) (lf 9371954882630858309662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229187940496) (lf 828747553654112278) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577781975) (lf 8781388850795878055956) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 1044926379994693664) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 900825483422752832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074925) (lf 9371900847131911159852) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 1071986464089030764) (lf 761941) (lf 761941))) (node (node (lf 5167489035) (lf 3539279) (lf 7674737337554715590692) (lf 5167489035)) (node (lf 11745452171) (lf 7895963147455695224848) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 7822284278442500816950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 7674674271766769500168) (lf 16443547845) (lf 16443547845))) (node (node (lf 936845489248256136) (lf 878294295977984016) (lf 8781541999571487998020) (lf 936845489248256136)) (node (lf 106114751733905) (lf 7527046288075924013086) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306155323533) (lf 936833943771676680) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976937) (lf 828740400520101902) (lf 7449976937) (lf 7449976937))) (node (node (lf 2214764557) (lf 864783498371137576) (lf 2214764557) (lf 2214764557)) (node (lf 101717107957911) (lf 6715425583125804515368) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443416787) (lf 114357464334368) (lf 16443416787) (lf 16443416787)) (node (lf 2007273) (lf 8781478922788425629716) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1543577607) (lf 3506477) (lf 1071957873766367264) (lf 1543577607)) (node (lf 127005875364007) (lf 954873085252239432) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341879) (lf 9371765740242601426990) (lf 8523341879) (lf 8523341879)) (node (lf 778271) (lf 7231790284410349322248) (lf 778271) (lf 778271))) (node (node (lf 918828891648401546) (lf 3473755) (lf 8781478932684030279718) (lf 918828891648401546)) (node (lf 130303739125901) (lf 9371729694952907980816) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 9371954895824997842998) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 8781695088973470040072) (lf 15638257831) (lf 15638257831))) (node (node (lf 5704687637) (lf 918841536031588368) (lf 9076843033735778336848) (lf 5704687637)) (node (lf 16308920467) (lf 7379508364282998194206) (lf 16308920467) (lf 16308920467)) (node (lf 6375923727) (lf 891797947766325260) (lf 6375923727) (lf 6375923727)) (node (lf 16577880275) (lf 792724803412082702) (lf 16577880275) (lf 16577880275))) (node (node (lf 855771350710796430) (lf 878307491996762156) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9076653869361651826838) (lf 8265006128515753967656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134471) (lf 1071946879522947108) (lf 14430134471) (lf 14430134471)) (node (lf 140204243271902) (lf 828744798566613014) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 1107999865461932064) (lf 13355901063)) (node (lf 57728185999369) (lf 1144026468625399884) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568160) (lf 8265096203806836424750) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892581) (lf 96766150311944) (lf 1892581) (lf 1892581))) (node (node (lf 6420178585566483398790) (lf 3309929) (lf 1071964475265761348) (lf 6420178585566483398790)) (node (lf 34637770711055) (lf 8265006115321614434320) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490495625) (lf 7822338331533634011208) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 828739301008474124) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836371475) (lf 810737553727979550) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025196665124454420) (lf 8265006123018195828766) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 663569) (lf 1071941932995690510) (lf 663569) (lf 663569)) (node (lf 16443416757) (lf 747678904554356756) (lf 16443416757) (lf 16443416757))) (node (node (lf 794657) (lf 1008901980485607470) (lf 794657) (lf 794657)) (node (lf 106115288719529) (lf 7895990184446622285868) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843415) (lf 129754184507500) (lf 1843415) (lf 1843415)) (node (lf 3449251) (lf 7305739397988488773654) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597579) (lf 3375389) (lf 96768029392928) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 878307492667850806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548443) (lf 7896071249239915102252) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1062958374113345606) (lf 1827027) (lf 1827027))) (node (node (lf 1138699) (lf 3375433) (lf 1062946280089419812) (lf 1138699)) (node (lf 128105521160329) (lf 6715326490739862650896) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115941660810297348) (lf 9371846808334429126708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 7674593206973476683784) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059469) (lf 3416479) (lf 9076680890955053170744) (lf 114908697059469)) (node (lf 8781505959783715651726) (lf 7084306415907579953182) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 135250333098102) (lf 59928551661581) (lf 59928551661581)) (node (lf 1040495) (lf 9076861010750892507148) (lf 1040495) (lf 1040495))) (node (node (lf 2214764553) (lf 1144003926154002462) (lf 2214764553) (lf 2214764553)) (node (lf 1499191) (lf 7822194198753371848744) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 1071941933532561430) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421687) (lf 8781397857995132813332) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 107763951239200) (lf 10000343173)) (node (lf 30239724216359) (lf 954868679756505152) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559213) (lf 7084360467899201519662) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 1108016360619688046) (lf 1843421) (lf 1843421))) (node (node (lf 3020005381) (lf 3473749) (lf 8707800041680603316260) (lf 3020005381)) (node (lf 24741897609229) (lf 7084324422609508073488) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 7527172402059630149686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 7674728314962298044424) (lf 7449944167) (lf 7449944167))) (node (node (lf 5570207763) (lf 878297594512916496) (lf 8781695121958818873412) (lf 5570207763)) (node (lf 864788446912544912) (lf 9371720695450234617886) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132676) (lf 1098963530357309448) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944145) (lf 1044913185855111182) (lf 7449944145) (lf 7449944145))) (node (node (lf 1279072873855746060) (lf 918826693899681832) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 135802102669479) (lf 7896017203845363302440) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295802005) (lf 134150821412896) (lf 14295802005) (lf 14295802005)) (node (lf 135256306679992) (lf 8781532965983954173972) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 1044942872669356064) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 1008916278633300040) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575607) (lf 7896071250339426730030) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 8781316786604770230280) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603766799) (lf 3375457) (lf 9076861025044543668262) (lf 25840603766799)) (node (lf 130304007577741) (lf 7822230214356251344912) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 8265042170506912530496) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 639588115048153100) (lf 16577781959) (lf 16577781959))) (node (node (lf 116560313360530) (lf 963877532305375248) (lf 9076870055333542608976) (lf 116560313360530)) (node (lf 31339638579221) (lf 8264952079822667284510) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920481182422974478) (lf 1062934733606715404) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1675403390463279188) (lf 8781587005880947834894) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 8191210140077751713934) (lf 963864884029186092) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 31339772813353) (lf 7896125290236420390952) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038103) (lf 891803996086911014) (lf 14967038103) (lf 14967038103)) (node (lf 1148553160883421374) (lf 1044917583901622294) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2751602697) (lf 3522875) (lf 1071986461069115424) (lf 2751602697)) (node (lf 92919941079177) (lf 1008922871206674499) (lf 92919941079177) (lf 92919941079177)) (node (lf 869299194305118384) (lf 9371954891426951331886) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 936823494652723208) (lf 1876131) (lf 1876131))) (node (node (lf 783713206245908614) (lf 3457393) (lf 1071965574777389126) (lf 783713206245908614)) (node (lf 11142328842320922066958) (lf 8265042144118633463824) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035209) (lf 8265105225299742343240) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 1107962482066194444) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532435) (lf 819741998096760862) (lf 118208171532435) (lf 118208171532435)) (node (lf 99517816152213) (lf 7896107270340352737310) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 96767426330644) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 891794094777696276) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 4362346513) (lf 878301994975412276) (lf 4362346513) (lf 4362346513)) (node (lf 12953526453) (lf 7084360466799689891884) (lf 12953526453) (lf 12953526453)) (node (lf 1745097) (lf 882806692436803640) (lf 1745097) (lf 1745097)) (node (lf 3178761) (lf 9076626829067826954262) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p35679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c43c252f184121b341d68248a5df1b54976c49309d212f2975d2dd061a4ba686085591e9d4b8602692e0a5cf0824367824885171b5c14552e3804e00bc01592e2a5cb19943ed52e39f2642c42df84910d5a4b8627a84aaa5bf069481352dd861e47f296dc30f04b94b6614c809aa5af11c433281daa513082494452d591ee1baa969c5bf02b94b4646e8848a59f1d0c85f52cd85be14f406a46978d2e1baa965c6d90f524b2634487348bbf177c2ed862aa58f16fc91652c5a47e23ca961c55921814b0603c91cea57f1d4435b8692a57b066c81352bb8d6e16f492248638922218a95cc199204d4ade1d692a6a56b00b40148f04a5671b2c2e584b6a563237440152af80d202621ebc6df00da12fa1eac3d508420f5a918c20724614a9e10492a6a55b178c25f52ab801a00240c352a980120622953c6c500c209228dec4930971247614f850101350e7603984bc84571e4c3ca818a82b308ac0ac8399873a106c1cc490f80f246f2476c5e109711e0633a878111da247448752a58c2e063e23587da8317063c00a818aa5471e5490052a1a5424a8c814827120a94a8e13a827720414a867408e7904e639ca743ce4d1d0e0dbc739529f841e011c119529d8286056a94dc4190fb921564808854a5331b0c3755297855e0c0294ac6bb04754a4e37b872ca523028c06841dd883e106432f81dc84c311a42368260a51f119c1e7528d82860622945c6770cf21cb2944c84301c6091a10fc20700660b1410f528782860582942c0a301ed4a0e05180d4a207440c8828737220146560d891950c554a06108927f8dc2098290ec461243949f6198927b8806027293cc331090524b6496887f882e222c43f5277876649d64938871923221c2939c40308f949c60da80d28b37166c3ad526f814603e2936c21305660092935c3a7049149a6230847ca4cf0bcc3975265802e1a4a931c30f0e5d49862458065096d497e35282230ecb1d9441e925d91f6242292dc34d0859496620f842b05cd495e026815ca4ab084436e8692a4a71cc43ff52518296176c2d1524f85121b74035825ca49b021441cc8392497247440052498e6223ca923c1e7152d22f648c88bca48b124427b80430955490e003883712361fa2920c489093948fe48d8896a47b407c8228269205d48ee30e86290a8148e6103821ea46f067c0cc81a51ed535e66bc8d27032634926bcc19f033235e291ac4890d36134424e52338ea618aa918c3670d3a00dc110522f8ef61f2a916c14302b948ae0ed847108da03fa06dc66508e21f7206bc0d70016036a3d2c6610f4a1f6a914c45502da073a913c45901ca0742912c46524471e2c3ed41db8362076a910c4650cba1f6c36c84410c7e1f3437b8484a43f197490c521d85620c9c18f521b8c821dc43e7521988ca1f7290bc5d1242b1fdc41744878c861f32242c7cb0f9a1d440b2c6b10d25057e0af800d02c9027624384190909026e04e80090135484e034809aa423013425347ef8036005433180f88fdb001c3f787eca41f1bf4288520d814a14ac06a44c180ee1302905c78b0fb6187c3ad520991c6206e48c881a8983124c2f586df0981481e23787dea40b1ab4252428b84220ef4145825ea4071a7410f51df8926477a900c46b0fb147fe2f084bea3fb084436b828704b947ee1aa842ca3f3124c27286d5097d47de1a683d0a3eb246c47951f3828606328f2c49323c947c6248820f009e009229cc6b30a7212928f7c5330b2147b68f686ea8fe71fcc4854d779aee18aa8f6d1e711e947ae35d804f095147a646e8892a3cf247441c51e58bc6138c25d51e389ca478636a91d4a3bf178c27184be9083051421647f580960e440b0430b8fea2102056c1b501590c1618583050859477624984baa3ab124c25e51cf89264752415d1cf1055476e2ae91d98ff220c28ebc6b50e3100063608000a3ab1b8c25e51d3842209828e8c143030d473e49188dea39b0ac418f51cb892613028e4c4930dc61302488c2110dc60982403c911100d471e2208482a38b213c456c9231159470e31e8540a38311143e651bf923a223a8dec6e304bd46ee46f88c592462312459c81311c11fe63fc88b290a3247c42848cd91ce23323fbc7f7119121d646688e710e946e644988dd107d46de3218546800b21a448c882280030014000869b093a46d6375888f123a23d28d9c1b1036a03e28d8c6d90e5546be158831aa35b1a0c344872aa35719dc33c872aa35311745b248ff8ff223fa8d3c213042a10b28d2c2b105d9468e287862aa343111c38b87cea33f09a4816519d80de03e2475c44b11d5466e3fc8811022920864428813923e20823fdc7fb10254666112844305cd465e07a81dca32b052c0ed4867923e219a8c9c495092e18aa4a9c953129e00928c8c5990b5d463e2cc85d0a31b0dec8c4518b869a46261588443085945d63029174a30f11342258c4ea30b0c0420a83b291d70d1c1d948638d6e12aa399c8370e63246c42140ff8e621a0439940fd81fa004c07f47fd8ffa218a3f5c7eb11d619d28c1c3011252217e480885e90b3248c42c5181828600928bfc1b103b945f6441917b924620aa8bcc92b1067239c4194921924624828bbc41b07a145d63038560a2e70ff48b8c43d08f945be3fd8826a2db02e40e1916b822a45a6410891f1019459e381842b0c55) (ReplayFast.packedGroup 6 0x242e09080f89127092c361848b0f6a1eec86290c30e9a172c48a92b28ebf010c27b92ae893f1d3434c848b007216a424f889311ba242c3af5249831a006c07d52078cc2481a85fc0a901f5232636c86f70d25174630a88c90ba142f6136926b1e0b492437547878f0e3d3a749c093001603ea3c3c21125c2156412e86dd21811a5e2558285213512e67c981b71e0912ae84d824b1d2612ac137908f04c6084425c80790dc6097418792e28973092c85b8e93095609bc847821104ee42a4131909b26764cf47f4425f8422097c12e83b506090efe10883be89573a4c125869709aa42c424884cf216e130c84d92cf258616fc02684ab0cfe19dc35986b7217e430c25c85c70bc2178c8628fe90d8242f43a68787122623ec42392a7211e1cdc141807925b64302961ce9304961a5c26a90b1099e42dc26193130bc6124496153139d263e4c0ca8fe891db1b7c47652cf9d26092c34b84d52162124498985bf0986013425586b3259d4c4e85493371d254bee47088bb923e22ea975c283121d4b7e4108476a57348cc315814b0b4523e603c91c88d2f3a4c34b88f90bc64ae47f450bd873e0eb48478283265123e634b909b1d264b7c47c8059217a0a0c84748f9a5be1a5c749824b26763fa497590c50d824bec03b824b23e60e7c1de908f041223e412452eb8d2e4cec7f4807725be3a4c1e09316a58f122424f48f99096220447c86eb0d324d0295ac20904914a2610486c526351a5e749824b216e122c361805b2512171c25b889b112e237448d88f70ffe4a6434c869b218642c42de869725690c1e37d8306a51342dc96f8e9300b6092c99d8fe9267e423c9a19289073e4b9c3dd884b2186220447c890ca56b3c1495a931301094a26749805b04961b0c98c8f4f25d64d14479891b25120214013802f005642c49638f92a68b092c486929921861a6c85885bd0d2f012434b5343a16e4b7c1258805110223e448693418f76430a99fd0b725be4cec7f4909b04220a0c99ec3bd00ea4b8412c533ba5723a4a99cc30f24fd4c660379317a3e64bea96fd0a925be3a4a975cf05256a4ba60828084a5c71cf4860527f80ea08441e6927ea5c30c3418792e88d2f124412586c325321a5c34a9319217d243e108890ea58701dc25d50bd80b242f4108908ea55b1854464c8c91232235285ec05900ae423c7f4890f877a243a486c69925310efe37083be8497092c3de90bc9213130c8ea48ef80ee4ab22f5c49300ee17ac25f47838daa12f624984bc8497092c85e86d525c6130c2498783097b01b425e4783a152092c749878300ee06747f4478384964b8c26191e121791bd624980790979092e85e824b25d51b2e36886f2849742dc36587831d26019c7a790bd0dea092a3e8c29d0de5092e36587831d2601ac84780691fd20e9485b86cf0412019c7a7805325c6130c85e87b10f6e431486185cb0e9a1e1c48988fb108e4cbc125855904c60bcc860931d0de51e0e85b92e3217a132485887bd24964cdc85446cba17a1ef436546f58da24b0a365d0a9216e4b8c26190bd0f621edc86290c30d961d3499c8e9321360a7499a8f9306d64cec8588763120e246c48686f50dae1b4484790c1074e4c5a37ac7b721860dac85b87b1218a1b2c24592e1211e01941d382090f6243143db90c30e9a1a8c3b18909120e23ec48d88ef108e243433a824b262e1e0c37a82f321821f4439652e1a5c242da99dc04301311d8e35185a90ec54ce685492e3217a1324858924b266f068c7c948099236202299ac03f0131492e356924aa60b019498253158cba19ba925c5bf249521de4918877082d4b8e85e931525c61ef40368e9300ee3fa40ce90a8922b0eb448a5303a606491485852e3a17a4c543de92e29007122c40288031102237444e8849096e05cc97352e3a5c601a485492bda57a3fa2971d0b71d2642a497190a90916014c7f487b10f6e431486186cb0b960ea4959874d12294cce35492f6a5c701d4037908f1e9e09ac813810b25c54cc6344872ea65f0e94973532d807e0252992c6f101294c5698a8e93217a4c94995c4930daa13b425e53298422243a48bc787122e212a993c79b07a94c9698a8e93217a1ef428090b72152122c3d887b7218a430c3a6932501320a7484d5325804e010c01f90b11f261a8c1b585a9093e1fcc3b15323892212aa990cf93263f06848135305a5ce49ac1cf930521894c7633c872ea62b4c5485e531b874a092298cc53d09594c2624880492611245644d89150f0d4c0e2df85c1260642c21c3c38706fa10b298bc7b10f6e431486187d30e9a1e0a98ad2df25d549ae104926a8ce31f4c3385313821e409a956c6d5092613a49565311861a47f2987c6850d0e0092986c2f301f54b4624583ad25664b9c968889aa617006c00680d0a61314f425453078a7614b431553058bca06328ffc4930da613a48ff4307860e0b4c05382baa6071a8c86153018dee1cac1e5c78b0d250f161e283cb08594bfe26f86f2922f220448b491591ba245297ec21104bd1fce3f98892a5f73e4c0cf9026a5f3028c08e80faa4d71b3493552f78dee1c621dfc3bf04bd4bd6244802f093d4bce37b872ea5c7016c97187b10f7a021486290a910060e9c46e884925cd4bae3de90a8a5c34bac8fe524b89224b82447c81310591e2615c842c8f0b492c44746718f12)) (q (ReplayFast.packedGroup 6 0x118c0eb508d88d2075a7a5c28d00d6025a7a3c28500d64302480c69b12013c1e32f81d89e07170c4314dcf80da47723bbc06d1235154636b86f28a9719940ef41bb9b9a18aa0dcc7f11091056628c9240827f1aa4379413d80d204f4783803f008600340c4818d08d245fc30f86170cbe180c3db85c4827b3c1c006806900be05649138189013604f409f8f4d22da43047a4413f8a9e154c85d90c1213104f608181c7007e00f4021802700be04f47708f23036e3cc209ec54f0a96154485c8dcf1e0642bc7c8908d01421224910820900ba22340038809027e04f407381bb03720bd417b88d882b33c1c01e8043004e0034034805f04c606341cf922702b23d447a68ee11e964884446873123ca3d1c1428f4882b3489c02f80691e0e010c01e800d031a42cc045803f0a9e3c0c7c8810902a2054c56d8afd07e61ddc0ac522780d24772859d1dd216642e426890aea4231b6c25f4f0780be3c1c90852218a3248d2908c06923ba3cc42a79024a167132c26290b2a41f1acc25452058dde1ec43db91f38eb61a4a783d2af00d2017c783828523e53c1e034805f1e0e47ce8f9854f1e9147ce8ee9098a32f11a4862c65f22fd3c1e131806900be0a747839203065a049c19b90c522da153c07f8573232e19749028ee1036e3c8a8cbc1f519bd43168ee805f211a42e486286c501fe47cc32e9197240b050c946818d08d245fa8cbd1971e0547ce781860323e642bc28c80350d3646d491a520380d202528b6c54f0a9a3d52783c29d00d2477402f8095065a049c8b680ff240a132c26290b324063c1c2df81b71f29481602f90b909a242bc8f992038c06129c8fac65d0c7a19ba8f9cf030b7e465e0db8f90a2db4314265854f1ea143167a685532175430618790bd8dba0972491c69b2531247e37184be92371b5425f4919a3264ae212fc28304bd244e103925e920b10ec8b6449d89121272480c6c52179127e248849e91f701c486248f180ce43023e8c6d10fa123ae24892be91cf019496848dd89164aca46dc065265d235e103920291ab488490f4223840e088a10ec2070439088610382208943122425048c187ba23aa122c209048912de24584b6848f0824123488b88da465a3eac7c10fa920d644588349053222c41448159116205245ac8e7118122ae47388b49103239c455481d91ce2072402c88110091fc646e87f09137237444d48a9920222a2450c901114120464808810828324640a04869923221a2426c919109921e648f88788fd3247c3f448a5923e229243dc92310f521be491886e91a723ec48940079236001a3a7c9050e9d19d647886748c2b236c30a48d191aa185243ec8d70c2921ee468861490f3234c30a441790fa105a40bc87b082d1fa643c84168283205c0a040078fd2001a3f8c7f1000d47ae36d91bca3cb0194973439d89260e72130c21104c11a861079294843f1a8410f51df892e49428d0c65d2535462e24a920ea16f195c913509b84e648c2847c4912421409e03b91e48a73124429c4f4f89224812488c07723bd0aee10982ba84bb084412e425b8422096a288c4950a2108ee107823a8473083c11c4235841e08d211bc20f046d09661088258894f124425344ad892212b225fc493097d0d6610a83588b47125c2d14233841e08ca0ecc1b103b1077e0d881de83af06c40eb44a9892212a2252c491094917ae36f85ea851701d4145430784260c1a3d2c07126211a5e23587a4897701e448844b9892247aa255c6432341127e29a84a88497109c21183d080bf12ec85b849f00be3d3c255824b0242426a125c24b097642dc24f80650d2e423a125d0270956092c0348093007e00f425c50c5850a048404b4fe9824e024a25dcfe9092612ac12580690bc612ea861c0e900493fa627584aa84931b141048f0504910bc60358211050a0c3412e42eb85d61074178424ba18a12ac125806b1fd2018c86190b6a18b12ac125806b093e430e37184eb23a9430614c81210125236630a8417249e2362449c12125b1092e7f4908f00c2224c261908f0956018424f806d04962454860424b8e7a092a858c15b00360342449c8931fd13e4e03689158db64752449c4ab093e0f5c86284eb259e01b41258893122a098c99a8f930326409a48ac6c11e0a4ada449c4ab093e13ac03691cf211d0f5e27584930bc20f5a421c6c3108647d494c449fa16e12ac1258915093e130c26390b10086426c14c875f01323fa400a902703264b4c7c947878d664c2224fc915049642dc25588931f261e1c7f4909b05321d7c85887b50f76431424f90c291272454255803f21360a643c38fe900d2050c8f94787922a1e1c44990b6a153119c8c54915a16e092c8548915098e42c499084ab257a42a248ac787215242dc48a9320a57b010c2df922d2579209e4138417249f239c43e4787a11e493c2558f93007e01ac3c390b6a5b70d6c0b0524fa5b6423c10884ab04961cf484d90c1061e493a96dd31f21514b3e255824b0d321a6c86192bb21614a260358289077d212e440884a912f09b494448438412122c4218897049212dc1cf85c70319143e2878544a5870ed421651f3a55e17e42ff91f307ea058248ac9150956092c361826d0dd623cc48d884325123fa4034814326091e1e84d8285012604843c3449d806a02f424e49158956092c34a869b2605) (q (ReplayFast.packedGroup 6 0x3fc397846b0cf21bfc11b823905b2496a25dd163061e1b7434e93b322a212ec03c93b4a77318ac9dbc1470b454ed68b191cb0d2e03fa9d9d2b111ee027c76e84cf25314b5696a92e98052015497453b182860e240b0490f84fa243a9d7c5e309ba247a9b7d36f01094eb614793ab871608e29d4c04f264502ce245820700ae00a447a88f311ee479c91f92b111ae12dc042816901661fb29d3c5dd0bae18aa96ad2b125a94e9604f93711db94e8e9aa8084a7431a6c9cb539f8b7e423a8b1d16326fa1cf48b0539d851e4dfa9cdc6ad09e2127a9ccc04d1e05127e024849ea72f4b1c9208635272b166429288a910f94e4e0ac9144912f0a0444b5391852a1abc9c7c38904714e261b49388a71b01dc8f0538b8d4e49029b6c6d526d94dd63648029020a4dd29c4c6a504414206840913282b31a9c0ac538789e21bca381c50d0e054e161a683d2a7071b24123537da6fa4d729c0c29b26ff44cc9bec09f1dba42060d29080a6f70f541d28bc6a6f31ab48a253778d920164086937585f24dce0429253048d4dc60cf9080a6df043c840536d89ca0e729b5c12501f54da60ca9018a6cf1b543795365a6ba45829b1d36104be19dc11c823706f60b44182842d077609629b0c2d9070a08ca9afc4df09514d763de9132a6b71b8c12e5359847208dc1c2935785a210b29aac10b21014a7e94f9018a6a7027c76e929f83324202170c2e105b608dc94f86770cf20dec12f83050026096c15d83bb08590b861c282e0a6a301ac04c534f8f7a45829a6c50100820a5c957534b80c20e9495a5349917a23429a3c6b90471027e04f9110a68b0a5c020806b112d4d063578236a67b2254185822085c30b84119533b8a6a456a44bc6d70d5e0bc697e825d047242a411b409f912e437c7a39163013e3d8c1789346a65f1aec11b42f1912e437c14282f1025a139c04d42f1813e3d8c8ad889705e14c8616d8236912f027c7b1889709d613f498dd31b22a1225e9908fd12682026c96c9133112e4c847e88263053a0a448b090c90d8a4c4e84d869d23d9225e04f8f6300ba4c847e884c3268a456c09692d922664cbc8a2803926264324353826506ce088441b873101360a748b086c5112e131c123901922a20be448886db22c54c4e9908fd109864d148ad812d25b244cc0208291255e4c4a997c4c3268a456c9908fd1265e432425c853526754cbe9908fd109864d148ad812d25b244cc95d916506d6010c04f8f6300ba00dc3528265044220dc398933d22c21ab4997849f1e3d4cf699e889700d240629a3c55922a14d16261934501364c849a08fd0a68b130c9908fd1053a458426584d122a24514036933d2683049c99d5321a6424544036803f09d6026414c9133053a45849969081025a456c39f91632422178c0cd9018a643027c7b1932126824cb496c806922664d0e80c819b21014d0627e915b013e153c7b15321825a4c6e2a7915a9d2701b499542f1a1be3d1c2a99162813f027c131812100ce024c74990df05e2027c090806700160104864826922c213b427f915122b6153407d831122c53a4e04f82630242019c1868e9285e3027c13181210135027e090806726420a7414c916122660bc48a2931b013e1344263915b22a24cb47e890272627065c80c409fa6360bc48a293210522432414e916126263c7c019869d053244cc090809f0e9200fc8ad8fd1213620fc8f49241267f144c2c8531b85e2451499084c3011e027a178d3210522432414e91610d3a0bc414c9133050a437c0908067267e130c27091512636019412488f3074a4c3480c801b10854cfe0338121267b010c04a53218242019c9909145008613dc04b5321a64200fc01e8fd126774cbc78f53378e92456a997c1b721014c860908067012e130c04f5251808613e404b42f18d7a1b1417890de813f04840338093012a0a74142916121be4c4c04f86c51e3e006c98d88f511e646fc9868f4d22a2139c8ad409fa6263c7c14290df0d8a027c8ad8f4d237e23d498d409f82424c4c78f828505224324019869d21be019c04a84e722a20194928809f10864062989d3212626456a928c69b24a14c86096806701464c7c39e9162a63f0c4407d531b8522432498cc69d0dd54c4e0339312a62f4c448885313a2221cfc8b1931186224be296dc03b258e08842d292da8a931b1413782468a87150c30d8548a4431cc498691e50036488204fc6cf00ca08242458731247e4c348f284b7013e05e4003530d8d9e0194398930d048d4c2618a86dd23a5430e0a190c3251942f618a90bca60b23d48df856d24694c0e3b48692a5cf215440b52e38bfe0572970c3550b354afe8df92409ea31b44979413d827a14047a850b985e60af419e4f519ea24afc85c52d18c7e1f1a1dbc3b703194b3e0308896a57f13ac09e4fe9807a3fa295ec46109014ae61fd818aa56711c494dc66522fd4a5634d86eaa4bf18f429f525191e64a62918c8f50dd548861cf818c9ea71a643754f4d806a488209ec13d1e9204f491887771e9a017c8b687d10d521d1c7a950a78a9e017a812c6a3258d3f9e0cd901e827b48c43bb813d00be153c7f34cc1a04a2dfc0b68cc0a04b05cc0b78b649fcf3f9c812819b0f7a429a918d2311ea33d443a4805ea49f16fc99152319b9e42e602f854f0e9242e2913c6210cdd42ce2b59234a15f) (ReplayFast.packedGroup 6 0x171c0b981032442406271ec09f1dba4444059828321012426170931722c5210e10b80b305c2458c04f86db00e6472c4218f1f01464c4415582a526120c5448483bb0202198c0ed4909a6120c540c281009087458c36d82e100e6242404f8edd005a02cc1c89111108620fc9588e3d22660a0c86f805926dd38f6170807322c61b6c8e5809f1dba06742f190189087458c17091110db601cc48482c321be0b848b1807326120c4436d93b48587458404f8edd005a0e4446b82bf05861a74110916305c2037438d8e3d00b212ec42492b126dd12ee36280590a924d4c95a40b387220b8406e91630e36027c76e8e3d1e06437c02c8843219200b425d80b300e64cec04288010ffe479c398934f22224be478f915b22c21b1434e88d70a924ad411082c3057e4d4e1a38453257d456e8b182e101664d3c039911125f23c7c25d809f1dba3c0c86f80590722210c864802d2676021440091bf1fa2139426f939322b54d3e25d809f1dba458c1708f0321be01641c88843219200b499d80850ffe1cc40598fd105e615242749160a677458c17080b31fa24cec271915aa6770b840399163013e3b7408893171e3d02ce8a880b3013e3b7442190c9005a0e449a9883724720af499d810322c64d3c1705353a676040c8a8916305c23c0c86f86cf013e3b7402c83910e62091c17980fd01fe4b9623892e4a6774544059916305c23c0c86f86cf0976027c76e8843219200b402c839101ba1c6c71e808510021ffc8f38731247208848f28247266f10dc1a38453055e4afe3f4914590b60c0218bd2b111ee4a62059c0b31086432434e91610d4e13d48a240b38166458418b915b22c61b441708f0321be12ec04f8edd10864324016805907221bcc34a86ad228a15dc042856b257e200218bd1630da20b84379867923564cec3978103062e165494fc65d0fb502ce1c884bb05c2210c864869d253e01bc80c874922b64cec08185912532144c42190c90d3a458c1708f0321be1b3c25d809f1dba00b41c888f5016646fc78f92410a6a451294fd3371086432434e809f1dba00b41c882e122c64cec081929f106e48e415e934fa2220c4419e529f8206027c76e916305c23c0c86f805907221cc49868549014e4a7a99dc4bb05c20e44559812522214a7e179884322c60b8478190df0722040c986911101460cf41a0843f05dd12ee1709163013e3b742618fd122a2133c25d91609fa301cc48a44bba2c61b4425d4843a2c6027c76e91651086130c48a9151099e458436886af0de5210e8b291631086454436d89150bf2472a421cfd110864d3a7e8c09f1dba4a7c9dd8fd0a04b16a4812529f90864584025939126fd210e04f8edd2102027c76e884307124dc47e84843a6a6406442193a51fa1210e8b2809f1dba458c1708f0321be01641c8804b028608e434a8842a2cb027c76e82e100de4a7a85ed1bf00b20824017869b0fda4b1c920850b0c6a158443ec7f910f90e46170916304c63c0c1c890de9e0701c485e4391813e3b74135826f26c90b8604f8edd05c2437c9aa839104ce3c0c02590c89ec71b143754391a2ca027c76e8f6300aa0e448a2802f26d2021495888f726764df494a9160a6774dfc17090df0d8a4d3a8b2c391228a027c76e84c922a213548b088ef253d0e469aa82e121be027c76e8f6300aa38f402683911e3e3c0c92585bf22c24594864802d26364de404284c309ae4cec847531b8d3a00b4362805510021ffc8f3873111ae08842a492b5068e10dc17a82f7249f21dc42782cca2cb4d5402685bf07223c7c7b186bb076a493c29a931a9e074d5417090df013e3b74133826b04de4324899939122c10e469de916126aa01341c88f0322ca1a6417090df0d8a027c76e826f1ec601548b185bf264619dc33c86bb21924efc4229267a4ce091a9dfc09f1dba00a48f393b384420d6c0af439185c2437c04f8edd277a45843628f6304de130c97487ff0e62015495a92b111ee0e449d99132a6631a0c998439185c2437c362809f1dba09bc9aa804d074a406437581430d3a1a6486491650722170a9d9c2e121be027c76e8f63277a4584362826f25d2444495888f727654ef692593548a77012429d84a8a6ab027c76e8fd126aa4eee0d19132a6ab4d547e85369a6f23d8a9aac09f1dba3d8c9aa87bd22c2444417090df0d8a027c76e826f00563d8c02a9369010a4ac447b9295228a4ece37586950d3a1a648649165009e4eb29d4c6bb27514e8e2f191caa6d3027c76e916309ae133c8ad91510db624449b45379813e4d5476e535d80964e4296dc6a725b54d66331917ea6871d541ac45c38b86058a178c6bb009e0bc296ec075077a4bf292dc049094d493e26e924e85c30b8488845e98bd2472a1dac6bb009e12b2170c3b505c11bd637f82ba876b458c18786dd263a458c18786dd04c60974004825b013e3b7471d86f522c209dc13a913321920eec1da93588deb098c04f8edd22c638ec3de913304e2432411b823905b20b441a6842d08d603fa170d16305c2458496e807526864d7225dc09f1dba130c26493790de50b868b186dd1ec6027c76e84bb05c2130c26786f522a10b8604f8edd00aa4ba478f82e1219200b49d142e1a2c60c3c36e809f1dba38ec13d804704ba0b8403a9133033a406225dd163061e1b7471d84bb219209ec12e825b0012)))) (q (q (ReplayFast.packedGroup 6 0x47846f844a18a3e06c459b869f02be169425088950616087c0418267184a376c8e88d9502de17c46165469807e519e6bf81b71b51518ea318d3aa8cb2b0405d8c24a8c700fca30cd8b28bf06dc6dd545d8362516e2d88dbaa8b3138c48a545787ea4bf2a2ac4c309ae3f4470e5451a4821e140424c2b8b5230aa6e5cdcb009e010c6954dcb9a6601046e5544f820603e2a26c3bd2555294e6e584c91b99276e36b825c8bc317841e94957883e10ac1768629036618740da81b11bee35444ab8dc7058a276c2a2854709220094108868712e2376c5298263289e087c6f888370d9e0194398824705e604049c3c0e51acd294e1088ddb0d0e19fc4d28269270e37d24edcdc7058a06cc0da94510a36147c6f98def09220094108867f1bb612a427984f11a5e0a9413389a492af35446fb841f08560bb431481b30c3a06d410791f128a600942a38def04c6124c28f869f006a37c44ed80b912ae515452992410122225469788052899515626384c91bea0a5c6975453836606d411b820f0cfa0092a28c1b3036a27644ed8024a89f475427084df0549513602d8084a89705bc0e65449855e1f04166924f109e248442c83ab8faa0eac17e522f8c82111491742f18dc601e41785447871608d2a22c0c1038544ce2b486310182070c8999438a88721c444354418dfa18aaa1fc21304220c62a1ec63326c950ee0bf81830049094612882a4a87318c49c0476d8eda1de4349543780fe0462a1ac4690cc606140ed54338c8e192c67954318c6607eca15542f8aba50b63fc88ca91d311a40c081d6859f205447442cb859e102c165542b887602e40e1542983f6509e0f38aa0a27307ec4a44ecfa2723b3c2649146a84b13142698eb4a84717dc66e542188664f72a0fc6b90475507620a8376a83711bc190c7930cc21f6a18ec32108460c72a0cc59910f5505e12683d4a82b1974a09c46f0fb9504631f9314a81f1f8c662540d8e4a0c02a05c63f0f99460e39291830fa95026370825aa80f1c14a0253bf888218fc9df87caa80b11043e651798cb211743bf9178a80701c412c5401855e1c2406082cca7ff0abc11f82fca7fb0abc0728300a7f717ac48f83d0a7f33c340db8fa8a7ef119424053f588c20cbc23e53f388ca4fc62208480a7df1ad411b51438602450c2b052c98d064b229f6c7570b4547461de807523a14fa621e8480a2f305ec3ea917903a54f965be8300a6e30ffc240536f80ea0962732c437068e0f7c10c837127ca0b3a5c0c6b5046916c60f085b096ff1e543ed4b7d9066218246ac219059210541b945b18b622cd421d88d4954708d435c86b50f9d2626195848291ab2df40fa8b6f0882190c3e5898911aa2e0a4c4c46527d5235646a87e1170123565be81f516de110424386430f961c442d88b35131a262446a8b8315462d1c9b882af0e4a4de42fb877316ca2dfc5ab892d8ca224b2551cb6f08824dbc2308483065611043e585f716422a8c2208b3526f21dcc5ab82350316026c10c8cc100fe39925bec1f516de11044c6898916f62df449281f71702235431f8b830f964de42fb8b6516fe19443bf93e908c24fae3dd8480a7d32d1c9b887250fa94f9e320844126214f7615782cc96fb2df431f93dc96fb16c459a81f516de204c22080c10c7207140a8815316ae48bc5be53e590d2214a9c0c5070a4916c62d8847327014f8e11e877d07a94f863f886748b6307842d893dd83ee2e022d8c1e127ba2e0c5b7843f0c7e4bfc3e68b4726e21c8438b8b7b0c7218fc3e5875d0f821dcc9bc85f70ee22d5c5b28b7f16fa10e432885990efe055c3ea8925102622ec43c81c50a2a16c29efc58b21bd4f760f08b6f087e4d4c19a81f315454f6e19a8482a7b30fdc23e53c38c7e111c32e846b0f9a1f6c3ee870d2785031606480c4a7af1d749e740c5818a00929eac6210a894f4e2a093d18d664c8a9e7c447279b18fc3e553cb8bfa336a9e4c5070a414f1e438882ea78b1b7412d53c38db212129e0c82911854efe232865d09021ebc3ed53bd844a0e5297fc43f064e4bfa9ddc23f07614ed62838560a74b0ebc0e4830290e7217c439539da3b215829c9c45f27230fe423e538183ea07845b74817868e08fc40b937f90be0bf2496c7c10efe0d1c496537988be4de29bec45f08824de61fc8480a6e3116c22e8b46a6df45c45b7930988824c228b8c46d22e14da636f91bca6cb05440e05355884e0ba29a9c46509054d3e3068524a6770ffc04e53178ee61f2a988c7710f9524b649687d4a6130cbc97fc46109054be62db862aa4f70d8c43b51cb886e18d4060918182ae07128b8c0f12189459629291330389458e19b927aa2c303c418f515ba3561b2a8a8c6d704b5450e3fe88b6a26722a441248cd919a24aa888c6b90469437e288862a9033204c40c43f188be0fc48b850c9809608ca840c3f90139406612683189e3f1abc11a4f0380ee477276ec811106138f63578041046d1dde276877692131ab497f48438d561ab48a140b3a222027e04f938101651fd6037918089771b3c1234391a56223dc7a942e18b821fd204fc09f219244449ce80b2813f459404f42c38d3a00b440087ff23ce1cc446b82210a9210dc15784ba813f027c76e91611086454426786c300b600b41c882e112123c7c71e90df058620dc41f8731247e4ac48f284b7010a) (ReplayFast.packedGroup 6 0x24080548b836a06c40388100a85306c4a4581b12851524e0f08aaaa92337d42678df09ad735dc6b5548f836606d40d885b1011a00940d881f503c2260a9adc07926b5523642a88889aef154c2a78e209adf375413a8e329ad718a4311861d0c4e35bc6bb854d1ad551d66b994751c49522e0fe81e515554b4e0d992d2a70f1eec3e54ab1a70e2ac2a44cd9d290f067470354859a6a132c60291e11a6d520e36d92f2a903145443d547f980a34e2a3ec1c91a51519e37b86dd084a10a4354946724aa1e3c1e9547b9b5200046a8810f020e34bc0338d66a85350a457b54798cfa19fc01251d19baa15646b244f38d66010c27991d0a8ef00fc27e80989b1306dc6c44e0d8996134470654758a9e3872a29c04128a551ce36b813ea8e306c40f0896c958306cc0da84910086009255ac4c51c252abe57d80c11581023e047808d156a0304557546f83c22672a36c20f0082009241cc1b3036a473c8f893b2843b20e410e546b8ed21d6aa33c21128cd51a63de8d30a8cf1aa421486270dee1a4c3dc87b30eb5515e3b487ca871306cc025838902b5255e2778956a89f38042648dfea76700a40178d54a75730840f38b32a61f36bc2648db0a52b16248d94f1f883e10a478f945300960e5a140c41f08521b5c1408f1f28a64bf43b9804b07ea0e5a399c733048d473e01680291a9938fe26184c9122a38726fdc41f0c3a30ae3d687ca980b34d42638d3297374ac447b9294921f1acc48749bf89de14cc4abc5bd094924463ed872a921f14cc97b4907920e1b7436c8de8920f38fc3708de48be3016c25b44a18366012c0ae438d8dee4952031c2691b8d014635991d08003146c6fa8d5103620e3400080511be21b0c2508d2f008601046f78dc7098e09cc13482511bd6376c6f992891e9a51346fe888d1b2a48fc03185cb096d128613a827704de371c6f58ddb009635fc0d8944d0be10146000838d0a3637d42508d2f04ea01446e3804b1afd1286000838d0a3637d402084eb1b8e09a48e78dda80a309d413b826f1b8e37ac6ed890f0be1000628d8df5071a01446a880030856107c00094691a5e135426b84cf1bde37cc6f8804f009a14cc1738d7f17360e46340871880af06cc0d885e30311000628d8df5071a1b040138d510002010c020803f04a237bc6e38d7f1be63d3444a830b02a20882000c51b1bea0e3436080271aa234bc00084a100ae0e446f544a189420212360c69b0d3a37bc0278dc687230e443da8dfc87234ac447b86c10dd505ae11682e680af4ac447b880123ce46fc02b8def0d363d346f986eb0d7e1b0c6fc94591be1015e027804d1b8e426c6bf4001836606c402d805900ae37c46ed8d950dc64ebc48885e303220f346f78df31bfa14640004051871a009c28d8df51aa2000c215841f03621a5433b86b30d6a1ac46f782e71b8e37ec0b583911a5e014426a89070b4a4b1c44a880506164e246f584a1010a016402b8956920f37d469784d51b8e241c41f93b2920f4ac48f48159248237cc05d808500b6015c6f889111b290e466fd8dc71bde107c30e84290c4e00fc6bf85c5073616a41b78bbd180a022c05c8ade82d7371c1038def091237ec013841f0c3a10a431381b104c609cc13a82691bd634bc6ed803f25124b746bf85c5073637f46ca85a906de1d3409d8c0516b61d8c05a816b000e241a1c6c1b3036a0e34012867d036a06cc1c68025092637c4615851b1bea000c8f08def098e0944697805b0d36354401a861d0c4e0e442d292c7112a2014987826304ee09d44df8deb1b8e4eac2e2530f836a06c49748085289e359a4dfc26304ee09d46f5938f1b8d0e46615851b1bea000c8f08def036a06cc1c68025092637c426382511a5e2e746a8930f1bf60e44131827704ea09bc6f58dc71bb6515c11c4391892637c426382511a5e016c36180351b52043c1c88084871b000c61591e11bde2e7428d8df51aa210ac20f820f05ce26fc26184c71be251641ce8df9071a359a4dfcdf5041e371c1088ddb04d2094415289b9134a02e406089350b1226fa987cdf523c237bc0d984931be2131c3dd8deb04a234bc0d1815d1afd09460d884fd04a1478635984ef23a314cc2544c2b9be6146c3a48df4984b26640f28a46973b06cc0da930e966f359c2ac8df8907720ec6f849579b2a47446ed483b9be6153c6b3451b883e18743db87ca871b15648ea8df084a316c46d4400392ae0e346f7804f0086371c697800304ea09c46fa814f8f7a37aa001c41f08560bb44ab8df71aa20e346f7804f1b8e0b140268d7f008634bc013821f107620fc40392b1166e37d40a78df30a36044426b80c3000602120a7cdf51b8e087c41f92b1040e34bc2778251173637c4245805b099e02140a780b10fe12e6e48885f084a337d46978251099e37c4a2c87371bf109466e382c51a5e06cc0d88b9b032a09440c38d94966f107c30e87b70f9d17c60ca8d94871b35446fb8957071a0b146e3804b28cd12860878da8871b187431484990a8e35446fb851f12ae107c21582ed071a01040258d2f1afe12840d18dea894312846bf838b02a2300a250cd7f093218743138dfb0b8a30aa1c6c61d0c5212642a38d511bee255c013841f08560bb46e394691a5e01442f884a1071a1f3a2f8cd2f1b8e147c34f8deb04e2087c5ce883f055647a492084c30992)) (q (ReplayFast.packedGroup 6 0x357c05b8e310856109406e810512a6133c70f89151c6e0c8c17c893a8b8701346c584e128be357a001c4e10006357c05b8e31011e389c0d8812d1a7636ec2d884cf09aa387c70a949d009a170a270c0b71c62023c713842b0366107c0da81b109c204a40958d3b1b7616c426a8e1523e2012429a92a689c302dc718808f1c4e06c40ba8e1509c200f469d84d528b5138605b8e31011e389c2708e1f122a38dc35f849302ea385434d81b3036a2e74068924d004a0e7415e8de3041e35d46e9805d05f200ec134873289c302dc71881b109c2516a0bac04902e913860478e27099e131c69d8e15007a05d629a9270816f023c71381b123c605d470f8d3b09c2023c71391e31c3e06c46dd85b1011e389c00189551a7602dc591c12d013525562648e150ce7492c3de86728d9b043c6dd46739b16068c703453f8f5a38ea270d39b1c2a1324a2d41758c52187405b8175000604b492885470b2105d6094803d012d02de215841f036a0a5c14e800105d204a401e80d0811f02dc6ba86cd0a7e023c6af804902ea1384036949c82eb023c6af853f0092124405b8d7502ea374c68d8d3b005a043402a8955242249346f186731c0e2c8c04288010ffe4c6c8f387311c624e249358e390f5638ea339cd3b0ce6135c3de8e308ce714fc248808f1abe01244aa924d1bc634ec9088673016e35d402a810d02ea374c0168d1b010a4ddc98d8e371c621b6c14d890892ab02dc4aa4673816e05d40478d5f0ace10ac20f82e9026e19ca926c1b3036a084403c80248a7f02dc6ba86cd02ea374c70a86a70076159c30e86290a7e02dc6ba808f1abe06d49268103265e34ec2698055242202148f98801057a46fc8f380d9258e088402281571b154cbe215841f036a00f409392a785d20362908c1752422374a926c5670c3a18a429f8e15016e35d40ba8dd3011e357c3399271057a00f469d810d09a601548f9921184ce09d46f192a71c6147ce353803b249a48e205bc1751ba6023c6af85670c5218740da81b11bee047433982bd016e01cc8f980f71c2a14fc1798311061a00ec35392711c6e378c01e86c91a76099c02c87338e6648e205bcdf7011e357c08e81b1016e0c4407e40b7816e387a8f9c08f1abe01242b38df7023a19cc0da81b100e603dc5ce8311064a38dc484873f1c6119ce314861d036a035c06880490a7d05d60478d5f0ace18a40d9861d036a011c0ba91f123e505d63398e1f242205d2976c047036a0b6c09380d0a423023c6af8047036a37dc08e82db01a147ce29f91ff01b119ce03b806d1a76023c6af856723e619cc8ffc2db1bed47ce6ce819d1c0e0a3c6fb4b239a76135c269949f1c6238546ce89c1a49606546c549558d9a35d2339c0470c5218740da80d9265e14fa14ac1c91b7505d62a78d74816f153471b408f815e023c6ba8175016e25546f1417582ea19cc69d85670c52187405785450986134c25c8e14816f19cc69d823d016e09aca4b8e0702ea4d74a3040b782ea083c3398d3b0222023c6ba85670c5218740578545036606d48f98e31016e000c8f882931c2a14644e080250096518205bc02900b202143ff923f0e62200410486290c3a02bc2a281b100e601bc70f8d9d2912122c36791e5096e0a540bd8179164602dc3f651f38ce634ec088802900b2021440091bf02ea159c314861d015e15147a68e15097217fc1da41758ce634ec0148111011e346c6e981751c62135c13a91f31bc6016439f82c3010947ce0478d75015e2556038800312170c34a4541759ba6242c70a89550d5a12443398d3b0ace18a430e80af0a8a188c2148627098613340ba84a91e9e387c8b38009001e1b548ff85bd23e525560d884f528b5242e3398d3b005204440478d7509a605646fb88950f4a20146f180591087099c0424673811e35d405781b50362019c4858002813f06cc0da946c811f159c314861d015e15140d981b50142042404f8d3b0ce6378c2a9854f1c6e387c24986db00da210c8ea8e1509da00d428c8e311e9a224440380c3057a023c012820f12aa374c048826928e236ea047c0412936023a421c06d00862b04270867f095119ce04f8d3b015e01ac0018f470ce5170e0db8d8a813f02bc04f85c3000201e436645c38ce64844703809f005202bc0d981751086098c13d828725d2374c71888010d3a46fc8f3822102b24e2484d835b1c2a38e46c5804d0b854a9e36b807925d9484604f92110ce5494e03a83bd04b148461418843861e4d6c366c54f1c3d027e6f1809f04d6525c3de8e068ce7154c71b409f815e154c71b817525d2494c04f41758ace18a430e85450986133426b84d31c3e38c470a86ad26be3d3c00485f32421027e050810900aa378c2a98e372746367410480290ace18a430e80af0a8a109421492e910021ffc95891bf23ce05d447b854f1c3e37dc36d94a1256a4a9c33986cd1c621fb404f813b0f66362c70383cf1086374c14989091792146470a48438ace18a430e80af0a8a05649c48e15108601349af54a18ace18a430e80af0a8a0e9412183ad1c0e027c3d98e311e9a3854a5093191ba5528626e84b8a93f133426b8e1f11de38c29d1c5531c6e153c70f80770db64e8a0bac20910121cc4123824501ce19cc0ba8006a93b2e748ea549b84d2374aa4cc65903a1525e6f1826f1c6151562669454a92b) (q (ReplayFast.packedGroup 6 0x7cc6ba9428826b13f428085f5027a35ac1398e24820f018c6af867304c606c40838f471c1204d436685b109d63804497854d1c0524be0d881350d9a16c449d84eb1c023d1c704812d125e0d02366c06b04222b0421284290d9a4ca42f0d1c90bc6178249dc4eb011a3d1c7048e01127624be186892e927701ac7a38e09036a06c407b892f8ab235a2046c06b083e4fd40468b9d04b904d67a386a90dae1e943798d6909fe13b46bb8e02820f19cc0da81b1020e35a403389c101f1041e339826300c624746c58e051bba357c21581b3084a06d406e813500d224bc6dd82df1aa6041c6e983231c120be449f893b036e009401f8d809ba71aa46e94dbb883e109454fc481068524be0968e031b7624bc54f4dbb825a380c1948f51153d04d6339826300c624746c58e050d5204d40968dbb1ba714043e84dbb9c062a7e2a98e08925f049c09686a90fa24ccc27c923a826b357c3398d97039210a421283cf01ba018c0da8135020e354c01e82df01a104d6031867304c624746c58e050d523774215842503622a7c4978933047e0eb454d8e0b06461b4c98040639ba601b403380630ce604d44aacd691c02156470440638dee018c6af84250362374c033842b00d60c6439786d112aa13f42d849559ba6018c279806d0ce604d4366ce051c02131c6ff41359ba601ac4aa8d5f033636ea031c4251ba6019c215806b063201b400482630d9a026c09a8de300c637cc7a88d6a9bc71ad417282368d9b357c2128673083e11f46e981f301121b326e9cd5f084a19cc20f847d04c6000401e80990126130c3008d759aea523a4aacd5f084a19cc20f847d04c606cc0da8069000200f44aa8dd300c608440128069036606c40c480990bea35d66ba81ed03d6292a6e9c069000200f41318501013135d60d8898703fa26726afcd7504c6357c36b8501027d357e6d386731b5a098c1328d5e9b77098c6c982651b2a24746c84d9d9ba209946f04d8b9b1609cc1368dc49b1737241348ddc9aeb19cc1318dad1b7209cc6afcda5123a36a269dc53724e1346e0d8896103c6266255ad1b31383046c090800092ab0b94a294953956a387248ec041011d242635493668d9b1804a1446738f7617c620f861d0f95170e0d981b528f114fe20f861d0e321ac43e540639bea018c6ed43178db21cba0bac00100ce01b441d409f89fa026a047c2dd27dd000e0478e270006170c29f8e1f00b6027c70a81751ba600ec00184c3011e389c27d8e3104ea0c5c04281f31b750c5e0ba8dd30006023c71384fb1c6209d429f8e1f013e385435384c3062d14fe001808f09c6389a24cc125236505d6001808f1c4e12640ba804b1b16010469d8027013e385400184c300b624248128e390ce61ffc91f85f111ba14fa2f8c1750006023c71384fb1c62130c0208d3b0d8619cc3ff923f0be2171c00481b303621b32339c003011e389c27d8e310ce605d40208d3b00b6012c6c58027098606c4042949704ee0654703944d1b392426001808f1c4e13ec71886c302ea010469d804b1b16002426181b30362223491f85f10b8e0654366c1891b3919ce0ba80411a7600240238d5f020604144a941758006023c713817509f638c20bac003011e389c0ba85c389fa34ea0bac003011e389c0ba849989c6387a0bac6e702ea098ca4b82771bee381c1c48d8b093238dc2ac890b1ae9138635c93ac8933430403a81951b3905d6361809f1c2a1a6c00184c302ea4b54361808f1c4e35d424c81251bed126602d809f1c2a00bc00184c309321ffc36680848933016c0d88731236603f403882f3048e378a0bac05b013e385401780030986023c71381b50362357c0ba8d75023e034c94a851300e2490407e8de3111a0a56179849882eb357c04f8e150006130c0478d1b036a05d408191ff01a105d602d802f010a20043ff85570aaa46fc91f93970be1027e001808f09de389a001c003013e3854a2e81751aea01cc033806f1c3e34ec6ce84cf138238c20bad45d013e385400181751b3a01a403b8d3b1c3e133c3398e3082eb0a546dd808f1c4e027c70a81751abe06dc6c5800300124b4a14ac003052a021c69d81991b750a560478e27052a34ec04d812d1bed0a5604f8e15011e389c14a8103020a05d46af429589c2059c00180dd00fa01ec04f8e15052a525c36a8908852b06c42e18295152d170e6fb809f1c2a023c713841f0c3a04ac6dd8d5f036e362c9cc87ce89c3517404f8e15000601e40358e1f1a76133c71886ad0dae1bcc1438df689331cc4123409f8362516c001809f1a7613542648e311c3e01dc6ce87bd290d02de35782930de5027e24c80030012023c71386290856107c30e806700d601b40348d751c3e131c718809f052e4d0405b854705da04b42c840b7a5da37da04fcd9d011e389c6dd81c91bc610ac20f8425085206d40d88dd3013e357c094891d01a2381c1e782e904ca0e9414e8b1c813f36ec0d9841f085206dc6c5815d02b617043de8394800702dc71884e11abe170c70a800328ba1354a314003800646cc2e18e15000613846af80b71c6210ac0d9841f036a517426384d51c3e34ec2498915004a027c1778d750422378c21584251c6e0c8c17c893b0e6702e44e745c38e6634ec00185c301291cce001873312a746cc6ba4733836a06cc24885c3004a08446f1800309c2) (ReplayFast.packedGroup 6 0x26c40034253a8f600040298063010a1ffc91f86c3096e122c4048801040e359c6a88d9501421fb40bb80e682670004099807d054a094c0a7838925e6000a099c14f02660e2659b8df0826701f40a78133239e4964000805328f6018c00186f7121e52446fa8def010a1a6c40091bf24821cbc289867725ed04cea3d8063036204cc5588a96829f0e240008079029e1094039842b063200240318003290601442f88dda80a3136c02845f19bf2473c000805328f617c442492b1010a18a66fa84d51bdd17c6364824705f2359a0a7c425000201cc21580790632014c03180030712520c0a78df91bde376c6b38df51aa213549ba414f89b6053a2f0d2e91abd0e266fa87491be5053e29984b8811b1b6c3974063800602340a7806304c618a41c480010d6a00242f08239071617c2314cdf504ea371a031c0631a5d17866fa82771bd50efe1fa818a829f053c0318d2f0dae1ef46ed826b1bd5053e0a782630712000400486a904721ef420f84290f6e0e5c09f85ff09410e260238de2829f018c6978dc704e2053a140c6d721820c3c00c807528ce096a0ddc5531a6d04d638f8cd4821f012c047408d811a000a083c2df0a6e035a046c06304c6107c2148389011a1ad404782dd009608d41cb87b7021e242c083410f923a34e4696826d1a61041e09a808d04c6023c004838900c6430408383bf0376043c70182771c4906ee70482771c65043e2a98d7304ee35a2083c2dd050102361c4813500c6098c2f0890b011a34dc6918d31020e34e4a3984e90a9e34d2046c13504c6018c1c485e1121602340878d691c0651cc274854f1c01023609a826300c60e242f0890b0c52188c30e862704e2023402f947309d206ec6b5916c8bc317846958d2d04ca34c21c4c13500c61b343de83888d9b098c54f438984c60e2448587d121820efc6b78d750aa61b323e8c38900f21f4469b8d350a9e348a3e8cd751582153c366c05f04ea3892339c10102610efe69b8d230aa634f21c4cd53138234e209ac38909f61f4409a8063011a19cc0874135826a0e242c484e309f61f440928263083e187435a82dd25ee294c4aa82770d990e266bb87d1026a04ac13183890d6a023c16e804b077e1ef43db8f1e877f098c11a835b036a06cc8f88839125e36bc6dc8d7b04de09dc26a8da71b5a0efca238dc11b7e1d3481287638fe61d8a497c1b10b621ba46c48d5c871335dc3e88135024a098c4978d53071243046b7893b1ae64b042ac8ac0925f1f44131892e9aef1f441318009011e47846bb8d81125f1ef44974d818362354c1c480790b622b0426484cf1c2535de3e8813504c60024047812509f6138c6a98ac11ad635bc2ac8d759ae609d46b24d6b8dba0c3c9794d5f9a9606646a44ac19c3a09d46e647d1826a04940318d230a3634e456084e30b1234d46af8d2b04d234b46b5830f0fa135ae0318d350ab234f436e92f29abf018c35a82dd25ee1f42560c0630a3634e4694893b83621ba42d8413580c604d4694813504c624ec35a808f05ba012c11a834307fe107c21483970f6e36b413b8db8923b2474560493b826a098c1c487bd09f624bea3985e18bc209c41358dc48bc337741338dc88713369413a8db8826b098c2f084fb0712357c09a800900ea023c497827503323642497c1991b3504d66af83890bc2138c27d8263125e430449d813504ea1b32087ce0504ea3722046c2770119042e085810f1a85357e1c485e109f6098c6a9893b85ba0d0c54f893a9aa7354c6f082671ba1354e13782751b892b06702826f1bb92a7e16e86b5083e1874529d4470f950e262f084fb00c6098c69c8a531a5a09b41348d311a56023c1c480471a4a06dc6904a538bc2018c13181b314a6002469d8d21036e4b8c6924a5389c634d449790c112a7348c3e8c5591a7917862f087d112a5270669682691a55254e0d885b104c6242403186e91a711f462f091ef036216c437481b10b62098c484842b084a384c9608de104ce374404782dd00120cf471f91b3064517860d885b100c61f444a989c123de1784a2782750f7a38742648e12938306c42d887d100c634c43de91ef28fd254e03182630d6a023c16e804f046a0d0c4a9946928fd254e1ff944e8fa3098c20f842507b61f4416e8a9e923b09dc1358de08fa3018c083851b011917865298d2a820f09cc13b8d2a811b34e41388dd080c7098c0d88d5f00c62474083808d0b621f44108806b158251cc2f086e312a517861318063123a19cc3e8806b011a357c0d885b128e60844560810725fa17844a9cb2312a609cc706805e92a7254c71245e180d6109421485e08fa3357c046810704c6018c48e86730c4610946c58d9d0d521f4409f86d30fbe27046f28de91b8a107c21284290f6e12041ca8de708ea1f4c1b48c9893831094311826300c6247408386731b163674354808d0fa204fc36987df08520f446af841f04ca37546ec83a7090211d43e98cbc811b041c1318063123a19cc0468d8b0a023672046c4eb00c6041c131891d1abe19cc046493b883e1094240492f836a06c418680f68d9b35cc70e85591c6504d631486230c3a189c8e881ba811b3d1c035821104c613f44858135011a24bc0f986cc925f13f428085f5027a09cca3a46cd836606d43668025007e06846b58d868d9b06c449981e712c904d603584c3026a))))) (q (q (q (ReplayFast.packedGroup 6 0xa941c484db02ed0e260738d391a661a6c152814f0986039c69c802b00c6000ca4182f3061e0c446968d230d8a01747828246854b053c26180030dee039c69c802b00c634d46b592f31a5a0c441528d230a9e20dc4468d370502243c29f830b9a66144c29b8133006a3482140c0e71a7200ac0318003057a0b7c16e8d211a5600cc46b4251857a235a0a7c0030dee053c395879326d1053e00182510d66053a128cd3500061bdc0738d390056018c6998c050d364a6447982a51ad634b20a7c00301ce34e40a781bb8a6605de3a48d36829f107c30e93110949039e073841f0c3a053a073c0e70da204d600186f70c46109448840e78f6206ec69e81771a5a039c69a802b0c4610942148627036a06c46a087df0a9a34dc09280f900de349c1ec85ed075a172c09a41bb9a7a039c69a85591a4505de0738d35000600ac143890b0502254a0a7c7ab0f95039e001802b01ce0a1c48594730502348c27281bb1a79039e001842b084a053c9b684e502ee039c19141778056000c0a784e512120a6c6988d2d26da348c02e8063290634f436482f9048e211c469817700ee17ac8fc8d410b8e0e9c33841779a5a053c9b68d230006520c69e82f900561394484829b1a62109421481b11a4e0f3c1d28175a8fa2d0a073c6d50d521bdc073872a829f1b5400186a91a6e053c69185531a7a1bdc39584e901cd053e03992ee81cf1b548ea814f02ed01ee353807a81131a9c01d830a80570e24015806d09d6039ca4e402b805634bc0ba8089000606c412884b700021e1c28d85b11b6236d42a78ab51ac5146e7068e1b098e384225bc25100ce20ea128c175000613cc6f88def098e09420bac51b1be902261c484f709fa0224073c009007a0002044c0e702ea022425b800082eb000c0da817505ca0342073c175098612dc073407b807601ea073cdc71bde00ec07344b7823620ea1c4c02b1a5d0c2e812836f26790a9636780650e62499a14ac03b0d4e48e2129c1b3036a26a44d5802482ef0064932414f8c46109491140e780c6000c0da80d301a2144c15e82e51b8e1a9c03dd241237248e2015c51b000600ac03d84c30f0e18a203dcdf500f600ac0228d7f033e36a203dc02b00f6094c0a780e70926493403182a50529053e00181b5020603440a791b902ed0a5614a8084854b000c40091bf02ed0a5602c8dda84a7039c249924d00f600ac03e8063000606cc0da80d924e20af41728103054a094c46b883f256202140298059004a51c46d34253800606d406c82e51b8d01ee015807b0005039e0158063000606d46f8805b01ce01ec0428801256246fc8f388f7029e05dc06c86c1253105de28985370a7a37cc91a8dee829f018c00182bd05ca235c6e3407b836a01ea073c05b000606d408180e7004e00bc069853d1bdd039e0818063000606d407380d31a760344289853d1be60af41728def246a371c44a830b11ad039e08186c31a3202bc0318049008e1b046f78dc701ce035c15e88d7106e20fc91f91e9096e4904283864f0ada4e82073c0030a6e15dc6f9407b804e00bc0168def1b8e14f417280d88057000403d80711bb601ec015814f292237d407380291aa1039e000805328f6018c04287ff0e621524391800100a6018c362947b010a1ffc39892b5247e2004215842500e20c6c03780dd001201f400181b11c42367c68e848b096e193c2e4817901fa04e42b391e1217a385a015c14f292201ec00186f7000201bc038814f00a651ec03180e70056355c6ef8d99005202143ff87310a924adc17983171c4500ae031947b0002014c0a7807b00e201bc00186f70056039c0048d5100061bdc06e80630052021440087ff25621cc491f88f702ee364c2a482f3062e368c486926b1b421eec6cb41778d8612dc327848b0ace000c37b871b00c623742e48ddb0a9247941798179062e347c85e91e11c31039e70e8d5d1bc2366c01486cf11ce021471a87ff052a0c5a015c0030dee000403d806f00e2053c031817704a600ac70e8de11b36239c18b8e348057053c03d81770002014c004947b00c6039c42492b1010a4ecc014802b25a63512073c063029e01ec0bb825300061bdc000806f00e20c5c0738ddf1b324adc71140e7800201ec037807100a651ec03180e7005202143ff923f1b2a23746fe4253800201bc038805305e60e2470e8ddf04a615221c4c00100a651ec1c48d5d1bc200a436793728713000402982530a92376a129c00100a651ec42492b1010a00a46af4177a8aa38942678e1a81cf35746a48d4f1ac2133c473407b829e37c4073814f0002014c004947b00c637d4267807b00ea05dc01480850ffe4ac491f88f71ace000403a854f0ab2365402980030d6a005c46e8253071208f44838063000638447148e2f0dee23ac4868e2c871308f448380090032000c8f08e171c321bdc395878b24a9094e031892282ef1b0c26780630006345c6a185e110021ffc8df923f096e15542ab854f1ab247849d993a11aa901ee0008009000601ec9d980291a86153c8f08d5880f7133c361800100a651ec03180850ffe48fc25b85c70e6201f403d81b11bb647941cf818a82671a6c92040e7829e00042158425292237c409982f30632095403a824f1bea122ca3d800100a6018c8e780850ffe202491f86c3096e094c6b28d4d1b220284073817702f6) (ReplayFast.packedGroup 6 0x34a703c14d073534f62378d3c9c0b1e549724e0398e208fc6644e0187de27226ffc16703bd37f632c92289bf3002412c4df78c461f6a6f9c03f072537c61f783e5179d350e23786650706076c8bf818d0622350a6f7c34f02860e4a6f5c34f072937a633280db25ca076c8bf871b0efa059c06e91849bcf1c849f24de5888a4c5a6f1d2df0379378620584768f471e8c4124d3d8e521c9c69e4ddf8f2a4a943e54ddd8e0a0b326ecc5771bb1376e2bf8d0a9bb32a7c0708d8a9bab1cec08a4dd38ce25234a104dd180c6352c05d8be09b9b464c2424dcb911e2a7a4d4c4351a1e26a46e34dc98b2615dc8294dc7a5be0f2a6e2cc150c52333a6d0c6430c8236826dfc33f207936ee05d916a9b6b15dc08a4da781c23b7a211c42305dd35866b084769b4710d423b4da1886a348c1e58629185d367e21a83ca9b3b2ecc06f8b289b3709341e849bf967a195c4df4d998aee410a6cbc61727a91dd615a842c845f110c11787750729349632c8d249b2b019c04b4d9388e2364606e929a9b17466c4184d898ff6215a6c3c0fd1e69360622c81d09aff06cc1a791889aa703d46a94d7790aa20926bac3cb18e135ce03a825c9adf195c91449bf937e2cf26b4c01f01f1359e226844f169d3596a1d81da9ac3220c6afd17b216d35763918b4e9ab319dc98e44a1872e0e54250842c9aaf15dc08b4d55884e10741ca4d5381e600926a8c1db232a0632669ccd302de2db26a7c0e1167920ee1a8875a8ec71d8c41d4d4d872a0e5c02582369a9327844f286929a8b0d443b5920a9a871e4c9034d41869e009269fc26500f534f62219189234e0d443494d3ba16e11649f247a3915227023cfc7a30f3d34e6838805f04d240d269bc44f08962db269ac047268134b62268d2c937f113c4df4d3380e24bf2698c23f205d34be7988f3f04ea09a47238b371e6534b62258c549a5711bc8e64d2786a210b268fcc051a3d349606f81d09a470f2c6834d21976642dc5944d1f81fa3cd468ec0e301c22d3a68cc3cb17c1345e0ed917f00de03ea67fd17d08ed31a6221837b26ad3016332847125ca076c8bf879300de49225cec01b03192d0e73b902f166f01ac12c4ac18562110c015918d05cd2ad620a82fc9563029c15d4a9f81c2195c0e84a97a5ca0c5c06d47df8e36199423887de94a71ca4349479f8f3e1a4a4e0c56d270126fe07081d0936311a421649a9889a112c63f90a919ad255e023932092ab05ec32981ce856f034494882b70a95254e9938d1492771a4c491825707a124be1a688e692471e3c3cc8692923f220442b491d817a50da13ec27d26c5244621d9132921f118c9ed490d8c8e463a080c6a50201242e2b49438920f07dca1e48ed8ca6512a475c43926c9239e22193bc91bb049498f4159806605621dbc149076d234e02492cc8e9f1f0c3a748c988761b3229fc4450a7d041e0958106911700ec9c54847850e51ca25dc0650975015e03b8056907700e481245e98db617a241cc28f26c1202603b93ae8fe7124c47647ed88c643121c1c1b1111505161c181448fa31104a054783852e38f23b3c079123d1a8602786a08dbf119490c88c90fb51b3631c94448d8318e496f94448d7b0934947418f8cba063a338c43308ed18a631b942a879718e41e545f18f2a0f4a2f5d217039d17860e88edd022d1726329816f039d155e22b91a88a97119c80c45498a0e18d430a453f8ee61f2228dd17f0b6112de2218401044a4d549de42a588ca12dc66f863f08ca12dc66f865d0cde159c2388b6f08de31642d890b710621fe442f8811105a204c32b80fd15de037c2358449084a045c391856106021414303840b0382065415285df031513962bf811489b701c494044b788e216c42328b6f08de316457780df0cce03f42ba85951e79126638b8486879702ec0e143a18cae1f6c3eb84490e364e740e843898f220f2a185c4710a950bee20a844b08ee0e8417d42a59e4e16c40eb847108c611a4783830b054a330c0fe8cb28617340c0fe8ce0854b3c9c2d88f0703b2198c0eb8463054a11b423884690efe3cbc9658f2d061607f43928c6886171c9462c42a599fe07f466e428180820a4404741bb8c9e1664a1785ce828b05149a14177a37e479c96d417589f21e0a0a7c03b0d4e4b1a09acf491eae099c724410b8216352c0828d6282030dbc11040e78d6626fa001c0e71a72018c0018135029e34d40808009290a05dc94c88f511e605d43988d370e7e153c69e8d230dba1b640378d2d1a824adc693417781ce34e400181350d0219dc015869b0d3a34cc69582dd03761c62080c14f1a6a04d4340867701ce34e40018b9d020205dc15284c3180a131c02685331b96349438c84a512ae0a042d28d3f107a0dbc92e8766854b039c69c8135173a05dc08086bd00c605d491841778d361a746e54175826a1a0433b80e71a72000c8df91e702ee0a0438c41019a6e053c69a802b036a06c42a6854f1a7a348c1888100829f04d40a786db1a7a109431186df0fbe35043718d2d085610a403980771a460c8c69383d905f20eb438f8c56829f015c09a86db1a7a109436f8d410dc6039c69c802b0852349c1ec81751a4612640a741759a5a0eb469e842b084a06c406e82f9064605d20a7c73f1a6d04d609a814f1a7905de299830a829f039c39e8d38826b04d40738d39029e)) (q (ReplayFast.packedGroup 6 0x213440743038f2a4a8c18a83d085ff0c0c20882fe91832304a218476a47710e431b81570381255622a8954a473208c4348370a46b05ec32983b3278e073a918c869105d488e1f383ed1915485e90b8c8b07d232ea90bc3df07c6325a908c00506e9011e17682e9008e4d1a8f0c01d001e034a1d3c3a720a90e4e0238045072537260818dc8813f478404f81031bca190c78292078b2615dc77c51ff817230828fcc7e319ad47c65bb8f3119754786081809f1cea035a667cccf1d3647460a98e4ca39f11149b851cd88660b22529c72714a5472675587491d5946e6004815ca35311146a687ce8d7348b435c519b872e012c1ca40d58026002406a518d9a9a1f228c4c01f002203428c2c65908ba073a8c1c4450ef619043e7517d88ba5262825d04b022945d6959846d09060c4406d48cf9052233a6f8cdf119760f9c5eb432380ea0c8a8b6c577023144ce2bf80bd023142f62258476972705cc0b68b92a097202c48288ad22e940969e383aea03303e4a1f46b987261ae411b4f578efe1f52798c0e10aee362c7984181830205f40124f3188aa2a7a73ac6431bc939ce7408e7504d239ca797c00901f53cb606b8f051de93c7e32187ca9e0b02e405d8c2e8deb029c37a4edd80fe2f5a750c07f17453a6e03f8bce9d17190c243870b1a6137fe06e8dfe9c9308fc7cc4e3f905e38f640d81aa96ff11ac5bf46b987261ae41cb4815902a046271dc46907a126c61a689b09c6b38d46924e39855e206271bc395085a085c15682c89bcf037c6f38d249c6b20cc20b4d4d872a1ad46a64e338caa460a710c82f1036069a70cc9c1185d090e6bb82cc8483090c12093e09c2b01bc0c34e098cc6077a700d28500124a426e8c45b01c650326a1c5171115347e22d940c958301fc5d949a98b06046241ec663030a077a41dc45308b6335a40cc7231a751dae22c917b10b2074418086451c291d8668e8db48dc308f415045eb88b2116c5cb438b817230f21bece9b1d1609cc75043519c3a39e4818826f20a90bbe0b381aa82d715b40b5409fa45e0bbc38687130ee6027c200822511ce0e6410a8351069e38bc0ae8693007e1bb415386e10f7d0bbe3b9809f08861f3c3208401044a110c47383991aaa0d3c177804502b90b5e32985ea84472094408816b81c6045204fce27020605ac1ed82230a7e1c1438b82df0682374404f82d706fa4624237838a85af389c111853f0e2e0b7c16e877308860e6c1a7809f086a1d844428813245e0b5a3b0c1031c4e088c0b5853f06821c1438b82df1ba242a41ed809f08ee1f8c69b8d431351027e0818bd719ce01fc2bf80bb1c86027c77c4537a2d2046223ec819035d0b9631b883a85af10d429b86371a45088e16b816b07b6389c17287050e2e00ac23e822307171f8c4d442238ee6412c38b87130e0a110c1ad846f158248bc11142e585ae0ac40b5844305d20e2c3e442d79c4e14fc38b847d1b5205ac1ed810307ea1f8c68f89a884470af416b82e51c66407c81f86a50076088c41e925d0ec21d343da904c88fb040c5eb8ce700fe02ec73b8ef508fa12ae01e8e088943054c676416b9c4e05ac70084a102061dcc2558dc88a6f10d441d8d22894312846f8853717ad12863b982b108860d34233839509420b7490d45378ed62f5c22190a90c3a14dc0314e0182d6389c70c4dcd8c6e10d441dc15303810e9e134903082d7110c1d3816b2152187401585378e0a1dcc3e7416b82060e9c29b816b1c4e20ec5eb8e21197505ae158816b112f019c03583188a6f0e9c210846d08ce14dc41dcdf1207914de713810317ae32ec41d8b76874f389c2218897074e40f46d48e010a6e469c1a687730eea08bc1ca83971b9a248c116921b245a0f4a1c0c42707020ba26e6c443085a0b541ca4d31a5ca036c33286d91b99225e7138421084a40f429b8e29245e110c3b9853f072a0e5c386820f045a05749168023002a248c3df889707a914de6f88bd718c232ec29b8d309c4f0ffc7134b4380fe2d0a719c4ad076a01241734e318d0a1a2c3954e2f8022008c0ae4e2d820a3bda714c4430ef21c4c3e44e27813a110c240842108861dcc29f82dd0729389600982589be702ec0df483b80fe05b41f38fd71be639e20d6c1ad105d1dae1f38cba8b3f167c3c6876b1075355e22a8a9f106220440708d5682d7110c23e816a9c47131c764416b82d6024a6f7c34d079d06b640d81ac968708fc74c475183b601bc8bf46d3a05e3cd417c904888fb00f404943a7874e110c23e8c6102062f5c81e8537069a1b4c1e986e104ba01c44748f3501be2dda369d03d0a6e0d3403a825d0dae411413b8e228a6f08f412d8b430dae09dc82243a7888611f46308a471496389411282a105460e9c65d834d07a20f3c47383930da637bc03487510d5600fc0128693036a1dd21d3c44308fa31841d38e24896f00f404a43a7844a0a8c08186f119be160c81e902f20860e9c2cb904d0f5612dc6aa853723313896221847d02062f5c698903d205e32ec135834d079e388e6f98e769c4301fc1f38e789c3f387c138826b2039387e73a82651ce5387670e826d04d63a0270ed03704ee39d270dc86f103d386608183409be7110c0348df30125385e139901c9be708b46f94e158e361f72709c08119bd3846034818c9c1b4f14a0487d89c170cc48b94e098026) (q (ReplayFast.packedGroup 6 0x3182858c113088e126433887e3013e325c67384391e5b02ec111c2230795379e1078211054519c63388bb30226027c5e08439087e12645f08d190176088e2bf82229bbb19049884dd5882a0d14938456d8a0e15b42b04d918e3e1c8c63f498982ae4842067c227019e0baa338c1130662118c21f9272837310fc2414113822606e45d18671013e26246108c090872364459e89bf22f6220c610844f013e30241f584769b23027c4c48c21181210e44f089e51baa036c97287271c0a30542258477110a204c1e582ff185d19c60dc8671187a1f8c61046718372044c4c48ba286cf112c2288cd6842f325c77a815121623de20dcc367042e02e43388b2903722f5a338c21701720d9c5eb809f1782044c2368ddd179e112c1ee8671111220442bb87e3022a36445f74ddd842e0d9c5eb87e324b120f60818f2c8dc30fec1e842ff86ee0e2210bc2170172040c06b82fe842f085c1b3883d1bba085c1b381130c8615dc23680b90dc23bd48218665064214ac1c18d509bbb085c1b38ddd107b02e48f88d371bce20f4825c09f1e622d7a41ec0b908760f7441e4de79bb22db26eec113042e0d9c2368e130dc302e421d809f0dc2335c6588cf507ba112c41ec1510ce220840de46e18fc6027c3708cbb08ae19542bb871f02a206f440f8825124220443ea81150efe03749ac8cf086ef190c6f343038206035c77a42178206085c06b80b905ff040c90342b78b263be210bc11306ce20f408184670172027c1fd8ef523120adc3768217192e283c6b387e30836107465883030a95085e1fd903d06ee0fec321824d042e0bfa1bbc09f1c0a0ddc9904d8785464a0415443778206027c05c83771bb920f605c8367013e412c41e8c9703722d7a41ecd872096044c1b380b9107a0bfe1fd8467049a0bfc34b92a30f2a1ca4a0b83d10292062410a841b0032359a17fc3eb19e9085e05c809f02060bfc3f1821702a21d242c18cdf0de23e0c8588efaa097044c05c8367013e040c6c38e131bba32c2709c0db06224aca6eece0507f633d41f582fe9b0f044c1b3809f06ee1b863f18c9686ef0fec321824d017220f43f18577042f02e421d8151037a2094411881110aa21a408c926700fa384c37882a7042e0ddc165875d0dc120f61fd8103013e0bfa3ccc7991acd1e8e3f18a4a86cf1e8c0898441058e2ca405c843b06ce10440708577120a0454316880d280a21446ee4367822611043d182c706ce2ca23d1c113107a1e8c4c4c461088226223d1c0b908762f8468c86390e121e8a41ec441013e20f41638bc0907b02e421d93010882190c3e584870e0a02e421d88251046204442a8869117a0b3420a875d08c211043b882c717ce15dc0a88637232204541ba8beb01ba0f8441e8bce858f11844c44113858e2fe40898b3d01be4994081904b067e361a932c09f181210e47828c2f228b0f2c2bf916aa097110404f8c090c861f2c85b882d102648ec3b88c349b4711043e542c79b460b1c0898b4f18c2380622783669bcf1c446d5c76f0f8d368e163811306bf040c19f835e9acf190c24387cb0e161c44981435f820636ac157809f01723bd47008f3501be2d7c5bb8d6725a62214338928506bd35765cb87e316ed1dae22f93d8858f02e421d84410226027c1638b5f1892037c1578761196211943b592d5109e4f723b0c4591bcd0b1e1638113017210ec2208d5d08224b6c16688570ff61d826aecb4f06cf02e46ec42c78226368c68e80b9058e11646ae857720950b1e68e82af058e0d9c416871b1aba486432281d09b47044c68e85eb0e460d9a089c11317f24bf46d14dd59c0a4b326d1cc21089a027c60483eb1b46220c44288ad102623ac30386050aee038c6e9c7230ac136863b887c686cf0abc163914485ff054495b411386ce4bf4081833f013e02e417f8bc1192e312422682af02260f6c9598dd30ce20374441888910b220446ea83008227027c6248c9701b61c6c6c982af089a02e421d809f02260c043148da110b632ac4288771059a1b8638287c685ff02e41b392fd02060cfc9598ef502a24992163c0b910264b4c304942a82270abc05c843b103e209442c881110aa045408982c7059a1cec03e82170dc20bfa1afc0b9087650ac0de860906bd0d9e97e809f06ce4c8664b8dd18fc632c21b3d2fd06ce4b9c05c84371ba24c060a881bc9ba34c0415783db103e204c42c88850ce2374467a531d88d220f21b3c36725cf3184947c7e318fd0d9e05c8103067e4a3a1afc36706be4b9c163528fa6020abc21b903d1b560544947531b8fc6343a942c43725094c06226845b19e94bf697e844108c6120c081840306791b369ee8d770d994bf623193f0a5df0d1c41386cca5db20ec62a845718fd4b8e15780b908760b34a2488570c0a45bca1552db8e0a1c242438c70a5ab1c14384848719494b4e21d881310a24b4c3f442b7849a0fec154803d056d4b4e0de8361058d06e62278dd880cb01940dc84ba9c7b38f441152cd982a0f7461052cb87ba335a95bcef71ef642c602290b0a56b0c4419f52a786261bd2932d2651ef14a561fb809c925b114c390892ca51f06f4942c81f104a21dc42a9266a5030104a0f527187a208f417e5267882a0d741635265808a4a4240ec81d10d9497622e8a9ea4b338145f74d21a2f63482926c255063149261a9842c901f) (ReplayFast.packedGroup 6 0x380a181c75d13110b2e2558fe8855b47642b641458fc6051213cd11117021f2210bc4570cb205b471081ce834f069c165885310ae21343fd82790e9250da0d3c7430e8e09e44079436828b0d7c03288c1013e085c9908c0908c2110421d80b91bba4b5465580630c52207c412886f1022215447f82cd05960ab42088415085a069c6458145194a44cc2bf827504ce1d2c3e982710761051604f8c090882377465580b900ca040c32187cb2686051400d800d002a0344049807f02a639020d3c09f0882019460492d5017237746558629104a21541658811034e09c48b641a787f2027c604844125aa10ec05c8ddd195618a44128855059a0ab41658823103623fc408806500c6283c5098103034e059c3cc80d7194a44cc2bf827504ce1d2c78587d3078a3c5a0d3c07f02a6069a10bc8c1013e040c18183730686085a1b9c065088237741b98c15186a0d1c1ef863724762624412875d11521f243e587050c863c1470c4373886e019410c84411bba027c08180b913861c14165885310ae21a48b781c31b8a18b41a383df0f961d741b9430380ca230404f810326fa0d0c61091ff060608641bb8235203d1e6622083f90f32359c12b83d49387110424387c901ae444478487470b26017a1afc10311820cf404f835f26423124604844121021c8422d92d525c6322a1afc8c102060cf44e1835f088242046ee8065013e488c0af903d107a2fac3218b811ad21f2a1afcc2106be31824e1c8c102060cf403287c113864bb46cc8c2118c232ec21c88178e420abc40b4d9980ca027c0818463088211fc6ee922302be2fac5c08d690f96190c78280d71dce3c041b78f129ad31d746b48d89843205447c64d69982a30d4695c34713112fae08184870f923c1406b87b91e1e1d0c78649c3813e040c23489c3042f47fc10b49c388824e42460c26300c91d6e21883748d7b0d4c1b1467182aa46422f5c7d50efa3752205c45508ba335a1fbc2af086e1fa21b1c3fb0d7908a66c482cc8447219c1ba417987c20dd208bc45f07ee1202089c8510fd20d8c16440b188061202032c67104522f5c0328b29089e10d408985eb153d01961148223081615dc3388bd7086a270c04f8bc1138e11bc17980db25ca3814190871b0efa2f3c5f5844b068e0f7432788c108ee059c0bc888311120c2c456886f102203742b183b1022e045401480b100c90c5608185931b3108a6111811308160c542378103064a36a4114875b20321f6c30b82b11ad234ac96dc44728ad411e1ee8cfea0330ac423783251ad21e2c695475b88de1f643c5875a9b53007400b90189ad3027c6d492da9a570c9452986ef020641143a490468eb7040c114846f064a0ac404f8d2b282646bc311824f01f2006c1ac92d284530c9423782b1049a152c3ad879507f61b841ea821500de35a4192846f056209342a583fb0dc20f5420d835500de294c937822905cd0c5611181130816027c23781b125fa036c39392e5064a0ac470292db25660e2418a82290dde1ed415152fd888e469a96dcd7525a7111c2165047a08641142c987430e2a411a111c113088e088a966c14b0c5523061ee88c0a5031cf482249898872262491d42238206088c9668d1d01fa15dc2c98f3ca4f3037c6b14de9803a005c07b4d2388ee220c437885908e237a2111c1130ce2027c6918c49192e10d424c8dcb04463292691c40b250238149668d2d08723774691882510262044442847707ba332405d9278a59b12640894d2588e206c48d38d250f994ade9a192858036005407d5281822619c421c9281079612646735281822619c463088251022126467380bb02d549e66c984e4a4cf223c4754d218a1a18aa338c11325fe102c2328113087e027c24c867124362f045f084390c7202ec0e18d21103d486e21f92789a630f841d94d258e1a34c268cc43f26f1254e21c886510da21dc8b7860911d5001600288ea8ec310e40a8923911d5102e089840b1a322fbc3b08cf5013e32c490d881f22f6254c66b836707ba499a4a9ccf5064a2a4454a82b1049a152c1fd8d2501ba2e5c2278952a437111c04f8cb1087248ec1e58d132436343a933c09f196210e496f4d258362111c158846d085a0c942a58d2506a60b9c1138d5292a707440e5865302ce254a3b0cd190816044c3b08bee9a333464205926725fe044a933c7e317ad486e38b921a9a33044c2058d1924cd49de1aa83d0a4e30d1c1b95267888e3774192809f02be1f8c2508f788eb70c941268467235d16862d0875aa28b115c7ab877f02e649da858c0bb1a15372e05d8ca49b3b4c941504d25836211b48d382b1085a0c9412683fb0a960d4c8d78d25044e00f41504d758d1e008c1ac4d259c62354a68cc40b02261d86230843f064a49ca205c113013e42c42058bc11b3a2fbc594843922fa17ae416881324223462205d0b10226027c2058c7f19622e5c21c80df2422343c05d91448817044c858809f0bd62d7c62484591a4a20b4409809f088e126465283cb08161d822f5c113216217ac5a7845d1b9610e42238d7524761c5c90d8c768bd7111c2f592671a4a20b440984991bba348a933d27d1ab9348e21c923b1a453d5e3288f56a4cb2f5c92cc7e317dd481e0af8f7aa16319c408990b118fe48449038d0ea423111c24c520799ea3cb621a8f2ca16319c485891f18fc6)))) (q (q (ReplayFast.packedGroup 6 0x241e22a8c04820300dc08045e9887e243a2d0c439120d0d5e1ab85a080ef01dc2f44f17885600ac382841f05d90b0e13782c29e2701bc91048d5886e2352787c06f21853c2e37692048d8310ec3604f0980ee4fea782c1ed130d3b8621d81c29dbb192c3268b2a9d4310641e94d6983fa35a274dc01300120362606c8c918193a66325864d0c8e2e5274ac44f0b91360606f8d809d1f004c00480d09d173acc2638eb49cef43cc26490fa9c5b446426491229c433ab475384c71d51387621d81c09c3311143e74e15884210641ca4e0d828e05726f7c20f1bdd380e21e9268814f029c2164e019cee4114137902e936306c44d84def84260ba26e5c6310c5e338a6e4c705005537160fd92469b531ab49914da599d202ec57c4da188b2315a1c0c443070136661078211054d35d64aa8a428197032c01243a7874e40822ddc5bb25f135a60f389829a9f1acc25241059a9e35a477c81051cfd35a6084810d1c8535960368041012d355e41581ce9a9f3cf476f81111c8d0df66a78d651aae09a413a837c9acb353c13b826d06f9355e747826f2115353e6a78d5704ca09c41be4d57a1aa099c75c4d4fa15642441358e949a93352486590cd04ee3a626a4cd491d5a09b47524d4984de09ac8734d418d06168a69cc06f00e237ba699c1fb03fa509a697d1a71a8210b268ec4532775334e32385cc973b004c5ce4ccfa476223c4aa4c058ca605ec0e9431388e20c4a5f5c6411b412f0632c917b124221640e787d505fa059c9f14b9388a2113c5cb46cd81821c243664ab588ca10fc9ed47b383621ecc0ef481788ae10dc3e0881690a707846fe883110be1c8411f8ab510a52b0639093fe938708647c640638c3a501c031492583c22cf210bc34703c20544492885304ce085a4dfc157247248ea492c347087207840a88dfd24620dc2429c45d03c205b442948c183c22e5a437c75d0f95214e8128dfc909b1c8432c834708ae1f041fb82af124a20b442d87d5039e0eb417e483d868e0fda407c6a90d621efa3fdcb9319a5092e1fd824d0496152a3dcd1590e7a454a3d9c31508590c261848e148deb1edc15343c788e23814190818c862b0f1c37a416583f2291a032c1f300ca059490883148eb3002c79741b988ca06e21e2c6170f950d0e005800901f10c2600d801501ed04660a98caa80cb040c032826306120d0408c846f0eb21f6c30b816506860b6416e87cc8687040c032826306120d0408c846f0eb21f6418787db0c2e0d0c0b2844724221f2c3dc83c487b30854010801703120f623acc7b506850f1608185930aee34e21a1c119020601941318309068211bc04f8165078a1f6418783110e4e1ca41a1811925ca0c8404f83d107aa08541aa83530eaa098c3ac82db0f6638743578693002208e23d9cf371c5a39e23acce1f206240841338e790eab01a40c443c582320194184809f02ca1e541a1d21724223722184c06504c6059408c810308ca0c9c190834306120fe4706818b078a0b743da87db0c8a347407e8f271e823ccc7a283ad16da315474d874708b217821e2c34306120fe40b2832700ca098c0818d1d01fa1ef469743b98e261dbc3e443438232059419381031c0a3012184c11902ca10fc9fb416583e60594081809f00ca098c1a183b9078a20f41bb8235203e019404f9217061230844df84351a6e33fa1e2c06502ca027c1dc92170206098c1a1811925ca036c36c83c500ca098c04f883d207a0ddc3d9823524790f162388d3325350ee60b2810300ca098c1a183b9107a027c08c837716fe08d4322901f078a086464b8e0116bd0f166108b3d0aee353c750844f0bc10ee67028118862706c48d38e8a82cb07cc08c846508820594241430980ca08641e2416587720194131831302ca2cf460a8ea11aad059608c810300ca098c19e83b9013e110413c831308ca0f1410c8da5234e1d643ec87db06121ca43938617085a50143e58d750eaa05923acc441013e0194131827906260ee41e282190eb202e4778475982321104232809f00ca098c13c8da5234e040c8c480d7090e0bfe38582fe878b027c64580b920950ee608c84650882120c1fc811902060194131833d013e110413c831308ca0ee490087db254a1ca418787270622188ca0287cb07a2469c35887551a92294c4ce9189142602e410c80e11dc10ee63ca8118862704642328441020606c497280db0cca4fcc959848303b60c4c95383b9085a0f1437ac1490eb10c4e18986f48eb31d641ac43c1868e115491a43b99c260cf2189c3b9078210b4189830a8deb0ee41e0842d0dea0c2a3ccc4570efe3d5c93a93ba895710e431b9180823307cc08c4499855e24b21e2c3fd27d10e2e3318d64834f17cc6894119834e04644608bef013e32c421c92111a1e15fc1e580bb104a2044a1b41a7813e046465888c117de069c61e42cb8eba1f1a0d3c38b028b086403f83ed034d046604f82cb11822f040a29321242232942bf809f2422329421f8ddd195618d46e5807f02a604648b481be876302ec29b83ca85971f8c16581452422339c2bf88c108720f2c05d882510223b7408c437388ae3d5a165c145059610fc6ee809f06bf057c0a88f7885970514460843f1bba0c9c24c8065013e057c0a88d19059639346678ac10e4208fc7c293c51eed0b2e0328103166e0b2c7bb8ee30176) (ReplayFast.packedGroup 6 0x181e9768a2702de26022e2c02300320c840c485f1039b056c32481f70c6615cc33488df22f6261c9148947089e287a0adc1cd08ca1a3c19792c3039a1a3c197809d039a1194011801906420624303801102b61a3c19781f707b617144a68a27130228944ff816f087245b24a6d2ed0c9218cc4a6897b245215cc415494d82a23da2347c465239e07342328321004600640c486070d161a1439787dd0c461a3c1ac84410d16007c241842d066a0aea4a3d2290b92289a0e6c5730fce265c3268e53004600640e6894d08ca0c840c4895f0c0e251c4aa917b11be19a431793e712b507363338fa90b2615cc3f3899701c2073490889f913ad07363338fa90b2a007c00c80f90ae6265c729802308ca0c840c486071e5605bc0e64f2b944e05b40e6460788ca1e541fc83d308363e920e6c64d039a20c48bd87f911be19a427d86071e561cf42b04fa9932e007c00c80f91f5203842b98e531e793ea62b987e7132e394c0118019129a1194190818912be05bc7ee4997930e24cc2c284650642265c3238633135e473c4bd4fa58d161a143ca92a307f24e4c93183d49ca707b410089329857464c212841f18561f6a4c3c7e7130d16062bd8580952b124c2488a951d9e131c724c4cf1d7d34ee249849120ce41742648e7e952b124c2489135041a451a546c3e51fad2a061e381da88fb0b940a9847c94c322a44724a4ba61e34a24d7c1f7135d171601180110922125c1ff87bb0f6a056c2e24a2d8e36156a509c471064117162e2861722a527e631981fb12092736133805e936b055486a49af8cd222cc2d0482b905619a24d5c4591e65269e1f38219068e1d824b7c151035508ee4d389af135625bc4da884d1399027e11d809f149508ee0fa823a93cb4acc98b80da9393030477149c3a4764f042d7499d9d1638b475c4965855e039469d425d8ad64e0211dc0230022097411d89650f4748bc0ae425d84ba1e8c4b2c0230022056a3d1c25d245e38ba12ec09f04b90ff6447923a84bb292c8188f7b07ca0fac5168a13069a4d5a11dc09f149610d41ed823b07ea28b422581f508ee221440982e526922a0211dc09f149640c4011801904760fec51681f50f6a097454a92e5133a061c0b68f6484bb027c3d1423b8f7a19f40088239047640c4249849107fa3ef47e2825d00ca29844b284c9098a39740968fc887fb27243748a6104bb027c52583db086a17fc2fc8a81080a2a340fa916d0fc605bc54a8e05133908ee4e490310d0a124c7c68fa50f7a3ea4374826904ea29847cc8e5325124b747d68f690b9617e4546409fa0621a1401180190022027c11d89f913860ff420183f902b6272412e8e4914590ff611d89f9013e284c818868b0d0a19f41fe49c38cfa1a14345809d047627e404f8a1320620ff6011801100ca1cbc4b28723066e0cd44e4823913ca08640ad8f9684770ff404f8a13206219f4011801125fe02744f2823b0806056c4e189c887fb0cbc99e409fa5f227241fe835b013d4be69f380230022057497c83ff087a40c47bd83e726f228b204fc09f12c94be697c9325887a4c92818d03102a2284a818c14d269240c21fec33707fa027204fc1f3013d4d5e3b99355888a0e5a2f8c34d08d617c2745ce8b099e135488a53498922125c3bd86410b894d1e8288e79099e41529a1c4c91d014d0673c904f0992414238bc49509221c5c06691b6a67b01944b2532f90420702994c1e103ea261a992c46326e14c862008225073140c60a98a808adb15b4456881e9c3f387c8184fe983ee054c7f4531781e21cba6d3c0f91b4d4bf631f8495092e4bf2481c8ab12054bf60d892fca6230064008809522c60262981c46326b14c0614b86f292eb24fc0708974a5fb197c31552f983ee51ba528c7e714a14bb60b68173132d29463f08a50a5c738548fb52d588da45fa711c4930922388c82d84cb20bd388e26284d120d1083626a8e228417082c10687e8a58f11b40ed52c5904622f42d652c3887a120a04fc965013e284a2a4c8290a910eee1dd92c2872319dc1c84bbd82a62ef2710c055021a135c0424df39be63882918c69f2461490e2a78f44827704ec92152a58c7e368a6b2c4e7025a3592918c03524614a6e2cc9349232146ee8dd86688ba3141c31a85d0a50708043345275820618042898592a4d3012c9c7526183e607dca49524783e607dc0fa8af6a47b012c9d85239823a4a0a014c0290222021291ac71f18d548c628f9240a4474b143b1522183ee485e0f081f516ed3c0e2f18f02a40b01ac020827f012d47fe0ec85b0a373462c31551818cda4e9a68bcb9d1a2d1d8e34d84c725310dae1b58762a03b39cc13a826f203945b60a98e3d05c945a60fc83ca9c73039471c5159888a18fc98b515388ca1f6a899c65f08c6076a86ac16d24520f8471f50cd805e1a7c96350c380d24cd2855c1030b21424603380949a6b0a4c69a4843805a210a69ac2db1a69422e3679260a063408481882671cf1412e8b8872e9d3f099474f503d887a385423f45818b02161457d5025802a46e280cc43d1c2a12027f4c1bf1eaf22cc3344f4188821f221c5c46307153cce475888f0b910bfe5f582ff25c93cbe23787d89e4f1b548de47038e161c0a74ac0e52739206607288189cef10e40e04df39cee135426790ee980b18e46f9490f83d63a521dcc4470771)) (q (ReplayFast.packedGroup 6 0x3fe40d18f709f5b3eb472d819d1f653eb60cb81951d6d034e009800901a50c1e231865f0ea244cc3f681b108821f448e38481060e0eda7d4c65f1a713e9623690c48adb15b41e54d5f9abe207a381c2b90e05355e23680f103ad1e866ab87da8f3b1e843ce86929ed338440069202848702e412194309e77464472985c8813f0ac404f45838562160c194809f8632469404f82e69e5712c42e74f0f8cba454a785c65f07053c1633087d68023197c862801103b538fe71f81ce9d2b197431f87db1aae1f72733ce95216d270e31b81571385394e45e882e85c7134c38b42d585aa0b8c2164e418cba03fa71ac06512c138c63e586170c3a1f6c8d383889c5f00bc269805928a1388e0518045002138760a88a069b2b11146b3c7732319359634083f5069a1a0c33b893a9ac7111c96d83b90f9a1c343494d578db21f3437b8484831f1e540c74d5380e647726a1c6f70db61a4a086d0771e8a04347444d3d88e2465269dc5990c8e173a69cc63d0b1619ba697c64d1aae19a253bc6dd061e0eec12d4a658d6e1f3a3fac6f9014a1442008c0110fe90bfe00882fe871700441c54a5d802234ba0c0c0110301295e0088d6694a700445294a518022354a525c0111a791e7e008879e871300441c4493b802224ea491c01112451b7e00886de94730044a1d476d80221db2062c011018928ce00893c29433004478749d780223c2a4d1c01124d926360089254890b0044242469380221a4a012c0110049261e2698d4292f70b7c91c496b80b20b0c345495b8cc21e4c3eb42f18246365213dc27b05e124ce1488d648a8b4f442a284a6924b07d40f98aee9087010c253478580d60a3499a471782b21e14014468b80b2210a342c1f7124919f609392d887ef0fdc44245c59576038459645438e461c7c63e44938e4648d21c9c29916450e3601f9202837f054c0df40cb8022119c158834d215235fc0da8f170726009469c924c803f007c9d581e51679031e00880c70195080e1018fd71cf206547bd4203a46e39540c98e6682b705445de40f982a23dd47c383691ef5027e00886b50719008e00692a8803f079c0fe8b32803322f44534011802200640ad809e8033004400c92fd265100660118019003e4bf4101866b01f1080e31f80230406124c00c91931b6236f48d985591ac503e607c85428b070ac4194831e8aa7054c70e449588da4582248c79b0d1d008e0118717013d0b5e3318a1e80474bf401180112651008e011868b0cfa18fc16b866b0b8a1edc9e787c70e32008c1018495092215042c1811b0d0a154a2c1c56f1a750b5e00c89870cde04a40968a4a8047004410180230032160c38b809f0c0217dc2fe8a3914ba295c2cc92fd131a0624227816f05ae3f843be87d314ca1ee632e87d682b7056c528471782b6004452845838f72180497e85b08a87160c10185528477153483b401192b600420dcc0dd0da500462a18933066a06e449985430022027c38b87e1047625ac19a897b14ee268c8408631146620ac91449818b9641024b5c9330bd2150a499c981040624cc4b5893f8cca4862499c011003e006407c89810406150c90e8933013e15cc49f87231ebe48442c949818022027c0ad823b13ae150c008809f27ce4844319898110262384324928293af0044100809e92bf11944af42f9a076421417c8f448a87004404f85430ace056c4eb86330fc228624ebc53f13ae379267fc43b05c930ae22e85c8876f0edc2164a95888249ca4dec7c108ba38d23ecc4650fb125ae008809f0fc225aa2a1c54312b700443dcc1f7013d1a1608d85828aa7154c83985591e79160e10185530a9a153c7a145438022027c2b9858312b6160c2a182030926419c83985591e7a04748214543892a12442a089d70a85181e0fb82e48b07160c345867d0e3208ec10187b90476160c3a182030e7245522c1c68b0cfa1c643db8f40847700442b9809e802318fc249802300324bf422092a5137a30ac32d80110c024c449bc87b7031216c454a85830c0e08ea2c1c4930922134426584d71d7908ee73784cd2015004695287bb040626f4952844125fa1f4490f86850032004404e848108c2117c8e98cff011e180498887b70b060df419a8de50475160e3db858299ff1a2c33e8331066e256c38c4c2b8cde26f695284410cd6464c21293ea8aa7080c24990671e76154c8364987930e464a4bac0cd0a8124ce4ba80e501c624ca49bc26723e5160e00c80110c02024c1be89370b0626f2543c07f1c812a06956918e949700048c94a4199fe243a513d10121e2131c87c4a199432289632489ae943f03c496a4a058ace50424ffc41f0f99275e345867d0c861c624cbc0e113f1080e71889970c7e080a4cbce31132e027c32e8c2a932f056c71845838b062a524c3c4930922292a4c0c09f0fc225ac53b8a8702a63012366c43b0d9925ee325864d1345257e220847e92231c24488495b892a12448c484978c861502101c09f02b7056c23886650046006454041cd81e24aca0adc0190046056c0c384970399056e101815b08d61e543ed86450fce28144a6c573128f18cc4d7468f87f6505a2e2ce230926124482e9067098e41c2101c15b0406008c00c85c507ea061c24b86070fce48bc7178a4102a63d922e2c5c5084248bc7179356892f124c24b86610f2617b2101c2031e09) (q (ReplayFast.packedGroup 6 0x8400b8463030e07847ea40f781b21bd4230855300421bd422f801708c6061c230801d037203dc0078361107a024c4808135126a037c39a41358422083c11f81352112037c10c89409203003c00b8093042224e45a189a4907b100c4a7473582da3ca21b0c1b9053e1bd42308017003a118c07b845f001e008410789d313fa250c4c882af27ce10dc06f89bd1e9205841b08f248373036437a84610372154e4e7845f08c227ac4f4816d0aa620b48c281ed053e27d22a9c45f08c227ac1f08347086e219c0a88374837306e4409898f0dea117c39a829f10264f9c2a98a0f247629f22a9c8130f821bd422489b30aa620f450545538c5e154a39ac29f145227f49f38901144506e637a84490cb2263c41681d108c21194346868704221cd40dc498f931e1f044d649b78e4a03948bc49ad8dea117c224829f136e264441e89ac936f0a7c0f68a0e931f1bd422f8449053e263a4d6c1ed13c126460f68a28931f216c3f0916313c228a456089c4904f19340f88d8081b30a7c3ae86f508c2117c232844908324f9c3e5864301b227845488a2913ea283c53e8a6f0f820d1c1578437104e472a06cc75d001e007437a84190f96190c06c862d00424f9c0b1846108be119423184491366263c50a8a2f13f629cc5418437068e0abc8e580c102ae207c6a38876931f00840078163131e25dc4fe8a090182079c4d68ee0931f1f0421b89b7131e26444be897323960d1c1578826936f10dc3e089b713e6288c53381e7055e4bba4dbc4370f82083c4db89eb14420abc8e580c102ae207c93d8ee4936f26dc4f8815701823b9a4dbc347086e1f041578877103e24024d9c6f508be119423189e713a225c44e989dd1202079c4d6c81f22f637f2480c1e724751bd61098215088210b430e9407005516ce1098215087e37bc6e4842c805b00b44d989ad053e084431b8157136e1bd491d8f7b1eee393441188bd00b21d743db87ad0b663e0c7c484d512011bd6108820f03ee1bd44e249b78422083c3db837c93671eec01649ad8f761edc108820f1b3239e2378cd6918490db60d884630882469a07cc7bd14a900b6108815301f200b47bb40f982a638ec07c829f06da1bc420181f703ea291a378c67f0422003c10782a70406395437888ef26463ec48d981f714bd0db60a98e3b01f219fc108800f041e0f6c0cd81a5054e392c7308e4f0de223bc1b49323140e464c8b18d84805b054c71d80f90422083c7ba8e4d1f0e00b402c836d07b64e2415388370f621cc49358f8886db054c7c38e3b01f23dec20183fb02a63dec1078f75053e1ed47c489ad06da283c3f38a00935b26cc3f389ad145126ce50d89ad875a45b207cc153053e084410789c5135a16840fb882301f23ddc40d83db0f6a06ac7c483ad0fce26cc1fc89b69c77083c7288e3b1ce6393c13482651cba1ef472a4e73834a39ca728c211041e3e2c728827504e23e743de8f9a9ce7099c1378f8f0f7a3e5271dcf7504ce393270ec1a11c9536d61088017004208540c48e3b0319367638f8f849b0b07d45004d8383b611b407d46918d1a1a1c3484a6b8c021642348c7db0d221f5a52cc6e91dad295680e8e73206e099c8144a3581c236d24a7c211001e005c1078d9d1bcd200e3bf8d308d2311bc397429f8bfa17dc3008a55129e200c00b8687097e19fc00793230d2200842d181610c7e0a7c03e815314f246cc6c28a34853f200c33f800f26461a4401085a302c218fc0a980170d0e12fc007802114b229ac6c28e591f72026451a866f1f86197c26881891f8a3dbc14f819b1f6128d6346801d146929ae00b8687097e2964346800f003a29ac6c18e57013228d400b80210cde3eec32f84cb03123ef47b6829f03363eba535c0170d0e12fc0078021093613142638a6b0b163ea453c8fc90312026414f8f7103363eca535c4b114d52966346801d1efa3dfc6bd84c51f0228d633593de9007040c007802102c2083c5038a5902aa16644018439146a270c7ba836908f9200e52c8599140e005c34384bf001e00840b08803146b16c40fa83071469200e21c81550422083c4e18f751eee3dfc1b4868b00b2099c367880322d9253e2fe867f001e1804991802102c2005c1078095231a3a1c70e894f03e63df47718e4d1eea02ec05c807f00f53a1e01085fd0c02003c00b809514aa1a1c2fb84bf0cfe4c8c0b08e872327083c8c98155234a020449a91b31efe06940fa8fb1080625228d9c4cf09923df47de81a50f7a3eba8d2ce591cae393c2638e5d0f7a1edc72a83691cc1464e4a0808123253a1e01085fd0c02003c00b809514aa1a1c2fb84bf0cfe4c8c0b080831d0e25048c9c1f323a13a1e041815507da396472b8e55098e1ef472e4e7986fa26b253cca791cf23f0c2698fb89cf313242668fba94f3396472b84c51cb529562fe8691004217dc2d1800f02c2180431f8017041e282c52a8a79132206c432f83070c5628f41f59193012a256404081ff1d0e1eec73c51938d1a00747d4851094f3295453c8a0b002e1a1c25f800f004205840e3816f031205442588f6e842f0fb410b518d801e0074068921123c135d66ba8a1aa31348ec51e43cf88320f3a4e6c9cd2069458605c89a49a630d1c69843c187ba0f028a9c79f2401451e1ee8d2aa1ab15ac9da503188620fa423b4fdd849a47da7d6cfad1cda) (ReplayFast.packedGroup 6 0x1afc81d908500f20a0c86047418e9241da2cec1210a77490c83b427384e64c4a278d2c12075137e3a29076814f03ec0ea80a682eb4b048374111a09a04447a284df20ee14ec744817509e114ee7c487bd03464162278c54f20dd137e3de905909be14ec74444df89ea0a7459143118ab241ba14dc55921090a4e837854f20ed04462ce8111205a013c27a904d0526023c05b80b30e724212088cf89022240ec08ec7a520990446826811120de137c48d8fd126da421483b873b0166242414d9059032e178c7f14111a09a1d0474482670d5a37040889077024a4e6c2788eff023a02cc10f88370e6212ec179859501f619ac005852e823b13c409291ee822341343a08e8904ce04442668103023a1a2c2a68eff100242148f383111ea2087c059459da09a1d04744806f1fc6492c0ca8f88822316cc83e904d0e823a24088829b20b214ee0d1924b1f1104462d9907d09ea16cc83e904d0e823a2413387a10d5a370455989b902223bfc02480a30a764c8c25480250a5a167431587ef123641bc9868837249616f47c48101210d1e86266906f11de492c3de8fe30f0b3e240cb90588e83019c090829d24a116ce82687411dfe028c08e88d30b651d0606e8dc30e823a2426b81110e7e25aa3a0d04d00ce048427b8043209a025c14c905924064cb439bcfe3032e3e22378c7bd20b11b4e9c486d281130224369c7b7210d1a3613b8e888d0f1a1c82c423b89d613f411d906e8d0f09cc8168281016619fe7a385f18e6e42122d9c7450165160e139902c8aa71c5c0d18eff1c463e22298c00923b914be25493230a62149c2da862a89cf0034004818c893301049a840b78da202da23cc1b3018a3c5a235c1e103ea2c7a20bd1ab1319095623382b1063209542238417018a06cc9244417888e119c1588f1723f6160a204c57512690fce3328d3c837f18dc0df420d89a208321ecc1f51b990db6280878485f70fd42f842f5886a45a2161c52f0fe90a7e2738f9284a7116c5e04113886e044a120c209048108563a88d5084270164161421188a6214a107c40f1ba9081620482fa8387119c49d4191886e12620b2c4531581058e22d8e3281ef111c69240d98cc21e743ed40938cc2018e2208465005b1e8490c402188ca0c8200bc6a71c5d000e07b8667005a000c1088063012605940b18419085e111c222832113aa2804378863301b2290c4c180170042083c50d81911aea11541a3817b105a363c7e988130fd20afc0e14163805a03dc33380030126059410289830c9a003c0108215041e37748d386f1089211bc23589ed1436094c51e8211001e00845008163087246241a38157103e45bc6be8f7722f6105c17a81d0840b260c30e84250c46107c6f2832116fe1bc46ee8a011486286c6678a3c82cb1a3433f8213042a11049f984651c6210b43d78df680c703dc3f080030d1a1a1c33f8211041e2404220930906da458c9bc89fb0e5a267c4e58a2f00c608fc0f391a7207240bc39e874108f240dc81a8e1f09fe1bca07bc02d00061a343438211042a0a7c52384412612458c9bc89f5138a28a4031823f234e1194548872d0e42433c19a847913c2365440b8a0e81271a3434389e4805b000c34686870fce1f8c14f8a9113ca11cc1088999005a0c843788a89086a024c2228a0f01a228a406cc79507b10346227904712a9024e1908a890d1a19fc8d38e310c461dcc5bf87db141e28a43be83c0805b26642398215041e10642358ddd145229f437884350c6e00b45448955199e20b450788130ee6381c0e0402d8cc20fca001c00301a2000c14f89610006003c00b80210fc2259c9f393f312b2100c1ff815d012600b2068c949053e1f9c4b0401da33e40ea001c103001e007410980d901ee11b410a81b1085a111c068820500060a7c0b289391c263bd43f3883c81ef08143f3800313060a7c0b28103002e00748c6883d1b4d0366102829f0006059406c80f70b0a20f44a040f78fce081206cc10300060a7c0b2868d0d0e005c00e80d901f61cbc9088103001e007419f80d10da503661028003053e05942c2855301ee4acc22380dd13f203622a9c20500062402129c77302ba0e6a102c103053e38d20b2c1650206081489c410b87ba1b0206cc55313c227644ea857d22d6367a001c441053e040c0018461234e03640fd8d1a81b3000c08580d90656040c007801d01a2110423091a71a96018c8b0410b88c20c9c2d94003853e040c71a836d0006119408587e1133d042e1b6800308ca042c0fd81031bd2209c06f882d102650c48c68edf01761f84539921113cd042e3f089fa800711048d3861d02060db46f4800f002e4634a02806309061204085870500060a641298dc524f225b237ac0bb0de925064f686f5130524e64808064926b038c4fc49018fce1f8452643cb88720f2a41ec0b9017627549088a3a8f57168c86f47358afe36ec6cf47338b6a477a14fd159053d1b4e1088ef50da61cca37ac8270d23037c6c54553817202ec4ec43f38f261a421b0c599138506e61f98fdc830f193491440f7836203da09ac7b525c903de23891a681b34cec37a846301ee11844b9897101b225dc22f897d037225b40108017030e118c22f897d07c2084420190cb1bce3fac87583ad0f5643b207bc0f7026906e6108820f047e086484441358dea119422f8a2f02da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x942044c64f00761a6c8df91e70266053c46b85070c6a166424e88150c2900f601d8269113222748f3884b11ae42e425d4039a09a003c83e82690aee2acc0909242801f003c74480a7209a02247c4803f007223c47a2803d266a2c8c0ea403da09a003c74480891f1200fc01c88f11e8a13fc2768292807302dc816803920764164132800f1d1202247c4803f007a029c28092af26f63f8a044c039207602dc816803d005241943de905904ca022205bc7bd001e3a249a68fe30f0a003c744934d1fc614043c1803d014e00e481d935d20b20f5404d83a5178e0fbc6598335209900f601e80a7801e03ec744403d8f7a4164261800f1d1200a4832904d007a41bc2628b2320ed00f60078e8900da23bc99a8736801f1bc401c903b005241940178dc3001e40b401e80a7108a21248df889b034606747c48fe3028623bc170906f210e422c351864f24824bd428386350b4e2a02053c039207609ac02c802920ca00bc053888d112a48fc4028085033a040c05b8fe311de41bc84585c71e25029e053906f01aa23bc7f140d5801e40b401c903b04d601640149065074a4d2c12286c905e642147a880b324623bfc69a904c814f003c8168039207609ac02c802920ca00bc6e088db097647947f182f3073e035444e8805034602147c481030096050c17090870d464bd42d2816106fe0e3c05380b7801e40b401c903b04d6016403e810d023a13ec05b904c814f01bc053830881ab00e481d826b09760bcc46d908b01aa02cc7a8872321090356327802920ca00bc6e1869f219a49042cc85d0801f00e481d826b00b200a4832802f1b861a9c01e81a31f12003c40087ff237e479c398923f1116053c14a8221271218d415e835d06ca044483b80d526da41bc25d91e521160abc1d185990c9e141c46c40d5a10e1aac15e802920ca222c289814f247e1cc401c903b209a1a9c10484891b863d1408e92f7016648c416087071dfe04ac06a91e320de1b3c25d908b0fd60bdc2cc887f0e9d047681d908505f24e0a088c02920ca222c28980392076413402c802f0e2e261c77f80b3008a4ccc4bd908526ee3d12007c039207601640149065007a068c7c4826b07b600bc03e819d010a3f8c081814311de41bc0889077021a154c0078db502ee171c44c908a822300a483284fb0da6042641f91e9267e222a01ec02920ca132483788ef02e900e601c8287209900e601c8e8902223e240d1819520b20a2c7f14039805241940888f89007237049a2902d007a3bfc08e8f45014204ec83b8519021241347a3908502b2030c16280b3108e13b41884159900e224439d81590166130c423413ba09a13fc591403d807a04ec08d85011e9504ee7a2806b02764cac837413ba09a15647a3908482231ef408e8f4502220db474490590dae04ec6b98175833a3f8a09dc175209a0c3c14d4111822213a48374111823a13ec29d4101a0ee490c83740fb853a4132014c02901f6492c83e40fb81f600a402685bf211e00c61bb9322805304040188fe300521e12080c11120fa03ee2778740806300a482c811120fa04042c1802920b23e2401890872576068c744403180524164088907d1f120404816909b23ce23d407d906f006241340d18f531d12132c0219203025a41da080c02920b241347c481a31d120a443af40fb805241647c484dd032e039e7818fe2809f1cfc8424031a09a044483e8f890d861b1435f906f207642144048f471fc606547444029a09a044483e80290d861e848374029a09a3704014903b050600c4816804f0d7620e413d827d046e41bc03882d11e8a014e53b829a80634134014903b05060144744811120fa09d40184051808613dc9a8403180621eec8434031a09a00a481d8283022241f47c4803100a23a24021823880a3133c83792eb049100c67c4810123ce23d4088931920f900a6088907d1f120824018902d04d201440298e8900b200a4005800900923bfc3dd9087020220dc41f87312562091c34592e905e6040c07d8f4480530824018902d022241f4134805100a63a2402c8dc301ce3bfc09d90870d6e16f499184dd09de41bc83b854d0a9e084c014413b822241f4134869d02763e22073c031205a044483e826900a21a747c480e7210e04ee8f6810081cf044483e86b70b7a12b4991853509ba41dc83785b32485014e7c48037209a010c27b92bb0532224c3af80990cfa26ec8438f451fc6014c77f8101014204ea028c031205a4134088907d00a23a24021829904710146261811120fa09a411e904d00b2133c26b906f20ee014400580090092516477f80e7106e1cc412382f326d60be2073cf890202087c84380e7016501468268dc100a202cc14782bd058a3bfc24f8535025619dc92d80d5241a16e49d384be851f0144059811120fa09a47c480371b82235c41b8731048e0bcc2f886db0e5e46f433c85dd0a5d00c6826811120fa3e24027828f0062130c11c8e89099e41bc7818249832a3f8a11cc4c301322c8c0369077099641ba018c04f209a0a3c088907d006209bc74484f7112602645918f4503ab01b41494031a09a013c35d828f046e370411c8c69011e02cc4ab8eff09c2421c088907d1f1200c474484f71646137a018c69900b200c4375824911e623dc1cf87312562091c04292e905e606540818f451fc6075418447a18d8a) (ReplayFast.packedGroup 6 0xe76247848b091a0dec44f88ad118a15746ff85ce87270c2449e438f93420e2e22781d181c207421bdc4890916020426c42958c7e0dec0f2844f052a0d942fb8de514190a563298295242a243a1bdc1f506f50e1606d92e50db20e148b8904b25e6036c37e868908e24b5c972865f036218fca2087c7232a17942db85a2870b18042c8941086f70dec1c243898a62129a1c2c7e306ff17f417b8a8486f715ac1bd84710cba1f742898601091645fc7e890670b220494820437ba2b2063c4bc897f08960d9631c8311886a0fac96f88ea861303940e843058ff228b4a0942ff88de056217cc75d13850bde244848f05e318dc0a992c507b10b8632f82c18c7e19ba15dc5f5060d0746245848d0cae476c0e842138652084a14dc7f90ab50a6641787f7052b123c245816f0b9d0a4e3ae92a4835f01fc1f681ae852311143b98dde821304240ef428f81761a446c0428b869a4d52141c8eb1c3634c2140c48d091e21e213fc70b011d09f68279055098e414213dc63f0f761ed43e58419253d09ce039891a84d318fc3e7425f864a152a12dc65f023a076a12ac63f04a309246d584a4849314cc6a7424787c20d1c181402d88ca1104321802c848b0ffc9f3815e8477013474e423981e20c7211bc219205508ce0a88153193908861b787650441087e13f849880771ac437c808e8007000c01d4029800600a2109c00304a908260018478805b000c01640638006018a049c0030125036600180d883ab000c71141c38006454a0c0c0031a8505de001879c82eb000c6b14011800600420acc0031d29053e0018d648197000c06540c78006031a09dc00305fd04ce001838a823b000c0c041118006295a086c00314a504260018a508203000c3cf40fb80060e2207ac003038503ce001892281cf000c36f40d5800628e2068c0030ed9031600180c4816f000c51940b380062862053c00313ad025e0018484811f000c349402580060092030c06125e1022657881e5154901e6751827521b901c60f5922880bb0abc68f405388620342027d1df0c5500f623692d28077110452b40398c861f3a014c0f501e600940c086bc803b0aa402082a2801f00a4832800f20fa00e426184c709a2135483790771d1200ec82692c11266007201dc00f20fa00a4832803909aa3a242689077098e41bc01d902d1266413201dc03d20b200e4261802920ca003c83e84d120ee131c837803b09aa3a24036904d258204b481d932d1f12426c41b87312696039a01ec00f20fa00a4832803909aa3a24268907709860e4c8264039801e41f43a0802920ca00f4007907d0d36014c83786c3236a013c744805320de016c01e802920ca00bc02e8085001e41f401c927502650176007907d00a641bc361802920ca00f45cd405389c600e2027c03900e2003c3a4907c807b013c059803d00a63a2201ec03d2076098c007907d1b8209dc13a904d20b201748164053809e02cc01c80530476421201ec00f20fa09bc134803d1d11014e007907d209a014c81d826f04d23a24140902c80a74134131800f20fa3704029805d1e8e40b413a8e88809f013c826407189fa41da027c039001e41f4027903b04de09a41368e89205a416402084eb09fa23c4080404f801e41f4027902d04ea19fc744404f84c6003c83e804f218217c2029c00f20fa4164343868c809f098c007907d1b82004c004807100d601e47a28e8920de09dc82c8839009e0b44029404f907208cc11b837b0cee19e4182825b05760eea01cc0391d12013c6e08263001e41f4826827720b209bc81d8275205a01743a180b280bb1ad416e808f046a002c004838506f6097c182868105760eec12c404f80ba0224837802920ca00e4744802f001e41f447b92b1012e013c83b4097812e3bfc007907d0052419401c8e89005e23d48df81330a2641340958590812f003c83e802920ca00e4744802f11ea46fc099851311ee4ac4044906f1e9a4ba483b8f45073a1b8c81d805921560212044c02920ca00e4744802f001e41f402d876311ea23dc8df92b1026602142898103260a0222027ce211e8a3f44027405d80524194007907d0d364a64375906f0077003c83e86c509e100e6826800f20fa00e481d803b20de017481682850d8601ac99a8f89012e09cc82c4097807240ec142803b20de224c591853a80bb481402088fb00b900ee2788039801e41f401c902d209a0a04059803b20de24cc26f403b801e41f401d904d04da416496c889300bb04b429d403b807602cc01c803da05a0a04826403b807240b4020800f20fa00a48328745209a41dc1488933025a0bc48378ab3012e3d1401d91bf24623bfc16d8e8e8077211407184ba8073003c83e8269007223d401e4039807241bc826802920ca00ec007907d04d246fc8f3813311ae144c15e80a711e61cc405b80b30722017483b8f4d1dfe049c06b405d847a0a7c1ce8f4500ba047205bc00f20fa09a401490650076479c46b91bf0e1204ca053c00f20fa00f601490650d363d8a01cc02920ca003c83e82692446413401c812d0b3900e684585c7001e41f482682690052419401c829920b200ec01e8845237e04cc85985130113164483b403d801e41f48f292cf073e3da47f14039a09a00a4832803b001e41f4134807d1b8600e483b812d156600f48458089108a12ec179833d0212)) (q (ReplayFast.packedGroup 6 0xe8e5888ac507262c441d18ad312222c143218de505022b821d1c38f16261b3458282991c722aa21c9c7e715e90e3e3f08b10870b192c2b48507216e0394392939c86ab00342d14309888e45649e78ddd15c21d7458583eb13110c160a4807503190bee7148a4b05f31b64979853e85ef48a457542cb8ee640f2140c44108724f9ca0282c70f962c2c3828ab70eba055c91d8219104a208c42a8869283a0b220f2c32703770ffc701410b888e48442528d4f0d6e1f2200cc10b03ee06ec00c81e5104620a445e82cb27ce0a0454242cb821618cc247848d0f82192c30a41e583764f9c00c810b0726006408586330912123491d81e5142e14fc6f287050c8629d42bd8521114e22f4140c10b02a60e920f2c7e1021506ee00c81e502161f84527401983ca006401083210596112423782f9061227ba00cc10b03ca0a0423282f727ce29ec0dd8de50a7e0ffc3b98d450c2e190c07386b514da0ee41cc857b13be0534060801885ef0794085857305020bdc085863305f619a43be88df06aa1f62140c28105ee042c3198a45130a0be41828669143a237c9518355915a0e8a140c2f725ca1df41408a4505f60be62b9810a85030bdc14082f885f7042c319848f091646ec66942f9821618cc14c93e714da29ec2bd81530cd24bec1d242f78c92042a165c0211426261214ac35528d507963f3810a837729ec0dd8a0c839f03ec3ed41bb821648ec0ab8823117a0e920bbc7970f1a023a085c1bb039e29240858176839f06ec0e793e714fd073e0a986370912123c1c781bb02162a4c3e0848f091a0bda085c1cf0376042c53f8637070a2a2c244848f03c2054c4cd85ad090a22e20e7c1bb039e292423291cf03760794515810b14fe0e145458a112476333c40f8485133507960dd81cf149211040858a7f091e0a446ef82f91421073e0dd82951336113c1c28a8b0ca607940858a7f059628ac1488a112476207c409917b110a073c23c82fa859706ec1c28a8b052a266c32981e506090a560f281bb059629c406d871b25ca15ac14a42cb8376381451580db25ca07940858a7f0c860ddc6f280fb14221bdc1659146852b06ec1c28a8b0c9e042c53f8637091e122c246855b115e21e46d984c125ad07960dd838515160ecc0f2816713361994238917f01ba193c247848b091a4b9406d877d0e360a542ea410b83764f9c6ee8beb1492111c0328963021607944cd813b01b607341c892f2821706ec9f38a491bba111c4f184190ee2106c90586411bca28445f583851516042c4cd844f00a628ac3ca92a31c7227dc080810d14e2203c1ed86c0821706ec9f38a491bba111c4f186411bca284409d8e0514e228ac225810a838703b48bf41018c821f2c3e3841b0e221c2c08081c30b360432242c64f091e122c24688ad118a173c0b3830b0b9a03743be87df0ac911e60f290b6870b1e4c33081bb0fb61064232846f149227dc23c81bb25ca266c3e5864314e207942b5838488f306ec23c8a7f0f2619843ed846514924b944cd81e50d2e28ac3ae91470ee6284223cc7930cc21f6c20c8ddc876706ec0f292d713350bee4fb846f02ce113c0f281bb06422a2c0bd8a2b0f2a0bec3478a112062271a0efc72308b24ff20bbc7e31525036633180d503bd02360bb80d91e0a11bc04643a58912123c31785ac87471c6c245848d0ae6156a1cfc5690cd103b607680e900490c16247848b06090e7607688e887271f845424205840a0eca1bdc64100c50a66332802c85270f6c9f9428b87ea0a2a140c0db0e364b943be848f0916123432785cd11961fe46c9856484ab23840e8c5730cd10066244848f091a00620ddc1bb0bee074414093bf151d06ee0dd865302de0a6431b81d10912123c24585cf118e22ec14985aa83770a041bd81d104aa0dec0e88299091612343f681bb226509564d0921f04aa3c3a1c7c8b90b590a063e0837b0532122c24686370caa0a04457839286f70dec31b829886f718042b7838f14c617dc3008a5b0ca20dea1c7d3bf03a10dee14c87c10912123c24688d1117a054c2d642558e361df41ce41bb82ce03740dd41d183a217dc52282990c6e054c2448601146e123c2d688b9071e293c45f88a10b4a50442b3837b1296063c8ac827b0b162874501815f04aa0f847d7438f891e12343e0865110f50a660e8838f0bfa0a621cec48f09161234327855b285a173214cc299277e2a121c9c71f0ab50a661c985f70bfa29ec14c830713250a66328845d05320e2a1c9c1d1071f17f451f438b83c2172200cc6350a4600642d6438588b20c221bfc50d011d0bde32a887a852b50b42b241d183a21f8c14a837f0bfa0bda1bfc63d0b164c541bf42f785ee29a2182c17b12aa07be90a85ce83a318040e889510ade1f8c4b4818f128a07bc498865f091e122c246847114261f7494f895d0e361df432781730ab650b42ea41ef889618044a8856f091612340f583930cae1f8c03889691062197418241d18fc618042bb8385071e19745bf85f703de062c0ff844b074607444ca808107ca05cc7318fd525b23f5a0f7c97f03de0e2a1c2c6010aee197c1cf839d031e0e121ceca3114c650d42348a8f0c9e0e721cfc39f06fe0e1632f86010912122c23892b325ae036c97287511fa20e1431e866f0bca08545ce852711ba43ba1d1c38b13150e3e1c781ef1341) (q (ReplayFast.packedGroup 6 0x3840718b44872f1dcc1cb4615869a1e6c23383f5270a0e5e1cb919b245917d6955922c8be314ec29f45e582a634222eacb7324762d522e8ccef247632622deccdb2476323a01ec2b1007916ae3f08b0e8a9b15342c1c583098e4d0a2c1d06909aa39f22a6d05b20be133c73d4537a68e010c13e44f182a6054456f44e18dfa02a4288420d8e2a1c3c04740d59d9e08347249134815b060c06a89a301590426236810889bf0c34993449d8c5e12721a9c35325a5019e04a920300ce0762256c62f0c622e1224ec6311a11123e3f08aac88f308fc1d743658ad22c221aac7e115f10a3e05d8f308483034c97f820f06ca0d5474c838f2422199c180854d051e09021aac36501a64f9c107866724220c04231921b06aa08143f08d1100fe14dc0df4365841e199c90883010b2611e4702836488f3034c10792ff09e203f479e436581a6119422081b10b72199497280db244a15b417c86ff06b10d5685880bb0a99058600a800902c109063f08c7c835f48240d740d381a607cc10741cf9e321f4c78d411587d605446f140d3891e0d9412080d324221374107858301721f8c6ec8b9481a70904247820f06ca034c908865d22b20ddc0c784350aee11e41aa8477022a37745f584190e16073a1aac47906aa02e46ec8b5d07ba2daa1aacc0707ba304a08ac883110a22248bd881310220d5405c862909c204521aaca9f1675090610780d306ca123c12085fd22b2484421a815f06aa18dc2c180b9093a209440887e3195e15dc0ab814507d60c442568bed09be34041fd85871f65160e3f18c3a84830d9412080d2893b02e431481bd02a232a2120d2e501b61b6431f80f70cbe06c41bb8601027616f43c580fb25e61434a2082410b464c2c8db448f86ca083c0699211183e02e48ac8c95086e05440de8825102212b424e436581a61744107848f0b56456421a83650822103c2288caf05ea05441f588251046215443485830eb64f5c61d43658fc60d92247c20f01a617440c7848f198e112c2ea448f81a6083c2e8848f0c7e16cc0c79159086a17c40c785e48be310442258c1305ea35dc2c1448f891e16ac3f18f2d18f90d961b28cae891f063c24785d5031e456424785e5886a371c1f283eb191117762238ddc8bab45646518435062205441f5863708ee3414442877110264f3c27181bc855b038432b925d0e3e0ab22e8c20f19ca034c31c80bb0c7e456464a83cb104a22a44e087050e121f342238c1e8adb0ee407d44d981f63cba069c20f00ca083c0fd848b0fce083c26c85750c66034c60f89051222038467285bd16e9034e10785b924222dd4672859301c202ec77c80d31e7913663f38c5f09b2102460f44d998be136490880db25ca339438d82f9192a192407184390ad916f606d92e506ee16722dcc3b901b6167497245b3877205d496d810d0f223cba2d5c7e31a1916763c5810c8b3705540d54583817a1c2416645658e464a5a2a9c7570296168a2a6c7e11a1914ee389870d011d14be3f18d1489171f9c245452387f61dcc49744d998be2dd426c921119c9148632480e309ff1c8c86a44d983e215f437a40d381a649ba247c44d091d130626084d889e303840718b4c89db0b4416c842c89c702ec05c8c2c860316146ed42058fc22fb20e5c20503961df4418917b0f72217c441871b0601081622783e502da072c418882f22f6217c4388883040913860708b8c89bf11442258cd489bb11442278b9488f3113c23c43558fc63442120c3552645006600c8240800f006400344d9803219d2260c0190fe112fe00c8780897705440a98ca8895b02044d4449d8c02337224cc0df022a202c406917b114a4d3c6c0448f8896314a246c3ef07d62efa180cde10601122e3f08cf289130d1c68e43598eea1ecc9428358890b1f8461d447988962daa1d1c46526e10e3e3f08b9485ef05b4697420f841e0e3c58981f703ea0bdc588438f871e0e8c1838af503ea083a1d9d40304b201d485743a39552078410740a388d2096c05190c4872711948e3430988c2471a17bd3bf15e90bce32b83a4841f083c17b8ae08503111c0ac420f85022bd4179820f031e2bac1a3830905022bd4179820f031e2bac225865d158a0e4c17b8ae107ba1b04582833f08de505439387db06ee03ea1c9c2f3041e063c575828115ea112c32e82f715c20f741c98ad308de505439387db01f60ddc3608b0487270a0457a82f3041e063c57583dd068e10d422582af08ee220c43b827b1bd90bde8ac82f285030bcc9df820f96260bcc140915915c21f8c57a93e7161648ec40f917b05ee083c1938ad2841f2c4c17982810fc62bd41838aa927ce2c2c8ac8ae12476207c8bd91851242196422e863f088e1f2c3ae87210faa083c575834707522622107cb1305e60a043f18af5060e2aa422e93e716164564570923b103e248432c87210faa1df48bd82f706622adc42c863f088e1f2c3ae83f908be083c1f6898885ef2c4c17987e315ea0c1c554865921020bda140cb13158a0a043f18af485032c4c179863f22b22b841c9828115a50e4e9f38b0b05e64564570923b103e0c1c5548721055e213457583f904a50bce5888393071e2c4c23283a3088e0bcc569832709050bce588838f16260e8c3249211160a15ec31982f3074a2aa406d92e505f226bc57043a58e46039485b91d921a9) (ReplayFast.packedGroup 6 0x7dca0d80cb05df1f9c17740cb815a032c3f3941b0c9a18c43f0872f0d75032e3f3941b0c9a18c41cf85dd0652193446f88e122f6204c91487e10ba232f41fa80ca8c1702b4197846100424b0c30587e10af61d02305c1ed0c9a118419792c3004218c484087e10e7611543968c8c86df07b41b745e591be23848bd8813245223ac4648bfc8b57204c1f8459f82da115439b455191be23848bd881324521bd2292c86710a2044c46a43f191d62324597436591d62324605424391be23848bd8813245223ac646416b88a64ffa056c1f7015a00840b582430fc231ca121c16b015a18c49f387e118f215ec1b2824315ad0d969f38c790c6206040608bfb066a17a41b28b5086df19344da43658c9a19a44a388df189645ec1f8855082d702b40b5862d012605ac05693e70fc212720b5c0ad004205aa121c57d017606060a9836f037e18343058825104622a445e85250e2616ba0b5c7e10b3e042c0b58c31161202b40c082af2856090c41188130e0a22f447094051e8219a4320875d0c1634242f285ae82d702b43f0859f0b5605ac9f3810b06ca30dc37185f18c920dba2d5c7e10b3e042c36f416b8afa19240b5459f8b56167c3f080ad0be22e2ca1a85e9264a458c6658735186117c622084590ae634bc0b693791995167e05680210fc202b417985690d22167c99286ea8b3f379430b861907fe167c3b993e708820cd42f892c30f2e10843df83970daa17b2348d3e702be1cfc9f384410e82118c33185e909061d449819163238e3e0412c812104f21a440ad47418e622d8239fd43521020cd4375473b8af61934697894702da3232389c7050e251cde0a98e3e8e6b329c4d38be28e6319244a3472f8ad23d5a396c569128d1c5e03f83e7087611f238ac15f1f091c4e3ae8f408e1f23ac6014707887e0cd49c94701866e4a52369c6d30a211bfe19b917285db10846a64231818a14ec17682eb056a268c118808e8deb232460b46f191922cfa1b2c57d06c91bae3668b3e8dc702ec0608ac88dbf1b3456446d38e0210b2367c71f16a116ae01080ac8907120c092930281c303842d5467f80fa19fa343c1f10d0d1b260fc8734862307d4188401784ce005a349d2c90d2505e621c817885970ffc165425b88d2096a1d1c4570d9109060858240852b1e3c14a4289887a0e8a12fc2b104bd014614480508373119c0dc414f88ce053a108c3e704211b260b98802848710ec12140cb8886032a361c63325051afe0f089aa8d7b078479944af889a11442278b50830315d41b240d1888a03443e540ad8ae61f9c0c080ad03ee316c5a28631095e1a5c626845505ed06063f381808cc323841c2c6490cd10606330869b03ee0604330838505e633a235dc8c9184519860c0845903ee1a5c19084191bba372c33082f7196919863c9866107410606056818105df1f845bc4181815a2dc40fb8631030228945aa4181864210646ee8b7302a6256c3c986610c621dcc2cf853f1bca18643668b33077219247a881810cd21efc2f688e307b60bba353c2b3056a1442351c34f01920572167c8c911d62ffa056c7e7015905ae33482cf02d5165e3828bea82d702f40b540ad815a1f845098ce8815b284c05684af8fc2318a056c1f7142602b436687e1184502b650980ff03ee284c39184471bba19243188669135e237c4708813114a02b43f085d0815b18c42cf87731bca14fc2f886190c361c149e4890b006a02bc3cb88ad0a0e192415e86310cc6199c2cb855b01ba12bc2f685f902fe163c0568e2b22ba457c116887b0e9a017c2d389128d3f054c649469d8c62203440888a511ca149430686688d371f846744699a2924554263913a8d274a2c0c0467d85460aa40208094821719f497f810a8b572b5c0728aac81b3500c06c410b82164f9c33e410b8cfa0084085843f03ee199c90885930ae61a4c2d5846302a612041228f8081b34c7471280d88d271a643f086928d331f8456b4693955a0bcc5844691939a39fa2cbc6492769160637b86d10e5915469148c5686a3095c1a8436f8c663fa206cd31d1bf203621a8c7a707a909b636a82a8821719f497f867d0bf20ee493e826d0aa2199c33e927d04da4d6c2fc921106de16042cb809b0be6042c1dc802101aa1a4c04d815f0d2208cc7e48fb304ee396a136c5f9242219f4333843f06de02742c0859724fa026c2f9802106a21edc3e482dd00be09b480c869086a30dbc1dc83510d2714fc3b9870d02ee1efa1a8c5f9242219f4333836f0b02165c93e809b0be600840fb83510d23057c04d869102b6396a1b7c5f90cce19f493e809b0be64844010843f03ee0ffc3dd82450f7a1f242cb858106de1604333859701361a4c03f8eaa8d27026c75586918fc202045ee436f85ba41d48388f811cfe017c1b782751779038607080e316a10e9e02f826d84da3adc13390d284db09c474f4265874e09941368e1684cb40a413290368bbf067472641338eb2118c33181b103b604cc05485de8d1f19ec34186f28d1b06cc4204225844a35548cc46878c9a20ac413467f9d1638b20bcc34702a205e20d7c155035e19a233ec67d242207dc3f38af10fc22be4509941b15420bcc56743a18a0e03941d0467da42217742ba86670b261f9c6e5867d0fc233bc6d286491fd119f60fb8a13283619d2177c81b05dd19d607e8f3d0c53)))) (q (q (ReplayFast.packedGroup 6 0x9063f38ce48303345c96b40e791d6208c40d8569030e32d2031c38f04861994031862d06f624fc149844108ca032c0568e0504820d9491281810ee614fc1ff92c301ce1ad46aa83990d1a0574005800909ce4c7c18541818c8e09540c04241815a032c1c78293048619941bd86670482083c1808d0509c617c2121c38f05264fcc23280cb015a18cc1fc818b0b3e191c8e793e70806090a2cfc241041e2e1c66380d709c605b47774293871e119406580ad035e4f9c31985510b3e191c2d58289048712d414982428b570cdc54a4293896615a45ac8455052638fa2cfcb870c9a331c2cf83e707b62f7c19b895e8aa31c1c2a8459f970e331c2cf8d048b3721cc0b54243990a2f241f682428ad30f8412144c18c8e2532121c24311d508863528220896b05cc0b78b66896705440a98ca0893b12cc25a84c0871f032c3f0838f0fce33a21c7c1f70fc2032c0568d0d26fa332c1c78b8b27ce34240b98407264a329a203c43907c245b21c7d3e7093a05cc1b7c4550ae634ba16ad1830ef61bec1ca82d523ad0c5e320877b23510c564478cfe8303060438740cb8fce032a177c3eb086211da167c433089a11da0c3c3eb12dd032e0c380ad019607dc2bd8631080e191c33488df11c2204c45d82cf11920dbc9178c1c8197061c06580ad0af61f840fb82ee85f316e423880db25ca4b5c17c8317062a1dd2177c4470c620e3c23885690c8e19a44a388df11c2204c45d836f05dd15a622186de871f18c4a19848b0cd2377446f88e1071e33ba12ac81304a90fc640f88c51219061e056818701960edc0d7836581b64b9436c86650882118c0d88e05088615b42dc92f3056a1dd47a092b70f6506be2f483b6830f07dc05680cb030e1f842bd8631264a06bc323866911c2204c1b241af8b3612120c3c0cb0c6217a412086470af61f8433488df11c2239440988bb10224f9c2d5836f161d032e0c380ad019607dc0d783f10af61934318840702de19a469788e108aa204c6068291059d101e4888c1e835f061c06581f70c6202b40d78b750af6191c33485dd11be23841c78b72835f18c4056857b0c9a06bc0b78669128e34bc4708449080e204c17282ef8886177464941af8c9a19a44a388df192a45ec14881ae819707dc05682ef01960fc62bd86310ad2191c33488df11c2204c45d83f111920dbc330456992222cea065c0ad05de11942bd8551239e193431880cb0cd115462208b7f1bbe4a8c30b876f25ee5012177c46505de15442bd84430bba18c4323866911c222ec40988df128e0dbc5ad45518af6110c3988b5c85df4fcc1ed84650c621934177816f0af634bc20384551a32110c2ee894722da321a177cab50481061e0568e99030e15ec31887e103ee19a447088130d761bc422093790aa1061e0568569030d090e0a88e3c830f3a64318818704860bbc9f387e103ee2e4433488df11c20e3e40988bb06dd090e31881ed02de19a469788df11c2101c22e845522f6204c1c78cbd04860794348438f888e377468c82e519dd061e74c848b03ee346433488df22f61cb40c3838e8e5b1f8466a4717887a4de2121c1ed1a5e117412146df8c921b7a389c17302de2d8a37ac1730efe463a371c875231d0bb6176853e8dbf1cb464a469d82a632b234dc83312560dca121c1f7048619a2348d2291b421722330d22f16710ede33284710ea24b5c95981b1088224fc9f992a7076d192e0b9857c89bf0cdc3b540cb8c62032a23cc45308f1110e22187730a7e0ee43868e3086df166417281bf02a6137a159c34d08d206c496982b308861dd41b745e5886208648e6841506e117464d883f50df6475c6aa428b8ee60a2a23cc3e708f116ae05d8c0502a650dc9f3927d17d1137e2d6840d2901124628a85ac86df0fd43b9822f233603cc08e93848487238440988eb04862d820d7d2291971032e47085e50b5502b63f380ad019606bca0d869a84030fac1f28c84835f07dc06580ad035e0b5c08580210fc22c24618844127ce137c1638d0919961c5c5f141af8fc2008410080ad08c2032c5848b8b0b0a193422093e7239e0b1c24e8d09194e06bc5f14201815a1184065832f00421f845c592c327ce42046538d0906de332a0c1c219059106064758cff1941032e2b986670196060c08580ad0b26506c34e866701ae491c77c80bd0dbd032e05680cb0cc6287c08586670b2600849f380d70ba20804248818089bf4c740c2908107f2137a0c0c2010c621f840c045d18c9607dc488459b8c62232440986608afb0f842cd4491817a3be2247c185092106063718181186d060e0658663143e02b20bfc6dd1c1205fc0c18447235a08c21aac32f238d032e05680cb06aa07b4100941b091d0d56056941b06aa0bbc1aa80cb021602b423093e70882473c163857d091e02f43f08b61028a2caa2bec631153215f42e84355815a506c065810b0cce0d542be86910d3a02f4375c0d7056d1a763f087e718451a461aa857d0c9a032c0858631015a11849f38441058e4df48e786910fc21c2434e8bc317d20dbc5e8469d817a15f434e891c8d231f8461b8c0b035e2e921aac0cb0d221f9c1aa46df81822afc3f28ac88d23032c085864b015a118422093e701ae12048e7824509e22722325c7e11591182e12682a68ba32cfc5978b171672192c0d7439f837246a2065c60b015a) (ReplayFast.packedGroup 6 0x1c7c63087d51bba0ddc5f5877d08361c2c97080f507b606aa049c01f012604046108b3d08ca48bc61a81530522305411183211871088e0b684550ca638fc1f385ab174504060498e75020211940498de50a7e4b0c30b8391065e4bcc90c4101803e04046308243021a339a080c01f1c722dda049c01f047a190c0498c21167a30240168da30c8a1d740808c1506ea48a2080c1510872190c6d1875d0882137c5d183ed020204345fc4101a16e206441684150445024e11e801f02020c0432182830126368c3ae82bf16da05441f08179103a1cba15fc6431b461d74a0287050126119408682be86eb20b44338178857f16ac15f4101847a0404180c10d0de1040611e8643003e10dc1418441280a368c26f87050eba0c04594815107da08641bc886b10da21548b782c919fe0abc5c78101169d0c063218da30eba5014382844109be024c08682bf82a210dc39a84d907da08641bc886510d645ec42a838b08220b22141cb771c720434630423d803e08f46108c2f167a302432b863911d6207c8bd92290aa2305211ec24b047a0a0c12182bf07c2332215fc43b0486332432b845524520a4e350882c85071a445c4424b8486329211ec01f0aa208061218ce68383112c219852e834f4dfc49440718caa1c943e0892110b20eac43b401f80e21c1c038801f05060434617401f80e21c1c03881a7182a2fe42268283185e10d400f81f507ca11dc442881307b204ec61a401f80e2069c60a8bf9050630bc21a8473167a007c73a8c09089a0a4a0d3c0710e0e2fe40d382911811069e0fa844d05de220c8bd90b71c0a2cf2038c4350506069c038931b0c863794321836703ea0704398407180e207340d38435050608040fa931b0c8637946968375038322146e883eb02a207041a391f884030804321807108e219940d38a130e5108060d38d2d086a0a0c6648c7103ea0f941008727059d069e0fa80710506069c321823d08d206c41258445069a47043c482c4849710d40388283034e08f40e686431ba20fac0a88239057e1cc4208840f08a22fbc10c876106e218dc43582fd10aa0e7c5f5423981e20cb41268301049608e415c91b0857f3744443881b0d1a03c4846423d83ea01c414181a70c860afc23481b1086a4a3c2268731110a204c428823d07b211141a691c10e0a0bf43bd83f51c6d0bf63f18d12847b0afc0388283034e190c6e883eb251e113439888851026220c42c82af08d210d41ec81510622070430483450fc6344c39182fd047a0ddc5f587050e16149407986e117dd1a360b38186857f381403841a79c0a4c6a038c28308e6485c15f81a71a6e1a3498d86430e62220c8bd80710dbd1a860a88347038101c632b80708d1b10d40868d3708e6485c5c4870f199118160a882190e6e3dea100cca504023324297c15105de0d1c39d41a7857e0a0c30281a72636190c8e0870b058b1c441fa82c4834f2e4c23992170d42220c442917b0dbe14bc40983d90fc6069a297c5c90a5d1816148810d08e6485c5c48ca5089e0bbc441917b0b921a5c68542bf886a0a0c15f868d0c0a39d46968473242e33241f284770e4f221440983d9245e341a302cd2d08e6485c3788605169e2db4188860906dd181669682ef110645ec188860524521c9a39dc1c111090afe2399217057e1b7a350c73105de1f8c3218ca68d1b0a4423992170de20fac23992170de20a0c35081510f2a4a8c1bb868d07f60cec11a901f04321364594468d8d1a481a378c6f116bd1a365f587710d191a862399217171238e463845478d422e042a34729842a14341bb80fb25c916be43688b50b5d1a367a887be873f1c148e6437586ce11dc3f1868c858b1dcc1a680f3073d0afe71c928e8383219c40981c1037a0dc41ba8609058a0afc089470381ca1c8c4838b7d252d136671c8bb2821b11bc1bb84d90222106c394810d0e06023a394c76924151366340872909b11cde864902082031dc408047359c7231ea398c2ef0fc63794658472f8ff606aa393ce3918a91c3e1f28477110645ec6b746f19c723122141c6f10c721c1c0fa84350e1e381450992e5182a30e43be844b07ca05cc1418c09245e45b461a470f886a2cf4227870f182a0f940fa8477062222146048813245e0f6461a470f85221a5c60486bd18711c1e3f18c3c8de307d412146df8fc62e5a038c07123f1158628387c10c72055c2cc85f110f2207c45c88af0956158428c85ac8db318e445d8491892221e235dd23b0be633b22d9c46f0b650be622381b105f11a6e32b80e509fd16ce2d9861728261f6c393856c8d23090c59e468da59632c2330cc150d9a3152320c0c11841174e3fb85d28be3193ca0c45b9888a05622cfd1cb0b3215222a5c7090c7210ec06093dd10ae220412e413382660c1a271c467049a0fec079927687ef1a6c4aa43e3889a0f8c23b4381868642421bdcd5f24750dbe22683dd068e0fdc16742fb81b64b940d882fa86a74a04824430b8bee0c1a180c32d0a95090e384863904850a4e1ee8d60808f0e0402342558562119c1a942439192030441288a904b9039e3c987b880c707dc1c780cb015a018c120824304aa11c4972877d0fce18cc65a817301ce3244917844319c6306c48688cf19fd095603187e7019618cc0568241071e090c25a8cb506de2dc2121cb7f0c8a0a443f3894d1921)) (q (ReplayFast.packedGroup 6 0x4de45b640bf83c2012a049c7091cc902469be801880ef458c00c405d8032012c07c868503c22d3c2a58b88803f1eb43e34019803e024c00c8cf500ba32ec22b8077192e024450f82d71aae191467881670efe1c7c05f87d48123007c03b8c9718c2024408040bf924e1fdc8c7814e8123308421d864102aa18e442b916f038a48bc2504077803e017465d801919ea024c1f0834701f6007c02e8cbb068e0f846108437003233d422b87c1012631841578721228a33c4331807719ce190c95f887701ba21948bf8179083221ba03bcc21055e1f043848c210c82493a02ec09300ba11144d88077143e0ae430b91c1058a111438c87790ba101de02e834d012611144d8801f003233d4a1a8cf108d21f040d88c2118c20fd473a844519ce0b5428381550c7233b42f8884e80bb007c00c8cf501261c7ca1a8cf1073a308464b80bf19ce190c0a8805d01e2287c6ab862102fa031c11c8bd70a8e086403b85ff1e06337c2b784b10106017c7c894771d2101de0af8f971e4601dc3018f910b12429a02ec01f192e024c025801919ea054438f943501fe02442cb801f0032012c049943519ea325c05f8ce702a203fc38f8c2118c202443b8845b055e190c1ce84690f8203a40be80c70282187c312917f01ba03b402e84a310b61504089812522250506025801f1842024c00c8cf5192e02fc6738c6101fe50d40a8871f01221dc40748cf1052a17fc7818cdf0ade12c48a4914f21fe04b4299870b0e220cec765808f07f60694376867e81d3116c15784370e3e11a43e081d701ba01740b192bf10b61df41a2811307a6444c1fd833a8123057c7d5833b0c060fec0488fb7034a397a05fcc21192e10dc38485070ad619040a8863922c9006604981b1003e199423881cd25664b5c3a880e9003202fc509814082ab10eca004141888a03746308c2119e20634273864f029629740aa8ab1254e339c37d850d0c86459a05fc01f0126006495980dd039a31846108e75286a339c678864f02a900660e68c610e463084157843b25ae059c95980dd192e05447028cbb08a60f841a39297257e216c42e86090c221f0c3e2881310ce21c40a081c502f20dc41d780bf016a1a9400c415588761c2406084ff238a4f72049d2170097012c049801f1842118c1aa804b0126007c61080f9187a1c7c2318bf901fe4df460a81550372302437f8ba301b208fc81c41b98e3e05441f08f85048a415a0aacc15187a30e40b9837327ce473c4938c351812206c2be404b8126012c9928154835731fc66b823f17dd05560258e75003e0802080ce7519cd012e049804b0882118c0808643023b4e1c24041018126012c9f3930901f203fc0dc823702be05446ce40f980420eda025c093003e325c02580f108da090c673810d19ea03e465d83e1068e1c7c8a28cf11c12059c2f9840719d903e600f8c970126012c1218ce702a2043411c8bd7043204043218a1f1aae0e74310817d077a031c2a38f75253a00fc07c4101803e325c049804b0486339c086823917ae0fb430240fb85ae33c438f91448097007c64b84370126318415786cd19ce012c65d834708a6254c0bc875d01f633d43e0819110ee33c440f86ba81f7190c97283770f8e1c2c07d404b803e325c04981511c0a33d407f871f00960fec5eb833b04323eac86490a08097007c0498e0519ea325c630871f01fe054415784370202116c3e0846901ba03a40b192bf0efa0d141e9811d1f0a415c025835d205504062348c9702a2075c7c29057253a057c025877120560da484140f5a0561b2c8144093803e024c07a8c21167a30f4220810127ce0ffc61a8155182a37f44168813037e4fd400f8c2102aa30540b6853f1bca190c1c88c2f27ce30d40a9877307fe30f432c87c108822fe4949872104222e8c19b85ab059610841da83970db2401c2d3901a82ab0ffc22f834d0521040661e801f18423024080832f08c242042d58c15042e2e8a080cc09003e30845fc93e706f630d207ac0f5261204045a781551bca190c3668b8882ab024c0808b97169e1c8407a8b5f27ce2e3c0aa80ff0e29040607a810103560cbc0dd41ab8202024c0d580f527ce37943218237052637f44168813050508de63f86cd1a1d04060d580f50882024c080832f08c208dc9f385ab08fe09e40af83db047a190c3e5875d0496322c65583151bf9092e6c48bcf1a562f9a11ec23d1b12092a11bc44119ae32c41f08347046e190c9f38d1306061f2a11bc2431a1d040607a8093020208dc9f3815f0de203fc38f81511f550a4e3308cc8846f040407a844101260cdc13c86f101fe1c7c11b84d8852311042d58d66850733fc4648d068203024c080423d84862f82111c3ed1f6d06e665286cd189106ae9be80f4820338e463f40f58126007c5bb8cf501ea040465d8dfd105a204c67f814fa45e33b2080c0f5088a007c0498cf516ee0d34080814f19e21e6c1fa877303720c5c30a414f888a30ac4168813029e23240888ce681eb007c0498cf516ee117464b843701ea32ec1f082931bf903d600f8c97012633d45bb80f502a21e6c080824319ce0ddc0d58bd7046a08647ba85f302bd06ae321846707f60cb412683d108361f2c08886ed1b0d040671c8c6081eb325c5bb865908ba33c40b78c2b105a20bc4198813103624ac0a888c919fe339c67687711c72) (q (ReplayFast.packedGroup 6 0x1f9c06281f70cca2dfc238832117fe0cfc05c92b325ae3bd42739290818b0314908838e818b03cc08c87e1018904663f08ae482271d6484841098fc23262080c5551a7503ce6f2864300c503c6283939481d7247c48540c58812302a05fc5750709024e2278092813f10543b0409383d62902048cecb1dae131c7614079824a4aca025c00b001219ca023c00b292901060a19256803300649088019088e010402581b100f20ac4194849501e211b401e8d27013e0c646bf80c9018a1b7412780750a76042402386171c3101e602580190bd200640258041017e0acc6f8922f1bca18b417d80eb00f2024c97380f302263e6408093c5012233d2089c4a102a60bf2079c0190082012c17d92e7017e0acc6f8922f01d6024c93280791bca185c29f8773088e0b741cd83450842076c0b3936f01d620ec23c8871110e03cc67a8ced0e42054c07f8f9e81e710d40fa847680f300640258041056602fc6f8922f05f603ac6f2862d1c520534812825924ca024c07990cb24d201e4080c367020103ce05f80190082012c15982fb1be248bc075809324ca409412c814d1bca18b429f81b105a60b7407983870892040403ccce719ea01e43908c6080f348bc6768cf5204a14fc3868de50c2e186471480f919e205dc2fc8cdf0106126c99a8079047648b203cc5ed0f7a1a4c03c909281f303e44668372820310d40fa932f08ed024e049926481e70064020853f05ba02fc02582fb24ca0acc917902504b237c40758de50c2e1dcc22383951c2a0d3c0ed815d24ae063401f837d0bf2178c2c0858f074e024c86890d7284a124a049c1ab047e47c2025c01900960cd499d80408097024c020801900960ac4194922f01e637c43b9810081e70064020804b01260ca4079922f1aba48842058113197633b467a816d02a6196471f4113881647e40b681130bea3f52089c43508ee3de4441815322f637f46894101a332100499086a311cd03ce2d980188097024c0208019017e1774910804b1aba37c420580eb01e610d423b8883110a45ec4098dfd07b2344a025d2210bba37c4221804b089204045bb8b4f16522e3c21a83d910420f8a080c16d0202054c32b8e3e820331dc1798d0681e7318467a821117ad03ae8fc8cba817f010400c83330ee6100499088e7044a0d3c06487a28127010400c80930652084c85480ef0411024e020834d0032111c291877307ea0a2c8cd822f0bba14fc1cb815d0e1a005407987bf13b60f52020c01900820cd4184801900820cd42f493e702be02fc6528c4916be024c17940bfa102012c9f38151072603fc0758091169e02fc63b83fd1bf902463908faa8097024402540eb98fe343c46082f3172d012e62a811316d9010600c804b05620ca40208c9719ce18e42d98cf501d6084c65d83e1068e040424a846d0e360c648a2817f19e104065bb922124ce37f2075c0dd01e22ddc910926722f9010602580190b66374400c804b0b66010419482b101d606c424a80f108da00f418c817f060a355a075d1f9244217743f18b971a2605b4203404180320ca415884470426119c07880eb01de4884104825523f60314012823105ce010412b8227235e1b4470092588097012c64b810119760d1c1f08ce718c200640a8811919ea1c848a28cf101fe15ac08e85dd02bd04767e585f90b1d046600c82f902322dda025c101009604720a0c6a70c55047664583e51a5a00640fa843508ee221440982e50bba32aa025c1f507d6040400c85dd00961014199835e82270bcc66441018032111c08087c1023a044c6308c9719ce2ddc390846902a218e4a1a865519e2141c2ee8ced0ac24a6c06e875d078a45fa08ec1c7022631846738119a4420bca089c7e30203044c0808cf51c0a2dda080c019088e04046ee8e05171e2e245af8b4f0c6a113418841019a1e32c463f844d0201044e00c8447022633d46308c9719ce377434b8ddf08b233b467886570eba18d40b780e50ce2394c0e941138032111c0f5844f0232377434b8113121e20b48bd8813110610d417282ef1955046663f82f31a1d044e32b8c7b074a342a080c6390621012e0af804b02323dea07cc6510de903a620d83ce81b3193c2cf40778ca20e8c3bf81730dc5012e0af81511ef50066025801900ee0ffc22091cf0ee60bb2048c1e116d9017602e81a500e3066c738405d9d7606647fe404b80324c2400c804b00ba302434280f902a203fc6c88c3d26fa30541a383e1228a30e48b18c1508c62fe45d180d9047e435c1228f9e80bb0064038846300ba190c220811c80e30064220804b012602449f3916302be09e46c480708123012c00c805d012602443218441066e2a8c9f3815f0202008407f8d9101d201c2080c18b0ff601c40a882191ecd03ee22a8702818f149442d40bf83c22d3a02ec01926120172049c1e116bd01c60f08b2880bb0064220805d017e118c07f8d9100ee01c46048c2f187a2e8c1f6856b26fa30541a38151228a30e49f3848302be3f2a038c07700ba006407f937d00e2312462a8c7117660544060809280e34df40638071194a332440b8be080e3031c9be883b055e364422093e702be09e407d843b02aa01c442740fb99162f3c074c15104323e5a063c54b1a1d02fe02e8019088202fc59e8b5f169e2e245cb8437055e1c248b18b2904320b24427885902ca) (ReplayFast.packedGroup 6 0x81600f8ab883f7007c58a41f7803e340a0e5c01f15fd037e1f2816d089e037c0e541f199fa1f8c66d41e79f763f242638fc283a707d40f0856b16e10746258856f229106fe32787d5124e24a43fb87f9046e173206ac56f01a906be0f081be82eb1dfc1f38ffe82cb10d496f83d8823304640a6414f8c7e05d20a6c46f253d04662ce94148217007c57b8aed07ba2b8a084c64f0b323caa080d0e721c2131c87140f38d5e4c0200cc01f003103c631e897481d71c245b840e3a5820a8a065c53524b5019600f806515a9031600f8064817f007c0328af6815b11c470284470b664b943c580ac817b059455340ad8cca046200fc7e701d602b408487e7015a032c07180bd1cea14fc382801f0b66306c0e881fb017d007e06580ad01d6007c0628d33035d02f607180bd015a03ac5aa8bff0b660312071c0e3003e0af473a80d70196161433381fb01720ada071c0cb017a02b4075814d16a9032e05e80ad003e199c0718aa10c6639d4917853f05f6284c5788af30e0a2afc06b80d30c9215ec2c980c11ab603c205ec7e701d602f40568108817b15cc07987e7015a03ac08581f10202071c0d78c910b662ffc05e80ca821703cc07141019cea071c056810d01c607c43f381ae81c702b4075801f0fce2b62065c01f0cce07c415e86ea815b03cc0a79211071e03ac065814f2422161400f810b015a199c9f385b306ca12b408080fd0c92164c5ad8b5d16b2038c28385210b3235c443e414f819615d4065814f03ce209440880ad03a603ac0fb8441018a0b1c11d87e1181602e4a1b41d381d61f845b0414f8472008406580ad01d603145978b5d0b0a053a065c0ad01d6007c54e87e1018a2b9408680ca815b074c056858501d618cc34392ff020102b60e980eb015a1f842c28997181502b605681d303e203ac9be810d0aea265c5fe828f180502b69f381d301d6040405687e10b0a32b4317868683cf03aca1887e11815074e22080eb003e1f8457281e726a6074c0808327021a2af41218adc83a703ac00f81e703a62af490882f315b9074e0f38e38819703ac00f80cb15b9074605d8c1a817f18c44858a61017d00b61ee802c829f191c0a741cd81b62a5c37e8e05142611c43328643042906be00f86670b0a03f431482270b26484419f8f3482cb038c5a5411d88ca0fe4951879521024de41879176815b007c2209353067a100c9f940638b360f7c244402d886242f200fc01f22c6007c08e809d023a007c03180ad035e00b419a832f01e608ec220864303ee09e43e587b726fa05920d7c1f7003e110403180ad0c861f2c1ad93e702be00b40d786330f7612042318edd0f6e054473b8f83102623843a48668835f07dc00f937d2612110403180ad0c861f2c1ad921106ee08d408e87b702cb4a8459b8264823b007c220806304ae02b2031c02d003e047422093e701e6018c1c7864309761f2c2d0875d104621a40bc872d2422137c2428205086e08641f6837880c71f84657402d803e04740108063035e043473a802d242207dc322894d180e040471c8b5c803f1f9c00f80eb0211007e075801f01e60c8420c8ddd1926284c5aa8697190215cc0b240eb83ee18cc2d0881311c219240e8401f8fce047424580eb021a484462f8c1f0e4607dc00f896516e903ae08e848b048203ac62f85b3039a307c0e9824281d709540758c1e84ab0be45ba81d305e5047608e930904aa1f9c26081098212018a12ac11d04730434031411d84b203cc08e844127ce095408080c503ee1f846568b6100c6054c22c864310de08e212ac11d08824de408e93e704b21f84220806303ee09543218cd110de0d8212cc11d088209649f9425583ee095212cc06304af190c9c342558c66091208ec64701e61f9c3f0811d129a326208ec1f70fce03cc00f811d0c8e2534080411d823a13045aa8e3917fd007e972879101b6018c9798643003d094671c8c5c82ab106c75040eb8182055438480ea849f054434f424b8ba622c2122c1730ad108f6039812e84771f845e142398c5e3cea11bc60f0ab5042673a810883af0d1c0eb4231887226fa0c3c1f5030d084632b8e6683db0fec108416583da0592117c67b09c500f60d8803c8197144c0654227820619d2110c4ef04a100de01b8220841310dc10c8208844b0fa42f2421188de1e546cd420987be49c2100c7230d9d07f68e58d7702a9074e0f381d283af0f7c3cc41d383fa2dd20ddd1210b9644b20b2c45502c9053e0a786c28373144496641ab8f6e0e620bfc1970bbd05de33d86770f51059631782f682c74f9c568410181e6058c0628b4127ce31143f08c4b0042311c2cc816f0c5e07b432685730cd234bc46f88e1082645ec4628879020223b20b1c0f30fce30fa09dc5cb001d031606287e70276059406287e7027630fc14c8162827739d4992813a82cb032c62141638fc2312a0a7c8b3286104ee0658c5a818b053c062813b02c602b40d74163829e0a6409dc14f01e61f9c0b18a131c0a0c4c09d8c9519024b942178c9302e61df41f8860682c7032c648414f829e031407980ff22c60e3c3f08bc303ee15cc391904920e616240968c9f01063a120a7c0f30fce04220a6c63303f616146c98904818b031408ed21100c504660d88a97056a0d62062c0c50cca03cc3f3811915b200b40314119818a1994031802d01e6))))) (q (q (q (ReplayFast.packedGroup 6 0xaf47518ebb0342397c0a1815d02be03241168e451d2e146469f4059806a0ca407f80470666016c02c80a103a2163415d41d180ba130c0e887b1271a09ac75d81a11cbe1edc2fe85f7028605740af9025031a08b4971426b834a1324893405986520ccc02380ff006a016c15e826b1da20a4486d819f1f96016426184c91e06452202cc05902060aec2fd923d126e017a135c035065203fc0238333066a030e092858d018609ac15dc0f90b6109ae3de81d1a04e0242061c1d908d616c404187bd14b1016e9ad805b012247f403a87bd00b9016e02d9253052204942c691fe80b701749b783c900b6028676881a52255016e092858d0a3500d619480ff008e0ccc15e810320c636f405080c320ae00d4839812d024a16347428f431e06015483684c903a240e49b7807507860f248fe84ed254209aa01ad0571b7a0ccc19482bd020600d474284d303a240e49ad936f00ea0f0c1e491fd20da13b4950805b04d747cc81541d1805e0af402c826b010a47cc400902b237e0b6c16e8efd246241fa01ac1030069030e0508047065203fc8318333066a0af408180c320e6074401ac127024200d20e8c32901fe0cd419980470142030c83190731d0a134c2fe81d10c0203e20e8c1d11f0a18042fb82ba81870f6c07f812d024a16340619027058a07442fe85f71f0a0aee1df823283a307441df83f50bde17d2061d0c508d2456420240a1808e0ca407f9063057a3f84050905705760b4c0928f068143040c0ce8e85025a049c0909073006b3bf47a180350a320284061880711223d3483d8e9305150b4e19480ff1fc2011c83182bb025a163474287bd05a641ec26a85fd0bee057c1fa8cc085770ca407f90730f7a1d2483d422189d6373a023c6010bfa011a025cffb03263ed2023c221008e049c02182bb094d011e11082ed065217f402384a724b6012a110c58b0cda17f411042ed9f5217f417682f78c021292176c677029d01062df804085cf17f4300924500964c8a16bc41908450a6601192ae80af015c14c42d59fbe06547c142d39fc206547c242cb9cae396c2688e5c858b15343de934084d312d40b68b8682631adc13440cd8e3e1c8c63940478b1603347d48131008e0aea160c71f0e46318a0a0c42b028100e69e884a710c600e215fc61b244d0aee31e8d391b2e18849e942b98cbe0b040b182bb0b21045621a8114856f46f49b486db0f710ac609192b2837f1dfc0df409181220ac426784c9227d0ac68a684d5226d03e600c80f9031e006407c92b30cbe11c45098fa90fba138431f821481f303e43f181f18032042407c844d02c63ea42fe8cfb03e2456431a8311193d03e600c81630212338439080f908d250d48628cdd01ba19441258cd922b217f4647856119b5092e7d4801881f30064084816319c21c84659822919ba03e49e542298bee00620e8c5fd02bd0426084816388c61fb432f91c7024a0b02084c163021245c42fe8c790fc631720b1c5fd25ae059c95980dd0bee04248b88c750c9e0ac4636856b0a0e08a40b192e50aba1df4125410983a20adc08485f722e21f8c63e42b7821207448b892d702ce284c0c78c5307ca10d40fa916c8563162c8fa41098b32074408482b1056e1f8c2c6917118d6126c17842b783a216643278109056215ac0fa83d91b6e1522084c1d128224acc06e864f0212036c38d90d5056e22ba084c58b0b1a4b5c0b3917118ca042446382b790260f62158d17105623ea463942b18fc607468b8865f056211a4a1a81db218a317c06e818f18c603fc3e0871f056e316c2c5860118b23c0c0e842b78b32193c31a850710fa4352158d171189a0adc96b8c630e3e03e415842b7a2b245c462685a5187e0f8415b8c63256618fca088fa925ca1634813822102461ed43d8899d18b10ade8b88c4d187e01dc158c5f718bd08a68b886010bfa319a0b1c4b118e90196083806508824af4099c32f064e11ec06281330e0a121c15841338f760cbc19380c5046a081423d83ff046e0fe414181511cca030478f825880cb006403241118afe0ec2083c32b066e0194088832b02c60cdc0998a9b020e02e49df8a9b01fe08040f98efc820f0cac19b81330fa24efc95281630662041c06b853d153603fc10085770bee18043db8b470d3202046e78ed082c70cac19b84410452045c0f485f722b24efc56b8acd02c62b2c156c077041d08a69df832b066e08a456b871f277e2b5c2208117159a0fdc2fb820e845304443e88705087602e46ec8a35082208a2088c33706620cac55d8441277e1f445fd80ff0aee1c7c32a8133165a171407e845d055a3d7c5fa858723de2fcc7ae81110dda078c7b084d50bc104ce31f8132855b4efc5fd8abb03d20ab2099c1330fd90ad610182b51c3a398a15ac1a3246e3d92113cbab0b1a089a158c7d104b21c2411a42999af235ec69481951b190a5606287e303f50a4e02e905685233b440cc901084db46f43b3826c821f099c81c8263021e0a3e3a3907e84e313e40219322821f043c4239048821f41242808e8509ea418c26187bd0f6e1ec482b9083001e09c43a6902b06d6043c7c2428b8a9e41b200fc01f1b210a0e00f8aec84f3007c56a4265803e2bda12cc01f160d095e00f8cc284ab007c5864241803e2e3a11dc01f155508e600f8cde846f007c5714235803e2b1a113c01f1765) (ReplayFast.packedGroup 6 0x45c400c402185f602b200fc10b050602c405f801f04ca491c21a844b07ca05942d98d2304f1007e0858283016202fc231801f046e07941ff8279051207ec3908e0b076608141f3823f01fe435a00fc0b1087e02fc231810b003e199401091750301007e05f80b102160a0c0a8835b08c6486c9f391c7040a057c97f80650766007c07f823f1f3d042e08580bf1c0a07ec05883f908d20acc90d908127ce08dc102832702be13c438f80ff0445042e05f8e0502c902c605f80b11c0a4df40b240b1817e042c2318441238e120405881330679042e08e8283046a02fc132810b0896491c0b286c104b204340e6411d817e04749929246823b047473a82588243116c0d387d4823b090c11a410f847e0f7c9d240bf8476498405f8259021e0594086921104f238e411a410f888239d49f3937d046e095478f8247050502fe08e9261047618e4090820f0ca6172435e882d046e204c05f829504ca4f9c12a810f035d02fe144922f017e0f6412a4121a4c208ec090941b05e609e2090c23b24c204840b2c29504c9048631c937d00420a0c0fd8dfd105a204c46488eb046a389c11b411d8476116422a844f08ba09e41418265023a07ea087c6391176204c17281530b321034248410981ae3b8a07ad2d700de4aca073c28d0639033613e853710c502ae055842c800b00140bc40c984d212d466340c3831608cc2d88cc11ec9028631f801881230af405c8aae811b07d4579407ba1ca410c0d08fa680f312946a78a6480ab07d40b24047a22e44842648eb6806b1c4413f401780320ca419a8017006a011c0134035806a011c00b40358652005c01a805504020cd416084af07de18042fb84930a86020c0b781ad0b9100d600b8333066a011c2358034808f1c8c08440358bfa0cd41948333002e00d40238055040218fc22393cf22b21f342fb875d02be056c90882df0a863df46be8ee3019a194c28a851d0fc64a6c5f44055802e1c6c3dc8791029d00d63918ba8804f07840fa87231689005e300802705760ccc00b80550652356401a865d008e17f469c941106660cd4096807908d601640f0808300ea126c3748ec080eb07d45b94055804e005c32e8047066a015407380db1a72074c30082bb056e0244096869880ab005c3d887b8806b18043654027802e281400b865d008e0ccc19480351b5e418c82e8d59025a04942c5858d00f21b2c73d8f3920be0154013854d23d6175c33694410119009e03d802680ab36bc13a827704de408c82780c9206500d600b9411065200d49988d59002e0ccc081812d025604942c5858d00f21b2c02a80750142030c5ed802704ee3cdc31f80f1888e4e1a061c0350b16163400b807906523564998812d06661b2c081812b024a015403a80a1066a01ec13a827704de030c7788d4b1de63bdc064c2d105b20eec9e240c38b1a147428a80c3168e2dbc336844d062237945ab40c384223164227831122b23102050c3291ab20ccc3658125025604b47218e47004e147c74182dd1ad6295403dc22705e62c8203ac4d50b0634a48f586db23021bf404740558d963a0477d8f3f00aa01d42c140558d963a0402a82bd004e147c83c82dd1ad603d452a91f280eb47ac48a8f030bde409416a4035802e1974194810320e604b409581250b16163403c8e851dfa3d0c01a84d520f61ec43eb403580aa0af4013851f20fe0b7481591f304ce09d481c884720f5009e63280e516f5005e023832901fe005c31086450cb6197c0508075004e19ac8394027808e005c31080a10186009c01a832901fe191432d865f00ea3a1415e807b20560b74147407b89a601ec087827520f5030e00b86450cb6197c0238621014201d4013832901fe030c83985170a3241fc16f8efc818719ac00b4075866a01d402cc1e100b102862c580f080eb0cd40f081f516ea141c19a8b790f8218e42239159279e3774127875d25362dca01ac601006901660fa8b70806b011c00b812d0242009c32d832901fe373c01a907305163d0a01ac65b1b9e04b419480ff06660aec01a86990f6e4f3a01ac4d1098a01640649126804f005c32f865b065203fc0238333066a418c23580271d8604b4090913b1eba18046e7854f226d009e0cf819901063efc80382bb251a17ec8124017865203fc0238333066a00d400b8075223a009c89d812d018501d60d0819b034a3efc80380751d85009e00b8035065203fc0238333057a040c0508ec3033e06647df900724a6050c86c81d1057617ec91e815f02ba42d41ad802704ce087434541d18986133478191368143005c01a832901fe011c30082bb014244dc26587bd227d0286261805b8bee373a00bc035065203fc1998017025a016c05086010576134426280c922623a4c89340c98342066c06490c31f9e3a4c7e340c9a02e3a4c80640a1a25606840cd8fcb202201d60a1803f218617ec0ae405b802e04b401a832901fe011c02d85f70c020aec6e787bd0d31016e00b8035065203fc19986010576134426280591d26373c03693350bc63f3c0c9901680b31ef48a64017806a0ca407f8059002e016c30082ba80b7134426987bd1dad005e02e80170986134c2628f031d95005e02e8567008e0ccc19482bb0bf6005c9ad807523fa140a00bc05d0206016c0cf81a51f6e435c0a1815d02be03241168f15215a146400b405b80ba)) (q (ReplayFast.packedGroup 6 0x19ac3e687cb0e0a1c3401580a90c5616ec91991df0b46051c0bf40f1814203c2054c2c30a2202a409740f78142005c2239387013903760af8e0d02824662023c0470009035e100816f0a8501e622380a1270e00648ac85dd2422111c2fb93cf0772053c00b80790f6e005c17b815f01ba23e430080051b9e035c0d640dd82be0374300800480f3006405086ed0bee4564300815f000a01e406e8dcf04d9037e2bc800481bb042c2598579144d035e6a4815a81ab00140d6891b14f103169078131095100b6050863f0059030e2fb8c2c817f031400c801e817737cc00240ad8d664912048c4b10009011e02394251d66133488a40838106001201ec50301aa0012016c0c5003d008624d800581ee008401680ad000a08e2010c02d015a08e42fe802d015a08e40108ce12422306431f865d19b618dc69c866f15de0a942b380b90b72323c25588251022249405c802d015a08e44828a3501ba43145b74021805a02b411c85fd015a00b40488cdd19b608e401e802100ee079201ec02d015a02ec4928239007a2dbc32f8cdb0c6e2bbc23490c501ba18fc00292110cde30642b38904807b02b401680bb15de078c0e3823922b216f440f917b007902ee056802d01f22dbc2d8823922b203dc2de881f22f630aca1140ad81760c2c05d818508824f9c0af93790bee030a048c5f7017500f601685b124ba2dba016c135005a03e404880ba805b1f8c05d81e70176063c0109159007a2b6c05f802d110e206c05d84730bfa17dc57e864b01a500f605d9159031e008406b803d017e11cc2fb827b01a6037c1f28173021236fc0568b7b031616442bf8ff8821302ec0c7802122b209ec1f285fd007a11cc908833f02be08cc7d040d7807a035c5a38471017e02ec23992e50f261e540ac85fd01a6008421781d118cd035e05d81c70123063c13d85f701ad00f601e8135021a024201ec133026a11bc05d8109089e00f42c58115018216e464d81bd19ee18dc18841bd826a11bc05d81330b1616e464d803d021210cc1f585ef012633e208ac0bb0266162c09a846f0212113c05f81bd0c7216e408a8c9a837b02ec099858b026a11bc084844f007a02fc7708813110a090c2dc82ef193504ce09a94110175024601e80bf048600f415e8109089e02fc57d80911bb1042601e87e3021202ec5c19171160202e40e680bf22b2327c0998145091e2f72084c1bd021202ea0dec03d017e04341218b7a807b00f409ac1f1017500f601e80bf0176197423787db0efa04d40e591592836063c60081bd184d072e05d846f050106f61e08020826b02ec1408b34807b00f409a4185a2b202ea01ec0bb088e48449e68771007904d605d87e3185204262fe810d007903de2fe80ba81af02fc010818b19822a3205fc5b101f211cc49240bb803203140e54005807a16c48ac823302be02ec66d8c9d19ee4a9431c8004817718dc05d80bf01ae2dbc62c86bf2845035e2d88637254a00163ae800526fa008205fc5b122b2326c5ab82f3188102ee8ac80bb191e110498482c725fe024406b81d31776026c54340bb8c6e16c491d8823117a02ec9e792ff0eba19c4a1140bb81761f44952844126120b1c1c8876f0ed2024406b86f3011e3bac37b873d1dd902ee2d88cd90486306201ed159061608cc0af80bf191e336c66c81bd01f218d40f983cb0176208c45e80f718b2042418581bd03e6456464793cf029e00f43ae8345000a19c44c4802119ba0f6c0c2835081ef0c2c0de81f322b2323c1e58823117a209440880bb0c6a07f42728c1901ba4f3c3ae80050ce2008498e8cdc817f45640af82330fc603e407b8cfd039a33ec64f8b010c6a1b2418880dd263a02fa07bc63f031e03dc09a80210122035c1f28ee883e31f8c0f3c5f7039907968ac87e3191d074e8ac8ada839b073468081f70c7e456464f81510872074c67e863705ca0d8412288251046204c3ae802110aa206c4348885254a4f3c96887cb19c230a4382841b07d6061c167822502ce31ac1b18bdc83a717f40fb41d182e60f948b641cd83ee16c40e6830719c107362d881ff03e22c020dec0f915dd004e8de86830d02004a0d7cb69005a2d6a0d6c2cb035a3eec26b8fbc835b13542698fc88027477400980150f5505fe10182b5033605fa0d3cf7f1e4215647c2418182de05b45e6417987ce32020b2d11f1f5e44547fa85cb0975042e08581e6823b2f0c1f58bd88217042c7e284c51f79042e265810a823307845ba410b89a23ee2048c09128c9008601082bb004203e45b282570216197469c8cbf05e6313c17f84470486303a085c10b281e32ca085c119197e00849848c4f01f216c4085411984ae008431e858b023216c498a93090bee34e40c58cc11c82124c7f041198042058c12b402195ce07cc0108cb304ae1f443828ae70232484497f8cbf0572313c31c80bb0afe12645b2411995ce303c05c80211966095c9df8cc506162d942ab8dd88043503c08c8c0f023a0084627810d048632fa010c119181e00845b2811d1c7104660108b6504ae04745739211029e0ee465f857f0fc6331432e81190f220e84627402184ae04748ac8c8315ce04cc6078021281d04ce0a88431017206f408a88250822461c05f8855059a0464382876f25a104760fc8ae682170bcc5b240bf8896114466240b1a2061d243a3910680cb) (q (ReplayFast.packedGroup 6 0x4aec021805107ae01b48518099211242943a68263044201fc84e86c50b8e178c7f28061075a245a035c07f213a01ac84b81c101ca4262035c06b01f23f9c7f240f98086006490140e59fce038e7818fe480d70f6c03f909d01c6017c80f806b033606847f28f8d273e430c84b82a303824b0484c406ba13a162c04d82a300d64b0404a90990086070484b40e380fe42740e981cb212e4264021806d01c6026203fc07f213203947468501017e03e402f81bd212e492c0ad80431f1a17bc09e90910236407c0db8f0081f3039474687bd212a02fc80f8501033606847f28f8d028600fc1c68123021217bc91640e581ca017c03f909909f6071c84b939b1e02492c7c681b7203d039603f9099039a031e30080be81870024991407f89d21b543db80bf00fe04fc968407f9d2613a43de92c1054101766e78d53026d00ce02e82931d0a06747f04005802e0cdc09380bf0c024efc18585f7065e03fc0a092a522221f4438285fd26fa01fc01980f9018e1c8c0f2865701ca03ec083869b1ba6184c99b8ba10186001411f858b0006436c36b9154820f0394391834708a622c445b8871106a1ff485b8565021e2e8207dc6570b3205ec04881ef120d031e2298723018e041c0f280fa820f2cec40b8b2681f702440df40c788a62cfc59582af043205ac1ef8dd7018d03e607c8b1b16c22d740888b2e81f303e460589b7180d03e60f2872303be03ec42c8bbf11fa00143a54033a2221c8c0198b5319122ff407281e50122041c0ef403380662cc45b58b1d0122001410c90bb1e4e431a019c1e501ca00cc5cc8c13000a02443a5890301f100ce072865708b20abc21b81df2286216c43086130a12142c428820b0fd222ac9ee818305920d2c1a480f900662f3410d849c80ff005c19b80bf254a44449df832f01fe0c2c093807f02561c8c6088bcb190e079407282191eaa049402f412b825a04ac4db8ca8825b344407d8c3682571c840958b9f03ae30ca095c191102e2f92093c0bf277e02fc19b832f002e049c5da8bfb0bfa4a940a085f726fa31e43ae8c4b18fa315c31b81570b3216bc1044127824e056405f8601065e005c59685f726fa11745fb8bf103ca024438f81be824f056419b832f017e04b4093814126fa04ac2c58bad1886314410b8b4882574a943b7937d0bee110431f82bf03160b9c9c387ad238631bc5d6817518a1049e05f8601066e0cbc00b8127025617dc2fe863f08824a943e8814126fa4e1c3ae87b722221e1c0fd837d16322ec45d78145174d04b605f8601066e005c289870901be03040968127025617dc2fe925b0fa20e4409f91bd007904b60ac80bf065e005c0c283910c7e17f422092a50ed205042fb937d25261ea40af818b039e04b49c3817e830b0cbc38f80ff1e3905160f08360824317f430093d082230abc11f8120821b008405c410790c222ac07c40bd8102398a041c08308f902e605c8b73017a2e449df8240817b02e45b9807f0806090404e810706622ce415781410bee4df45ad8b8d16d210dc49640b980c62a9c12080bd170a0bd4409888501721f8c5c8818f028206ba05ec7e3172209049088b3900c607c405c818f02020504086818516d22e345ad8b4b017a03f40488d6d06dd02e603181f9154d01fe0318aa7164a01fc05c81f3028248445ad8b850872044205ccb251672018c553814116b607cc05c814480c707f45b981ff00c64df45b441ff83fa07fa031c1fd16e64c240318b4b1722012c59c814116b6205c59241fd83fa018e0258b3900c62dcc120818f16d2050409a8b5a80c709040c78b6900962ce40a08b5b243e3c3c8b193090e361df45928063169507fe8b18b7283fb1f8c5c841218c9e1c943bf812083f74d6c8a88b37007907de49088590bd621da0f8c587282102162618084800b1ba400241e789aa00120f2c56f0009078e269800483a7134400241d1899e00120e6c4cd0009072e2658004838f132400241c1898e00120dec4c5000906e626b800482eb05cc0ba41ad83ea07420c1c437030504d60fa8134830b040415b41658d1208ba068c02d01a1058e2f3855282b71ab4138415982c600620a7c5b9017d05068ac80be826b0f940e0413387de0fac1f28bb6822b012c38c410b9a221f8c67541018bee02fa07cc5630c1a157a07bd3a9007903c619d8017068103762fe80be819b17f4336866b2771031616081ff00b502de369862a8103020400240a18ae2001203cc1b100eb07cc0fa81e11541016e38f872315ad012e00c80790b1a03e402d8447014201e400c87cb0cd603e4094858d0b16005c02585c1204a0372025c4471bba00648ac84470142006403c858b01f21f2c3db810b0b1a03140918005002e03c403a82130bee062c02580cd020101d6078801900f2162c08580a1088e1f3438687cb0b1a03e406280f7000a005c08a80b70ada17dc0c5804b00ea033609981a103363dbc2638f6c80eb0014066816500b2078424d8074826704c47be84c71efd04c60cb8fd48097012c82281a103363dca025c0050096033208ac0ff022a04c4013835282630d4c0d08faa822b0404002410b8142111c03c80190f9a1c34335858b01f2005c0948f17024643140ec84690bee04245ce81b881bb00fc06e8098818b010c062410980d238448cb818881f308a4078801900f2162c0508017088e) (ReplayFast.packedGroup 6 0x2fa0a6c14d017d028e05180be83f34c5405f41f78f7202fa0fac25b017d07c613d80be83df4b4405f41eda82a02fa0f5cf0f017d004600880be83d33c2c05f41e19f4a02fa0efd133017d077695280be83af1fb405f41cfa18a02fa0e2cf07017d06fe0ee80be836f487c05f41af8cd602fa0d6c63b017d06ae32e80be8353197c05f41918cde02fa0c7c66d017d061e31e80be830b02cc09f41278dce05140e881e721dd02ce025839081531be4054407b817e0f6c00281a5033601ec7558ff1007e02cc0934183817e0afc92f417b82f6060c76a81d31db5060e0f381e322ad05ee8a08ec7037244f2044c08900b505e618c8417063d05d653580be82e3400c80481c1201d007e05080df003d05b636d806da3aa0014036823c82d71e3c93b41699b5204e600280430271053e0de8e6a826b39fc0cd8eb6811307a41004053a35602c200fc169003e014c9df93e716122c0c0448ae90bee0ab2044d37d00a72bc409a8aa5003e02240a78b09031e04045748053041d053e3f18af0826b007c09a830b15e104d609a87e3161104d6238801f026a0a04561413588e204d40a78adc82d3050456e4135803e04d40c78ae88273012409c415ba04a4cb20acc5f11145055e0488eca82673f6c7ef81c11fb102de002809c815702ac05b40a5826602920a2cea71d520704756413da1c63a940e890e681ef18f4287406381ee1edc03141258da21bcc8ad87b100a904762fb866b0cda042400d814b2371046e0c780be8033162c00c40f7853e03da08cd06120f2070483540f789fa001408c80f7220d046600290f48217001409c4103834a06847648fc3007e4242041c08321e103863e980e081e34b44031859481073aac0e390f880c74b4400c40558f7205346ac40179cf6073482d400796ea05b465c400581ba04040038005002e02fc041814100c6113c02a8c33195204d4666818f021501560808007017e18dc02a831107ca32243f1818f195d018e0a080830202001c0928017017e018c59d8b5d0c6e04d41888b6b031e1372041c125000e040400280eb000e005c0808005183e33ac67f881f22f610ec0928b75017e18040818cf31bfa32e4078832d17aa020c1f68141192903c60788c5f07f60abc3908252820702fc00380170202001460f8ceb19fe207c8bd812516ea063c6b78cb881d707d408c40d983ea078407540c19cf6074c74040b59cba072c72c409f9f023e0c0dc8e4c8127027c04981e303a63ae204fd1171d6e079c89440939d6606e488c4085a01e078c80240078282001a03bc0bf00ee19dc3008531264501de30091bc80531ef40d5400781ba01dc04280bf000e0014127860100520cb404981e10b3205bc3298c2b105a20bc45d881b0fee06a42e781c70c6e16b2014c005049e11740b7865303c238fc04f859903c205bc3298c2b105e1fdc014409f99260fb45e94093824a001400b811104a2307203bc0850b8e02fc003816f024a0014049809f031e03740c5815f049e01da04fc093000e021405f816f000a005c611843b03c245b42fe8cee8127001c32980850126001400b83ed013e047419681e118c638e4611409f87c2001405f818f01ba029465b832d0c6e1afc6264093800a005c05f8bff1932078421d818f01ba32046499229111e0b92042c007017e07ac4878435105a024c40983e507d61f8c04280bf031e03741728c86810b0fac17285fd1959001e0a08006805f071c80440078b8e049400280bf01ba057c08d800716aa00bc5bc818f03161c4c5b183e100ef09ec7b5402f800a04945aa8017166602fc08d815f00c6171c3e0802f01b21c7c02c858b0c0202440f28fc323d63f2a017c005024a2d54031807716c6194400b8b330876046c0608705017e18dc2ea8361103e20943ae8855279a10640178b1f030608641f6809e805f1f040928005002e2ccc19683fb168a116c157872103ed001e09280dd00c6046c05f8435035a001c5a987e3031e2d82003c0bf0c6e0f6441188bd23221d749e6841b1036209447f88550b320bc421a81ad03ea03043828125002e040c1f58311030e11f4208840f089a11440b48171005e08c4103813d028a0b3405a82e3000e1ffc04281e70e961c6c8d08b2b065a12ba0a2cb3f165a2c5c0f68b30827b0fac0fa8435017e180404140c18c6e04940028017017e18fc96887cd0eba10bc8c888c310520f6417281c5166602bc06080590b16365c69c412d83a6079c76940eb81d62cca055c0ab0c55049605f80170256162c0928f0703ba040401dc65f036218fc6ee87cd0f960e443b4803b123104ae17080be824f050c084411b82a6018a088c1e100c5043e92d88430271033e067810f20be06f4834410f83a6072c82d4107a0a2413c0e0905481f744a488b81c1224103e691987be81ef070487e40cfa0ce41740e09070803b0c9400e40298122173a00ec3fb04be05941268029019e0074376820c81cb1c2c96840a5814a2f141f08bb8814b0fb40bc406b814a01aa04cd07103ce417203fc07f0131038e15482ab0ece03da04cce7b1d02070473e407f80fe417c0e3906880ff07440f3905a80d714ac28840618b1a02fa028c0c700fe42740288e8d03a2426407180511d1a066480f40518202014403f909d044242640e0909709e61d0c84f405180d6425403f909d00be074c0e590972132)))) (q (q (ReplayFast.packedGroup 6 0x82c04281e70372400a079c14f1cd103be0e681d1201d01e603c8dac81cf3adc75a81cb1d71038e01180d98352064205ac0b501f502ae0008005010702ac041402b8002001406c802a802f005c0de81e31cf9036610681bd03a643ea05ac0b5037a074c89140d1a09e06f482840c38002001407140bb800204e499140b5a232072c88a40b3830e0642055c0ab037a078c75440ab9d4e0734877403f838600fc89481c303364a1c80740a99d6e083c73f408f811e3ecc0d28f80811f067c0d19052810f00a42784065831e06bc9cf85bf0a4e0194315407b8f6e03c2036c18f035e129c252800b0cf619e439990de80cb01347064063a3ba46f433b80c280c347748de80151a810166897911b0382449202ac4f71085014602881cb03a63ee2028cfc5037a3ef2025c0b51cb5011600292d88077109420f848100f100b60a6872a804f009c000800502020174016824b0426079487c402d82020004002805d01ba043c0f281010002001403d802b0f7a4392015c001000a08248804027800200140f29042803707440e58e5a8003037400080198282057a000c141004e018400d812522c61b44016804b0032129401d8005000200ac031812901e60bac06c8ef5207e3de428f84b28003009c00d801900760014022812f09c201bc000818f035e1ef43d8862b023e05348d64045804e018400d8125003200ec0028123010e000408e402b8f7a05fa013c051003202cc0168055011e1be4030801b030a458c002870500561294036818f035e1ec408087bd0c56033408f91df024603cc02281c50052009c0d3800f026212ec82885cb1fad015600c811480a3018400c802d094a00140288055221e43d487e81c71d5e048c2ac8f5a80ab01440028061003200b4252801b00761ce487b8f1121fe412428f87bd013a43a423a809102023392028c01b00760014749936d025d006e002805100b2006c0738065220d006e0308019005a129402c8051007600148838f0d21e602ec87d904500ca147c09181291eb2006c02a8ff3039202440808b86803700140288059220e019401d8019208a37d40d7818f0c5651048c580a9003605749fc405980a2018400c802d094a0014059804b221201b405d90fb024615647ac40558bb6052c084405180c2006401684a5000a014438280b30156012e00c804b25ed0146030800500a21d0c03180e7024d01460028065000a1cf4887402d800a01548d5805900ca00b433b80610156014488440ab8e7a443c12490f703ce070475884bd21fd014633b8695221a441c36387d30d6a1ac4028910b040e1d3438e84bf0b8e02448de90fa80cb1ce43a1910880b31aa435581ee805b016403086790cf600ec00c800500ca06bc016841900aa04040bb80ab0cf219ec01d8019000a076c0be91df015102ae00287b10cf619dc02a810102ee420401687b5083a10648d5867901de05e418d80d102460f3404bc15f02fd0196253800d00ca02a202cc67700d900b633c8677005a025a02ac05900aa02ac03087b103da036c0db8019020208ac3da80ef1086423c0bf40ef800a009c1a940ab80c21fca02cc18f000a356402c80ef0032015400a846f035619ec01d812f112e109c20e842b015601962ec85a280b3018448a803b000a03dc6ac80650cf2006402a930902021ed43d8822b0222189428880a90036057402c41118cf600ec002800100c2245402a87b51ab2019411587b102024c2407b80cd00b301640838131015f02bc7c140598032018408880590426008410140f7835600ec00c8061000a129c00580092316000407b818f0c5503de0308019094e003433d80f68253019415880fe81cf00ec030816c80db00ec030806c815f3dfc0e08f7c815306bc0c7800b00121444000862a80d70fec2734045800a048c073403b835e063c030803b00d61a0402281012379011601d8019000a04a405481ad00c202ec3db87c68077040401d8219015e01120a2c261039d01160948145043203743de817f008a38320a2c2190c4e06b40948061028a01fc9d38158828b040401d8219028a02be3e38627015d051610d800500c204a40d68145024e06647f9421b843201840acd1bd23ba1a0c00a80dd0b4505360fb814d266100ee10c81590076001404e8441270d056600c81290d521ef408f81158d12045208fc0dd0202189c06691df02fd00ee025803a81ef04042d140af8b6e246201dc70500c200640598e9b23aa04a40d6807f035a047c057801900c2040406e803b01d6044410980590c6a008412e85071c1e056201dc1bf00760762013c01900c204441098059004e03da10cc0050c5600ac38289ff0c5506b600c8061000a127c92d84b900921e1c33c81ad00d606bc2da862b083e10ac2e182e91d35085e0108b668427024407542119f7a06e472b420f8342396a0e1cfc9034244a2076c10901da1d520bec46902fa070a106d0f121e6072c8774205840a3f22105ce6d1cd2074c737412d9db204b47624209a1f207048784203a002064c7dc4073836207140ed80731aa611b485f93a6820706841018102840b3f0c101c1c11f750806002877704e604da0ffc187036a468a07bc021226d02fe07b80be824b049405f403b807602fa02ac055017d047608e80be8243048405f40e581ca02fa084c109017d033606680be83fb4f3405f41fb857e) (ReplayFast.packedGroup 6 0x1c0808220800f031c010800b002e001c0148091200100a606380630112005c0058007005e00a4032c005053a026a014cff1037a3fba010c0c70016005c0448007004e018c3d880030202037406980050032019401483e507aa333466380211fd901966728ceb0042054c7b640279ff23fdc0de8ff4800f018c3d88089002e002c00180c702020374003802700de019406980eb000a02ac03e802907aa006421a806700da065c7d1406da1a211f41d68ccc8053031c00580030202034c05580dd043e0a341b680290976123402140658f62002c00c806c804f000c063810100ca009c0694065818e03740b7817300ca01bc10b80b880df0224095406580c61ec43db801700c901b603385cb222a065c7dc4067a23e065c7e04007811204ac03187b10f6e005c001800700ca1c4a003c0630f621edc00b80030202001c032c15503f9018e044800b018e033c063800b011202d400b819b00bf07940b8404f832e04ca00bc089002d012e0c781af020203740884017818e040400b8033240604ac011404980a2068406740439f663ebc0de8fb08067000c018c0c7004d005e00580c70202011c0188005021604dc0ea806f011e03540d080168063031c054801981ba006200fc0e31cd50046077900b03724022005c033018e040406e801104920194005801f008601ec0184043908605fa018c011031e06bc019810101ba149c3158031001a168c9f687530f7d00c606e80c70061007e0c781af00464c8c253867b0a4e013a005c011031e06bc01980c702020374005846903b6073c00f806d0a4e044200fc18f035e000406380dd1b523d3c35685270eb218ac8ef868302ca1bca005c011035e0004063810101ba002c03b8da88017031c0088001035e010c06e80cb0492007c9d4800302020124025805f001600242738d8280bf00440c780c7020203749918863094e1efc293817707e64b5c07a83c6809745fc0e281bf03c2108416b84e70d720ce4052813c8087010c03340498022031c06e93a902020a9c155804900960714273927f0229012e00080c701ba136c3df875910c5012618681e08023031c06e93a9020201240d4804b00c6017c00892d701f64b9406d8f69054e4ce415540118202012402f81a90096004403bc4e703b2076c23687588023037408080c700660124008805f0352018c025801f2752000c991886327a2129c33b839900ee46ac043875107060b5c19f80b0810f025407380a5054e0aac8e9830d028901de0c3867b035214b4983821523be168c236928503b100460d493a9009a4e64847932327a219ec00893b7260d00460c3850f002238540af405f809206a4031804b018e037402f4063818e03740598f4e80bf017c02181a908d2076c0e793a90082182c3ac405fa7a2129c0fa80a3017d012e0248005018e0374125810e8093000c02f8075003e031c06e93a90202018c0248043009a008c1a181050096021c7bf8e4d039a3e02025c0c70095018e06380dd26460ddc253405f800a031c06e810f030e07e409c93d1017605a40294033820206c4019818b0c46187400f80031bf6064401cc1b10002034c03a8d8d027636c2019c41f0362031c06e81010066008c01c4033883e109421483d30f5a07f200fc10101ba01da001c0c70202037402f806301d202dc019801f0006031c04e808481d3017c06bc101018e3c9a04ec05f016e00cc00f80030202031c06e81dd02821edc0498197033a02747d680bd9cae074c72e409d82c2477202fc0b70066000c02f809d007900be05e9003005e39b205ec0f3039a078c800405f80be02763db81dc80bf031c06e93a9016e00cc00f800300964e640af9257087a37aa01fc093010a0f540bd818107522c7201bc03f013a404c7b8900300be40543a685a9006d027605081bd1ed900fe80480a11edd00ce04e8033018e026c00f800302020374195829d0282045c110803e8067007c06380330135028605084f0807f057c02880b509e2065c05081708067027414280e8803f000c08080c701ba02f4019815f01ae06a40eb8463013a06442408005030e007c20d809b1ed2210c784829d019e02d4081803e81af008c0c582990e02480a05ec003018e040406e809d006600140af80a9030e06440d4937d0315000e2208002812f054434e400380060404240937908c6062a044c00102e900ce08093250e2e062a001c0c701ba000c04e800108c20cac240809b087a025a001c0030f5a0772001c1df0002040406381eb000603fc01980d700b6022405e400383d603fc00080c70b220274080809b053a0a1411086e50005045e08080dd248a4aec33d86771ab21efc0db87a881d303a408b40818122020473e404b8096006a08ac8630f7d039e0738115224206e4891411583a20734894404b80963eb40ca81a3039a3fda071ce6f039639b2025c01b01ce3eb40cb8e6f039639aa020c1010081006e025801b1f8a07347e4404181ba03dc07180410f7607ba020c0f700821d7c0f2808e8153007c047c08f0151038e090853901c50446315891902c61efa00dc04b003606e47e140fb8236040408881fb01f5044607b80dd030e139c25340fb81f603dc06e84e70a8903ee07b80dd0092496c991867b23be040407d93070352062a07dc1b1031503de781802b01ed0146028820481ef484c781803c810b)) (q (ReplayFast.packedGroup 6 0x2e00d81930015001e002800100061ef406380dd008a02b49228055030e07e402940058022000400187bd018e04040028017001e001c00a401780620014008800100061ef4063810101ba0ffc20180f702be0056110805f03260142002c00100061ef40638101007a001402e80030f76077400b80010255001600180010f7a00f400a8005018e040400187bb1aa607140ee801780ea004200ac00100061ef401e80c71e05004e00080030f7a031c080806b0081004600080030f761ef406380dd03ba05040f881ef00320044009824f0fc6025a009c6b3248a027a008c0030032050400087bd018e040406e801100260884028802b0141004e00980bd014200148e4401380fa078c0dc8211014200148794011800600043de80c70132000c3dd801903e205040ee80010f7a031c06e8011008a440439e82091f264412008c12d1d7e396c12785a90fc60544656400d8002000c3de80c702024ae4020400b8022007a000c0030f7607bc06e8101018e06bc0c7800b0006088400691dd001246f433b932300c200043de85290c56409400a802c801b47740048013036a06cc02b90250049002e0008003018e0034005809b080601d400080c70016001c0d792c702260712005c0030f76031c06e800b0032003400080030f761ef406380dd003a00840118153002e071c0e88fbc8047008c7e28e5903ce3ee2011c19f1d9a16a475e402183e6023200ec0030f76077200bce5d0382395a00ac003020206c403a83f9031635e2007c003018e037404d8401005d003600187b5001e00040638101001a0054022809b0806034c4c08fd4802b000c3dd87bd018e0374005807e801b000406e80c700061ef4003807f0f76002e12481ee800f000c063810101360fec7b44003818e0404001800b000e005c0008015004200b40138529006601fc08c809b005201a47b49203001a008c0848113003a093433e92b50e861ce483d402981ba031c00b800100420054005803300fe056c01440338202031c06e82211e064774812817e805b36e46d781c103ce36c41108d28804f00540038017035e061c063810101ba18ac025802700c200a601080150016031c083804f015d009e00b81af000e061c315801502020374014402183e6005c000803b00421c6c00a80030202034c0d78567018e03740138af30c9e02442cc80752456059c02585cf0a0a0a6c4654027802e0004001810101a6031c0488007002e000401d8021018e000c0168015035e002c23a91230e860164294804b245601d2010c0030202005c00080d3018e024408080c70006001c00b802d002a00040058021018e005c0008003000e00b401d80150e721cf4891914b033614a4025900a8043009c010402d835e00040c38f0300e601d2013d14d03ce44da010c0211d96449c0cd900d071a06847e3402184423c0c0388eba802b000c08080170002034c06387b11e4e00840fb8015004e00b406281570006005c00087b1004207dc00a802d018a04040638f2701a602440d29126805b009c0108101018e3c9c005802d20da418c0e38e84805b005c3d88027002a00840fb8101018e3c9c001800101a6020402d4027805a005400b8001018e044c0e2802d002a001c00b8001018e040404d8113004e0422016c0170f62000c003802103ee0054016800f000200cc908833e806703f479a80e1209100b60008074802b031c00b80010042005434781af02021edc3d8835702ca00b49638033003205fa019c065051a0e0418e402d831607a40c640158f62008408080c7000e005c79387b700060054016852903dd005608080c7002e000406e86250c4e477c2d180cd001a005404a817e805b06bc00081870c5607fc0d88425036610ac01c919d06460622010c6d10f621edc0038017018e03c4072802d0069005e0198007030e0404010801701b2062a013c1a90362061c0a581491a42029a00bc0c70016040400b8f270042009c01b803f050e020a01fc017006e1b5c063800b000e04fc0c14037802e1ec43db8007006e0f4420d8f1e806f005c3db800708323c7a013c017000e002c063810100d2480c7b4809b096e008c234828d0dde1bb424b816b06fd008608080c7002e3c9c3d8800b00060374010803301a605040178037004e010c0c980d1037500de00580170042031c019809b0f6203740a0802f052e098c001810101a63c9c3db8037032e07947e185cb1f9900be0b0932c8043040406380171e4e002c00c8047005e06740cb8fad1cb206f472b40178016031c00b803d1e0600fc0424017802e002c06381010442017c05a80210202031c0058221016a005c02f8041011601240a180ec80430e3402440178016031c0808221016a066c06740078016031c080800700da008400b818f00ce088401fc093033a066c0608134802f001c0808221002e06bc000806d0042001c00180c7020203740098079007606746944017800e031c080936900c601b401080c70202001c3b3800b0006037400b803f036206a4009403f812606741ea80c9007e037c0698ebf02de043201fc0050186352401f406d818e3c0c0034067818e0404003891b0eee03740c79025040202a2010c1010042031c793800680c7035c0034021800e002c063810101ba005c0428001035e063c0108012805303340a393ed01f1008601d8d8c802f) (q (ReplayFast.packedGroup 1 0x31c08080dd000e00241c484a7211e004c0054009800e001406380010022000c3dd87bd020203740c381910352003400493d103dd0026004804d23ba) (ReplayFast.packedGroup 0 0xa004400080030f7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35679 : (runProg 6 (evenMask 217) (s35679,get4 s35679 0) p35679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h39 h56 h64 h80 h103 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z7353,(R u1 Z3 1)⟩,⟨(R u12 Z795 12),Z4426,(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R u124 Z1454 124),Z5433,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6498,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨(R u12 Z159 12),Z3613,(R Z7481 u80 80),(R u12 Z159 12)⟩,⟨Z1019,Z4656,Z1019,Z1019⟩,⟨(R (R Z1655 u80 80) u128 128),Z5587,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6787 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3830,(R Z7661 u24 24),(R Z352 u103 103)⟩,⟨(R Z1172 u24 24),Z4867,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1864 108),Z5778,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2726 113),(R Z6947 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z555,Z4208,Z555,Z555⟩,⟨Z1342,Z5272,Z1342,Z1342⟩,⟨(R u56 Z2047 56),Z6190,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3020 u60 60),(R Z7194 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R Z7400 u80 80),(R u65 Z31 65)⟩,⟨Z907,Z4478,Z907,Z907⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6586,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,(R Z7508 u24 24),(R u1 Z195 1)⟩,⟨Z1036,Z4773,Z1036,Z1036⟩,⟨Z1737,Z5618,Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z6812,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z385,Z3880,Z7697,Z385⟩,⟨Z1199,Z5198,Z1199,Z1199⟩,⟨Z1945,Z5954,Z1945,Z1945⟩,⟨(R u56 Z2796 56),(R Z7038 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u12 Z577 12),Z4251,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨Z1362,Z5321,Z1362,Z1362⟩,⟨(R u109 Z2128 109),Z6282,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3042,(R Z7227 u24 24),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,(R (R Z7425 u24 24) u80 80),(R u65 Z64 65)⟩,⟨Z953,Z4528,Z953,Z953⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5511,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6714,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u14 Z267 14),Z3713,Z7542,(R u14 Z267 14)⟩,⟨Z1102,Z4803,Z1102,Z1102⟩,⟨(R Z1817 u103 103),Z5666,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z6842,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z429 u13 13),Z3998,Z7757,(R Z429 u13 13)⟩,⟨(R Z1252 u120 120),Z5222,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1972,Z6022,Z1972,Z1972⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7077 u80 80),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4280,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨Z1396,Z5347,Z1396,Z1396⟩,⟨(R u108 Z2178 108),(R Z6342 u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7255,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3542,(R Z7448 u80 80),(R u1 Z102 1)⟩,⟨Z988,Z4572,Z988,Z988⟩,⟨(R u93 Z1581 93),Z5537,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),Z6761,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u39 Z309 39),Z3759,(R Z7633 u24 24),(R u39 Z309 39)⟩,⟨Z1138,Z4832,Z1138,Z1138⟩,⟨Z1848,Z5716,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6887,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4030,Z7835,(R Z509 u76 76)⟩,⟨Z1315,Z5246,Z1315,Z1315⟩,⟨(R u39 Z2001 39),Z6094,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7159,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u14 (R u12 Z778 12) 14),Z4350,(R u14 (R u12 Z778 12) 14),(R u14 (R u12 Z778 12) 14)⟩,⟨(R u12 Z1416 12),Z5385,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2223 108),Z6426,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z7303 u80 80),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,Z7362,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1469 29),Z5438,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),Z6518,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z174,Z3617,(R Z7489 u24 24),Z174⟩,⟨Z1023,Z4674,Z1023,Z1023⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5592,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6791 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z357,Z3847,(R Z7674 u24 24),Z357⟩,⟨Z1178,Z4875,Z1178,Z1178⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5801,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2750 56),Z6954,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z560 u76 76),Z4214,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1347,Z5280,Z1347,Z1347⟩,⟨Z2069,Z6210,Z2069,Z2069⟩,⟨(R Z3024 u60 60),(R Z7200 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R Z7405 u80 80),(R u1 Z36 1)⟩,⟨Z922,Z4494,Z922,Z922⟩,⟨(R u93 Z1494 93),Z5472,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6614,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,Z7514,(R u65 Z233 65)⟩,⟨Z1040,Z4778,Z1040,Z1040⟩,⟨Z1761,Z5632,Z1761,Z1761⟩,⟨(R u113 Z2549 113),(R Z6820 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z392,Z3884,Z7706,Z392⟩,⟨Z1230,Z5203,Z1230,Z1230⟩,⟨Z1953,(R Z5970 u80 80),Z1953,Z1953⟩,⟨Z2831,(R Z7056 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z4258,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨Z1370,Z5329,Z1370,Z1370⟩,⟨Z2156,(R (R Z6302 u24 24) u80 80),Z2156,Z2156⟩,⟨Z3051,(R Z7232 u24 24),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R (R Z7430 u24 24) u80 80),(R u65 Z68 65)⟩,⟨Z960,Z4535,Z960,Z960⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6736 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z285,Z3719,Z7559,Z285⟩,⟨(R Z1117 u24 24),Z4812,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1822,Z5675,Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6848,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4006,Z7772,(R u65 Z446 65)⟩,⟨(R u29 Z1260 29),Z5226,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1976,Z6038,Z1976,Z1976⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7083 u24 24),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z729,Z4296,Z729,Z729⟩,⟨Z1403,Z5354,Z1403,Z1403⟩,⟨Z2204,Z6358,Z2204,Z2204⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7266,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R Z7455 u80 80),(R u65 Z116 65)⟩,⟨Z993,Z4595,Z993,Z993⟩,⟨(R u93 Z1591 93),Z5546,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2457 u44 44),Z6769,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z328,Z3764,(R Z7639 u24 24),Z328⟩,⟨Z1143,Z4840,Z1143,Z1143⟩,⟨(R u108 Z1852 108),Z5724,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 Z2647 56),Z6906,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u12 Z516 12),Z4047,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1322,Z5251,Z1322,Z1322⟩,⟨(R u39 Z2032 39),Z6126,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7176 u24 24),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u12 Z782 12),Z4370,(R u12 Z782 12),(R u12 Z782 12)⟩,⟨Z1424,Z5402,Z1424,Z1424⟩,⟨Z2233,Z6442,Z2233,Z2233⟩,⟨Z3317,Z7312,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,Z7373,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4451,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1474 29),Z5447,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2307 45),Z6538,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z186,Z3635,Z7495,Z186⟩,⟨Z1027,Z4706,Z1027,Z1027⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5599,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6797,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z366,Z3854,(R Z7680 u24 24),Z366⟩,⟨Z1184,Z4889,Z1184,Z1184⟩,⟨(R Z1920 u103 103),Z5842,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u126 Z2777 126),(R Z6978 u24 24),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z564,Z4226,Z564,Z564⟩,⟨Z1353,Z5297,Z1353,Z1353⟩,⟨(R (R Z2079 u103 103) u120 120),Z6238,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3030 124),Z7206,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R Z7412 u80 80),(R u1 Z40 1)⟩,⟨Z928,Z4511,Z928,Z928⟩,⟨(R u29 Z1501 29),Z5480,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6654,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u14 Z249 14),Z3683,Z7523,(R u14 Z249 14)⟩,⟨(R u93 Z1070 93),Z4785,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1770 39),Z5646,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2553 113),(R Z6825 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3983,Z7719,(R Z401 u80 80)⟩,⟨Z1238,Z5210,Z1238,Z1238⟩,⟨Z1961,Z5986,Z1961,Z1961⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7068 u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4265,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1382,Z5334,Z1382,Z1382⟩,⟨Z2161,(R Z6314 u80 80),Z2161,Z2161⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7239,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨Z87,Z3528,(R Z7435 u80 80),Z87⟩,⟨Z971,Z4552,Z971,Z971⟩,⟨(R u29 Z1557 29),Z5523,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z6751,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3733,Z7578,(R Z294 u78 78)⟩,⟨Z1122,Z4819,Z1122,Z1122⟩,⟨Z1830,Z5692,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z6859,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4011,Z7789,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1287 93),Z5234,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1986 39),(R Z6054 u24 24),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u113 Z2921 113),Z7089,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z748 u13 13),Z4318,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1408,Z5362,Z1408,Z1408⟩,⟨(R Z2212 u44 44),Z6378,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3211,Z7285,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R Z7462 u80 80),(R u65 Z126 65)⟩,⟨Z1003,Z4603,Z1003,Z1003⟩,⟨(R u93 Z1595 93),Z5554,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2496 49),Z6775,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z334,Z3773,(R Z7644 u24 24),Z334⟩,⟨Z1147,Z4850,Z1147,Z1147⟩,⟨Z1856,Z5738,Z1856,Z1856⟩,⟨(R u124 Z2674 124),(R Z6932 u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u12 Z521 12),Z4194,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1328,Z5259,Z1328,Z1328⟩,⟨(R u39 Z2037 39),Z6139,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7180,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z786,Z4386,Z786,Z786⟩,⟨Z1440,Z5419,Z1440,Z1440⟩,⟨(R u108 Z2270 108),(R Z6458 u24 24),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3325,(R Z7335 u24 24),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,Z7390,(R u65 Z27 65)⟩,⟨Z894,Z4468,Z894,Z894⟩,⟨(R u93 Z1484 93),Z5454,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6562,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3644,(R Z7503 u24 24),(R Z191 u76 76)⟩,⟨Z1032,Z4769,Z1032,Z1032⟩,⟨Z1712,Z5607,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6806 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3861,Z7691,(R Z379 u24 24)⟩,⟨Z1195,Z5194,Z1195,Z1195⟩,⟨Z1937,(R Z5907 u24 24),Z1937,Z1937⟩,⟨(R Z2783 u120 120),Z7012,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z570 12),Z4234,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1357,Z5315,Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z6258,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3034 124),(R Z7215 u24 24),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R Z7419 u80 80),(R u1 Z44 1)⟩,⟨Z933,Z4516,Z933,Z933⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5494,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6678,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u14 Z261 14),Z3707,Z7533,(R u14 Z261 14)⟩,⟨(R u93 Z1083 93),Z4794,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),Z5657,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),Z6833,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3990,Z7742,(R Z405 u80 80)⟩,⟨Z1248,Z5215,Z1248,Z1248⟩,⟨Z1967,Z6006,Z1967,Z1967⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7072 u80 80),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u14 Z688 14),Z4274,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1390,Z5341,Z1390,Z1390⟩,⟨(R u108 Z2173 108),(R Z6326 u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3093 124),Z7248,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R Z7442 u80 80),(R u1 Z91 1)⟩,⟨Z983,Z4566,Z983,Z983⟩,⟨(R u29 Z1567 29),Z5532,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z6755,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3739,Z7593,(R Z298 u78 78)⟩,⟨Z1132,Z4827,Z1132,Z1132⟩,⟨(R Z1840 u44 44),Z5708,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2612 113),Z6871,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,Z4022,Z7808,Z505⟩,⟨Z1304,Z5238,Z1304,Z1304⟩,⟨(R u39 Z1996 39),Z6070,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2934 113),(R Z7112 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4334,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1412,Z5372,Z1412,Z1412⟩,⟨(R u108 Z2218 108),Z6394,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7297 u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R Z7474 u80 80),(R u65 Z130 65)⟩,⟨(R Z1015 u24 24),Z4650,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1637,Z5571,Z1637,Z1637⟩,⟨(R u113 Z2507 113),(R Z6782 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3800,(R Z7652 u24 24),(R Z348 u103 103)⟩,⟨Z1167,Z4858,Z1167,Z1167⟩,⟨Z1860,Z5755,Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R Z6938 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z528,Z4203,Z528,Z528⟩,⟨Z1333,Z5267,Z1333,Z1333⟩,⟨(R u56 Z2042 56),Z6170,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z2990 126),(R (R Z7190 u24 24) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u14 Z791 14),Z4404,(R u14 Z791 14),(R u14 Z791 14)⟩,⟨(R u124 Z1446 124),Z5426,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6478 u24 24),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3335,Z7345,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,Z7354,(R u1 Z8 1)⟩,⟨(R u12 Z796 12),Z4427,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u124 Z1457 124),Z5434,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6502,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩⟩,⟨⟨(R u12 Z161 12),Z3614,(R Z7483 u80 80),(R u12 Z161 12)⟩,⟨Z1020,Z4670,Z1020,Z1020⟩,⟨(R (R Z1656 u80 80) u128 128),Z5588,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6788 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z3831,(R Z7662 u24 24),Z353⟩,⟨(R Z1173 u24 24),Z4869,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1867,Z5782,Z1867,Z1867⟩,⟨(R Z2731 u125 125),Z6950,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z556,Z4210,Z556,Z556⟩,⟨Z1343,Z5276,Z1343,Z1343⟩,⟨(R u56 Z2049 56),Z6194,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3021 u60 60),(R Z7196 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R Z7401 u80 80),(R u65 Z32 65)⟩,⟨Z908,Z4486,Z908,Z908⟩,⟨(R u93 Z1490 93),Z5463,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6594,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3671,(R Z7509 u24 24),(R u65 Z221 65)⟩,⟨Z1037,Z4774,Z1037,Z1037⟩,⟨Z1756,Z5619,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z6814,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z386,Z3881,Z7699,Z386⟩,⟨Z1200,Z5199,Z1200,Z1200⟩,⟨Z1946,Z5958,Z1946,Z1946⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7039,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u12 Z579 12),Z4252,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1365,Z5322,Z1365,Z1365⟩,⟨Z2133,Z6286,Z2133,Z2133⟩,⟨Z3043,(R Z7228 u24 24),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R (R Z7426 u24 24) u80 80),(R u65 Z65 65)⟩,⟨Z954,Z4530,Z954,Z954⟩,⟨(R u93 Z1531 93),Z5512,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6716 u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z270,Z3715,Z7543,Z270⟩,⟨Z1112,Z4804,Z1112,Z1112⟩,⟨Z1818,Z5667,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6844,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4002,Z7760,(R u65 Z434 65)⟩,⟨(R Z1253 u120 120),Z5223,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1973,Z6030,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7078 u80 80),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z4293,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨Z1400,Z5351,Z1400,Z1400⟩,⟨Z2182,(R Z6343 u80 80),Z2182,Z2182⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7257,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3543,(R Z7449 u80 80),(R u1 Z103 1)⟩,⟨Z989,Z4587,Z989,Z989⟩,⟨(R u93 Z1582 93),Z5541,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),(R Z6764 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u39 Z310 39),Z3760,(R Z7634 u24 24),(R u39 Z310 39)⟩,⟨Z1139,Z4833,Z1139,Z1139⟩,⟨(R u108 Z1849 108),Z5718,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2617 113),(R Z6902 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4031,Z7844,(R Z510 u78 78)⟩,⟨Z1316,Z5247,Z1316,Z1316⟩,⟨(R u39 Z2002 39),(R Z6110 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2970 u60 60),Z7165,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u14 Z779 14),Z4351,(R u14 Z779 14),(R u14 Z779 14)⟩,⟨Z1418,Z5389,Z1418,Z1418⟩,⟨(R u108 Z2224 108),Z6430,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7305 u80 80),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,Z7364,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4442,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1470 29),Z5442,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),Z6526,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z179,Z3620,Z7490,Z179⟩,⟨Z1024,Z4675,Z1024,Z1024⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5593,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6793,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z358,Z3848,(R Z7675 u24 24),Z358⟩,⟨Z1179,Z4883,Z1179,Z1179⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5802,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u126 Z2768 126),Z6960,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z561 u76 76),Z4215,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1348,Z5284,Z1348,Z1348⟩,⟨Z2071,Z6214,Z2071,Z2071⟩,⟨(R u124 Z3026 124),Z7202,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R Z7407 u80 80),(R u1 Z37 1)⟩,⟨Z923,Z4495,Z923,Z923⟩,⟨(R u93 Z1496 93),Z5474,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6615,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),Z3677,Z7516,(R u65 Z239 65)⟩,⟨Z1041,Z4779,Z1041,Z1041⟩,⟨Z1762,Z5633,Z1762,Z1762⟩,⟨(R u113 Z2550 113),(R Z6821 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z395,Z3885,Z7708,Z395⟩,⟨Z1232,Z5207,Z1232,Z1232⟩,⟨Z1954,Z5974,Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u120 120),Z7062,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z4260,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1375,Z5330,Z1375,Z1375⟩,⟨(R Z2157 u44 44),(R (R Z6303 u24 24) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3080 124),(R Z7234 u24 24),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R (R Z7431 u24 24) u80 80),(R u65 Z69 65)⟩,⟨Z962,Z4536,Z962,Z962⟩,⟨(R u29 Z1554 29),Z5520,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z6748,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z286,Z3721,(R Z7567 u24 24),Z286⟩,⟨(R Z1118 u24 24),Z4813,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1824,Z5679,Z1824,Z1824⟩,⟨(R u49 Z2589 49),Z6852,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4007,Z7782,(R u65 Z447 65)⟩,⟨(R u29 Z1261 29),Z5228,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1981 39),(R Z6042 u80 80),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7085,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R Z745 u13 13),Z4310,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1404,Z5356,Z1404,Z1404⟩,⟨Z2209,Z6362,Z2209,Z2209⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7268,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3568,(R Z7456 u80 80),(R u65 Z117 65)⟩,⟨Z997,Z4598,Z997,Z997⟩,⟨(R u93 Z1592 93),Z5550,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2466 108),Z6770,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z329,Z3765,(R Z7640 u24 24),Z329⟩,⟨Z1144,Z4843,Z1144,Z1144⟩,⟨(R u108 Z1853 108),Z5732,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2652 u60 60),Z6911,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u12 Z517 12),Z4048,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1323,Z5252,Z1323,Z1323⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6134,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2976 124),Z7177,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z783 12),Z4374,(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R u12 Z1425 12),Z5403,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2235,(R Z6450 u24 24),Z2235,Z2235⟩,⟨Z3318,(R Z7332 u24 24),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,Z7374,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4452,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1476 29),Z5448,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2309 45),Z6546,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z188 u76 76),Z3639,Z7497,(R Z188 u76 76)⟩,⟨Z1028,Z4707,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5601,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6798,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3855,(R Z7682 u24 24),(R Z374 u24 24)⟩,⟨Z1190,Z4893,Z1190,Z1190⟩,⟨Z1924,Z5846,Z1924,Z1924⟩,⟨(R u126 Z2778 126),(R Z6979 u24 24),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u12 Z566 12),Z4227,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1354,Z5298,Z1354,Z1354⟩,⟨(R (R Z2080 u103 103) u120 120),Z6242,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3031 124),Z7207,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R Z7413 u80 80),(R u1 Z41 1)⟩,⟨Z930,Z4512,Z930,Z930⟩,⟨(R u29 Z1502 29),Z5488,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6658,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z250,Z3684,Z7525,Z250⟩,⟨(R u93 Z1076 93),Z4789,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1782 39),Z5653,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2554 113),Z6829,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z402,Z3984,Z7725,Z402⟩,⟨Z1239,Z5211,Z1239,Z1239⟩,⟨Z1962,Z5990,Z1962,Z1962⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7069 u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4266,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1383,Z5335,Z1383,Z1383⟩,⟨(R Z2162 u44 44),(R Z6315 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3087 124),Z7240,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨Z88,Z3530,(R Z7436 u80 80),Z88⟩,⟨Z972,Z4556,Z972,Z972⟩,⟨(R u29 Z1564 29),Z5526,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),(R Z6752 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3735,Z7580,(R Z295 u78 78)⟩,⟨Z1125,Z4820,Z1125,Z1125⟩,⟨Z1831,Z5693,Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z6860,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4012,Z7803,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1292 93),Z5235,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1987 39),Z6058,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2927 113),Z7090,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z750 u13 13),Z4322,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1409,Z5366,Z1409,Z1409⟩,⟨(R Z2214 u44 44),Z6382,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u64 Z3216 64),(R Z7293 u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3577,(R Z7464 u80 80),(R u65 Z127 65)⟩,⟨Z1004,Z4618,Z1004,Z1004⟩,⟨Z1606,Z5558,Z1606,Z1606⟩,⟨(R u49 Z2497 49),(R Z6779 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z340,Z3793,(R Z7646 u24 24),Z340⟩,⟨Z1148,Z4852,Z1148,Z1148⟩,⟨Z1857,Z5742,Z1857,Z1857⟩,⟨(R Z2677 u120 120),(R Z6933 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4198,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1329,Z5261,Z1329,Z1329⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6146,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7182,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨(R u14 (R u12 Z788 12) 14),Z4394,(R u14 (R u12 Z788 12) 14),(R u14 (R u12 Z788 12) 14)⟩,⟨Z1441,Z5421,Z1441,Z1441⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6462 u24 24),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3326,(R Z7337 u24 24),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,Z7392,(R u65 Z28 65)⟩,⟨Z901,Z4470,Z901,Z901⟩,⟨(R u93 Z1485 93),Z5455,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z6570,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3649,(R Z7504 u24 24),(R Z192 u76 76)⟩,⟨Z1033,Z4770,Z1033,Z1033⟩,⟨Z1723,Z5608,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6807,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z380,Z3866,Z7692,Z380⟩,⟨Z1196,Z5195,Z1196,Z1196⟩,⟨Z1940,Z5935,Z1940,Z1940⟩,⟨Z2787,Z7014,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z571 12),Z4235,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1358,Z5317,Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z6270,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3035 124),Z7216,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R Z7421 u80 80),(R u1 Z45 1)⟩,⟨Z934,Z4518,Z934,Z934⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5498,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2356 109),Z6682,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3708,Z7535,(R u14 Z262 14)⟩,⟨Z1091,Z4799,Z1091,Z1091⟩,⟨(R Z1813 u103 103),Z5658,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),Z6835,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3994,Z7744,(R u1 Z408 1)⟩,⟨(R Z1249 u120 120),Z5216,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1968,Z6010,Z1968,Z1968⟩,⟨(R u56 Z2843 56),(R Z7073 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u14 Z689 14),Z4275,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1391,Z5342,Z1391,Z1391⟩,⟨(R u108 Z2174 108),(R Z6330 u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7249,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,(R Z7444 u80 80),(R u1 Z92 1)⟩,⟨Z984,Z4567,Z984,Z984⟩,⟨(R u29 Z1568 29),Z5533,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z6756,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3741,Z7608,(R Z299 u78 78)⟩,⟨Z1133,Z4828,Z1133,Z1133⟩,⟨Z1845,Z5710,Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z6872,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4024,Z7810,(R (R Z506 u76 76) u78 78)⟩,⟨Z1307,Z5240,Z1307,Z1307⟩,⟨(R u39 Z1998 39),Z6071,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2942 u125 125),(R Z7113 u24 24),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z773 u80 80),Z4336,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1413,Z5373,Z1413,Z1413⟩,⟨(R u108 Z2219 108),(R Z6402 u24 24),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7298 u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3594,(R Z7475 u80 80),Z139⟩,⟨Z1016,Z4651,Z1016,Z1016⟩,⟨Z1643,Z5572,Z1643,Z1643⟩,⟨(R u113 Z2508 113),(R Z6783 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3823,(R Z7654 u24 24),(R Z349 u103 103)⟩,⟨(R Z1169 u24 24),Z4859,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u108 Z1861 108),Z5760,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2714 113),(R Z6940 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z531,Z4204,Z531,Z531⟩,⟨Z1335,Z5268,Z1335,Z1335⟩,⟨(R u56 Z2044 56),(R Z6174 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z2991 126),(R Z7191 u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u14 Z792 14),Z4418,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u124 Z1448 124),Z5430,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2279 108),(R Z6482 u24 24),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3337,Z7347,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3359,Z7356,(R u1 Z11 1)⟩,⟨Z797,Z4428,Z797,Z797⟩,⟨(R Z1460 u76 76),Z5436,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2297 45),Z6510,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z164,Z3615,(R Z7484 u80 80),Z164⟩,⟨Z1021,Z4671,Z1021,Z1021⟩,⟨(R (R Z1657 u80 80) u128 128),Z5589,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),(R Z6789 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z354,Z3841,(R Z7663 u24 24),Z354⟩,⟨Z1175,Z4870,Z1175,Z1175⟩,⟨Z1871,Z5796,Z1871,Z1871⟩,⟨Z2734,Z6951,Z2734,Z2734⟩⟩,⟨⟨Z557,Z4211,Z557,Z557⟩,⟨Z1344,Z5278,Z1344,Z1344⟩,⟨(R u56 Z2050 56),Z6198,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3022 u60 60),(R Z7198 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R Z7402 u80 80),(R u65 Z34 65)⟩,⟨Z920,Z4488,Z920,Z920⟩,⟨(R u93 Z1491 93),Z5464,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6606,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R Z7510 u24 24),(R u65 Z227 65)⟩,⟨Z1038,Z4775,Z1038,Z1038⟩,⟨Z1759,Z5620,Z1759,Z1759⟩,⟨(R u49 Z2531 49),(R Z6818 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z389,Z3882,Z7700,Z389⟩,⟨Z1228,Z5201,Z1228,Z1228⟩,⟨Z1948,Z5962,Z1948,Z1948⟩,⟨(R u39 Z2807 39),(R Z7041 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u12 Z582 12),Z4254,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨Z1368,Z5326,Z1368,Z1368⟩,⟨Z2136,(R Z6294 u80 80),Z2136,Z2136⟩,⟨Z3044,(R Z7229 u24 24),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R (R Z7428 u24 24) u80 80),(R u65 Z66 65)⟩,⟨Z957,Z4531,Z957,Z957⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5514,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2382,Z6727,Z2382,Z2382⟩⟩,⟨⟨Z276,Z3716,Z7544,Z276⟩,⟨Z1114,Z4807,Z1114,Z1114⟩,⟨Z1819,Z5671,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6845,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4003,Z7761,(R u65 Z440 65)⟩,⟨Z1254,Z5224,Z1254,Z1254⟩,⟨Z1974,Z6034,Z1974,Z1974⟩,⟨(R u56 Z2852 56),(R Z7080 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4294,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1401,Z5352,Z1401,Z1401⟩,⟨Z2187,Z6350,Z2187,Z2187⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7259,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,(R Z7451 u80 80),(R u1 Z104 1)⟩,⟨Z991,Z4588,Z991,Z991⟩,⟨(R u93 Z1583 93),Z5542,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z6765,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u39 Z320 39),Z3761,(R Z7635 u24 24),(R u39 Z320 39)⟩,⟨Z1140,Z4837,Z1140,Z1140⟩,⟨Z1850,Z5719,Z1850,Z1850⟩,⟨Z2626,Z6903,Z2626,Z2626⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4032,Z7846,(R (R Z511 u76 76) u78 78)⟩,⟨Z1318,Z5248,Z1318,Z1318⟩,⟨(R u39 Z2003 39),Z6114,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2971 u62 62),(R Z7173 u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u14 Z780 14),Z4352,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u12 Z1419 12),Z5397,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2225 108),Z6434,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u64 Z3274 64),(R Z7308 u24 24),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,Z7366,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4447,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1472 29),Z5443,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),Z6534,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z180,Z3632,Z7492,Z180⟩,⟨Z1025,Z4676,Z1025,Z1025⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5597,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6794 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z360,Z3850,(R Z7676 u24 24),Z360⟩,⟨Z1180,Z4884,Z1180,Z1180⟩,⟨(R u109 Z1905 109),Z5806,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2769 126),(R Z6976 u24 24),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z562 u76 76),Z4216,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1349,Z5292,Z1349,Z1349⟩,⟨Z2074,(R Z6234 u80 80),Z2074,Z2074⟩,⟨(R u124 Z3028 124),(R Z7203 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R Z7409 u80 80),(R u1 Z38 1)⟩,⟨Z926,Z4496,Z926,Z926⟩,⟨(R (R u93 Z1499 93) u125 125),Z5475,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2329,Z6618,Z2329,Z2329⟩⟩,⟨⟨Z244,Z3680,Z7518,Z244⟩,⟨Z1042,Z4783,Z1042,Z1042⟩,⟨Z1763,Z5637,Z1763,Z1763⟩,⟨(R u113 Z2551 113),(R Z6823 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z398,Z3886,Z7710,Z398⟩,⟨Z1233,Z5208,Z1233,Z1233⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R Z2835 u120 120),Z7064,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z4262,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1380,Z5331,Z1380,Z1380⟩,⟨(R Z2158 u44 44),(R Z6306 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7236 u24 24),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3510,(R (R Z7432 u24 24) u80 80),(R u65 Z70 65)⟩,⟨Z967,Z4550,Z967,Z967⟩,⟨(R u29 Z1555 29),Z5521,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R Z6749 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z289,Z3722,(R Z7572 u24 24),Z289⟩,⟨(R Z1119 u24 24),Z4814,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1825,Z5687,Z1825,Z1825⟩,⟨(R u49 Z2590 49),Z6853,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z459,Z4008,Z7783,Z459⟩,⟨(R u93 Z1281 93),Z5229,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1983 39),Z6046,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),Z7086,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z746 u13 13),Z4312,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1406,Z5357,Z1406,Z1406⟩,⟨(R Z2210 u44 44),Z6366,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7270,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,(R Z7457 u80 80),(R u65 Z118 65)⟩,⟨Z998,Z4599,Z998,Z998⟩,⟨(R u93 Z1593 93),Z5552,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u108 Z2472 108),Z6771,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z331,Z3767,(R Z7641 u24 24),Z331⟩,⟨Z1145,Z4844,Z1145,Z1145⟩,⟨Z1854,Z5733,Z1854,Z1854⟩,⟨(R u124 Z2663 124),Z6913,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4190,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1325,Z5253,Z1325,Z1325⟩,⟨(R u39 Z2034 39),Z6135,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u126 Z2979 126),Z7178,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u12 Z784 12),Z4378,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R u12 Z1427 12),Z5407,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2241,(R Z6451 u24 24),Z2241,Z2241⟩,⟨Z3319,(R Z7333 u24 24),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,Z7375,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4466,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1477 29),Z5449,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6550,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3641,(R Z7501 u24 24),(R Z189 u76 76)⟩,⟨Z1030,Z4708,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5602,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6800,Z2522,Z2522⟩⟩,⟨⟨(R Z377 u24 24),Z3856,Z7688,(R Z377 u24 24)⟩,⟨Z1193,Z4897,Z1193,Z1193⟩,⟨Z1931,Z5856,Z1931,Z1931⟩,⟨Z2779,Z6988,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z567 12),Z4231,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6246 u24 24),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3032 124),Z7209,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R Z7415 u80 80),(R u1 Z42 1)⟩,⟨Z931,Z4514,Z931,Z931⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5489,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2334 45),Z6666,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u14 Z255 14),Z3686,Z7527,(R u14 Z255 14)⟩,⟨(R u93 Z1077 93),Z4790,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1783 39),Z5654,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2555 113),Z6830,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3986,Z7733,(R Z403 u80 80)⟩,⟨Z1241,Z5212,Z1241,Z1241⟩,⟨Z1963,Z5994,Z1963,Z1963⟩,⟨(R Z2839 u103 103),(R (R Z7070 u24 24) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4268,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1388,Z5339,Z1388,Z1388⟩,⟨(R u108 Z2164 108),(R Z6318 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7242,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,(R Z7438 u80 80),(R u1 Z89 1)⟩,⟨Z979,Z4562,Z979,Z979⟩,⟨(R u29 Z1565 29),Z5527,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6753,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z296,Z3737,Z7582,Z296⟩,⟨Z1128,Z4821,Z1128,Z1128⟩,⟨Z1834,Z5697,Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6861,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4014,Z7804,(R u12 Z475 12)⟩,⟨(R u93 Z1293 93),Z5236,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1990 39),Z6062,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2928 113),Z7091,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z767,Z4326,Z767,Z767⟩,⟨Z1410,Z5367,Z1410,Z1410⟩,⟨Z2215,Z6386,Z2215,Z2215⟩,⟨Z3237,(R (R Z7295 u24 24) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R Z7465 u80 80),(R u65 Z128 65)⟩,⟨Z1005,Z4619,Z1005,Z1005⟩,⟨(R u64 Z1625 64),Z5566,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2505 49),(R Z6780 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z343,Z3794,(R Z7647 u24 24),Z343⟩,⟨Z1160,Z4853,Z1160,Z1160⟩,⟨(R u108 Z1858 108),Z5746,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2681,(R (R Z6934 u24 24) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z524,Z4200,Z524,Z524⟩,⟨Z1330,Z5262,Z1330,Z1330⟩,⟨(R u39 Z2039 39),Z6150,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2987 124),(R Z7188 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u14 (R u12 Z789 12) 14),Z4402,(R u14 (R u12 Z789 12) 14),(R u14 (R u12 Z789 12) 14)⟩,⟨(R u124 Z1443 124),Z5422,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2273 108),(R Z6470 u24 24),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3328,Z7343,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3437,(R Z7398 u80 80),(R u65 Z29 65)⟩,⟨Z904,Z4471,Z904,Z904⟩,⟨(R u93 Z1486 93),Z5457,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6578,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z193 u76 76),Z3651,(R Z7506 u24 24),(R Z193 u76 76)⟩,⟨Z1034,Z4771,Z1034,Z1034⟩,⟨Z1735,Z5610,Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6808,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z382,Z3868,Z7693,Z382⟩,⟨Z1197,Z5196,Z1197,Z1197⟩,⟨Z1942,Z5939,Z1942,Z1942⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7027,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u12 Z573 12),Z4236,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1359,Z5318,Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z6274,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3037,Z7221,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R (R Z7423 u24 24) u80 80),(R u65 Z62 65)⟩,⟨Z936,Z4526,Z936,Z936⟩,⟨(R u93 Z1527 93),Z5502,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z6683,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z263,Z3710,Z7540,Z263⟩,⟨Z1095,Z4800,Z1095,Z1095⟩,⟨(R Z1814 u103 103),Z5662,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z6839,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z414 1),Z3995,Z7746,(R u1 Z414 1)⟩,⟨(R Z1250 u120 120),Z5217,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1969,Z6014,Z1969,Z1969⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7074 u80 80),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z4276,(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨Z1394,Z5345,Z1394,Z1394⟩,⟨(R u108 Z2176 108),(R Z6334 u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7251,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3539,(R Z7445 u80 80),(R u1 Z100 1)⟩,⟨Z985,Z4568,Z985,Z985⟩,⟨(R u29 Z1569 29),Z5535,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z6758,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z300,Z3756,Z7619,Z300⟩,⟨Z1134,Z4829,Z1134,Z1134⟩,⟨(R u108 Z1846 108),Z5711,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2614 113),Z6876,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4027,Z7812,(R (R Z507 u76 76) u78 78)⟩,⟨Z1309,Z5241,Z1309,Z1309⟩,⟨(R u39 Z1999 39),Z6078,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2946,Z7133,Z2946,Z2946⟩⟩,⟨⟨(R Z774 u80 80),Z4342,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1414,Z5381,Z1414,Z1414⟩,⟨(R u108 Z2220 108),Z6406,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7299 u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3595,(R Z7477 u80 80),Z141⟩,⟨Z1017,Z4654,Z1017,Z1017⟩,⟨(R Z1653 u80 80),Z5576,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2509 113),(R Z6784 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3826,(R Z7655 u24 24),(R Z350 u103 103)⟩,⟨(R Z1170 u24 24),Z4861,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u108 Z1862 108),Z5773,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2719 113),(R Z6942 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z550,Z4206,Z550,Z550⟩,⟨Z1336,Z5270,Z1336,Z1336⟩,⟨Z2045,(R Z6175 u80 80),Z2045,Z2045⟩,⟨Z2999,(R Z7192 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z793 14),Z4422,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1450,Z5431,Z1450,Z1450⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6486 u24 24),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3339,Z7349,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3375,Z7358,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4430,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),Z5437,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z6514,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z173,Z3616,(R Z7486 u80 80),Z173⟩,⟨Z1022,Z4672,Z1022,Z1022⟩,⟨(R (R Z1658 u80 80) u128 128),Z5591,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),(R Z6790 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z355,Z3842,(R Z7673 u24 24),Z355⟩,⟨Z1177,Z4871,Z1177,Z1177⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5797,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2744,Z6953,Z2744,Z2744⟩⟩,⟨⟨(R Z559 u76 76),Z4212,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1345,Z5279,Z1345,Z1345⟩,⟨Z2067,Z6202,Z2067,Z2067⟩,⟨(R Z3023 u60 60),(R Z7199 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R Z7403 u80 80),Z35⟩,⟨Z921,Z4492,Z921,Z921⟩,⟨(R u93 Z1493 93),Z5467,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6610,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3674,Z7513,(R u65 Z232 65)⟩,⟨Z1039,Z4777,Z1039,Z1039⟩,⟨Z1760,Z5624,Z1760,Z1760⟩,⟨(R u49 Z2532 49),(R Z6819 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z391,Z3883,Z7701,Z391⟩,⟨Z1229,Z5202,Z1229,Z1229⟩,⟨Z1951,Z5966,Z1951,Z1951⟩,⟨Z2828,(R Z7053 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z586 12),Z4256,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1369,Z5327,Z1369,Z1369⟩,⟨Z2144,(R Z6298 u80 80),Z2144,Z2144⟩,⟨Z3045,(R Z7230 u24 24),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R (R Z7429 u24 24) u80 80),(R u65 Z67 65)⟩,⟨Z959,Z4534,Z959,Z959⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5515,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2383 45),(R Z6733 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z277,Z3718,Z7553,Z277⟩,⟨(R Z1116 u24 24),Z4808,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1821,Z5674,Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z6846,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4004,Z7770,(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z5225,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z6035,Z1975,Z1975⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7082,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z724,Z4295,Z724,Z724⟩,⟨Z1402,Z5353,Z1402,Z1402⟩,⟨Z2189,(R Z6354 u24 24),Z2189,Z2189⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7261,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R Z7453 u80 80),(R u65 Z115 65)⟩,⟨Z992,Z4594,Z992,Z992⟩,⟨(R u93 Z1590 93),Z5544,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z6768,Z2435,Z2435⟩⟩,⟨⟨Z321,Z3763,(R Z7637 u24 24),Z321⟩,⟨Z1142,Z4839,Z1142,Z1142⟩,⟨Z1851,Z5720,Z1851,Z1851⟩,⟨Z2628,(R Z6905 u24 24),Z2628,Z2628⟩⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,⟨Z1321,Z5249,Z1321,Z1321⟩,⟨Z2030,(R Z6122 u24 24),Z2030,Z2030⟩,⟨(R (R Z2972 u60 60) u62 62),Z7174,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u14 Z781 14),Z4366,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u12 Z1421 12),Z5398,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2231,Z6438,Z2231,Z2231⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7311,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3394,Z7371,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4450,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1473 29),Z5444,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),Z6535,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z183,Z3633,Z7493,Z183⟩,⟨Z1026,Z4691,Z1026,Z1026⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5598,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6795,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z364,Z3852,(R Z7678 u24 24),Z364⟩,⟨Z1181,Z4888,Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z5810,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z6977 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R Z563 u76 76),Z4218,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1350,Z5293,Z1350,Z1350⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6235 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3029 124),Z7204,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R (R Z7411 u24 24) u80 80),(R u1 Z39 1)⟩,⟨Z927,Z4510,Z927,Z927⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6622,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z247,Z3682,Z7522,Z247⟩,⟨(R u29 Z1044 29),Z4784,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z5642,Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z6824 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3982,Z7718,(R Z400 u80 80)⟩,⟨Z1235,Z5209,Z1235,Z1235⟩,⟨Z1960,(R Z5982 u24 24),Z1960,Z1960⟩,⟨(R (R Z2836 u103 103) u120 120),Z7066,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z4264,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1381,Z5333,Z1381,Z1381⟩,⟨(R Z2159 u44 44),(R Z6310 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3082 124),Z7238,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,(R Z7434 u80 80),(R u65 Z71 65)⟩,⟨Z968,Z4551,Z968,Z968⟩,⟨(R u29 Z1556 29),Z5522,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6750,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z292,Z3724,(R Z7574 u24 24),Z292⟩,⟨(R Z1121 u24 24),Z4815,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1828,Z5688,Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z6857,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4010,Z7787,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1286 93),Z5230,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1984 39),Z6050,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2916,Z7087,Z2916,Z2916⟩⟩,⟨⟨(R Z747 u13 13),Z4314,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1407,Z5358,Z1407,Z1407⟩,⟨(R Z2211 u44 44),Z6367,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7279,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R Z7459 u80 80),(R u65 Z125 65)⟩,⟨Z999,Z4602,Z999,Z999⟩,⟨(R u93 Z1594 93),Z5553,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6773,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z332,Z3771,(R Z7643 u24 24),Z332⟩,⟨Z1146,Z4849,Z1146,Z1146⟩,⟨(R u108 Z1855 108),Z5737,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 Z2669 124),(R Z6917 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4192,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1327,Z5258,Z1327,Z1327⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6138,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7179,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z785,Z4379,Z785,Z785⟩,⟨(R u12 Z1430 12),Z5411,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u108 Z2269 108),(R Z6454 u24 24),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3320,(R Z7334 u24 24),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3405,Z7384,(R u65 Z26 65)⟩,⟨Z883,Z4467,Z883,Z883⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5453,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2313 109),Z6554,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z190,Z3642,(R Z7502 u24 24),Z190⟩,⟨Z1031,Z4768,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5603,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6802,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3857,Z7689,(R Z378 u24 24)⟩,⟨Z1194,Z5193,Z1194,Z1194⟩,⟨Z1936,Z5879,Z1936,Z1936⟩,⟨(R u126 Z2780 126),Z6990,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u12 Z568 12),Z4232,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1356,Z5306,Z1356,Z1356⟩,⟨(R Z2082 u120 120),Z6250,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3033 124),Z7211,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R Z7417 u80 80),(R u1 Z43 1)⟩,⟨Z932,Z4515,Z932,Z932⟩,⟨(R u29 Z1505 29),Z5493,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6674,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u14 Z256 14),Z3688,Z7531,(R u14 Z256 14)⟩,⟨(R u93 Z1082 93),Z4793,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,Z5656,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6831,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3988,Z7737,(R Z404 u80 80)⟩,⟨Z1244,Z5213,Z1244,Z1244⟩,⟨Z1966,Z5998,Z1966,Z1966⟩,⟨(R u56 Z2841 56),(R Z7071 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u14 Z682 14),Z4270,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨Z1389,Z5340,Z1389,Z1389⟩,⟨(R u108 Z2165 108),(R Z6319 u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7244,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3533,(R Z7440 u80 80),(R u1 Z90 1)⟩,⟨Z980,Z4564,Z980,Z980⟩,⟨(R u29 Z1566 29),Z5531,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6754,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3738,Z7584,(R Z297 u78 78)⟩,⟨Z1131,Z4825,Z1131,Z1131⟩,⟨Z1837,Z5701,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6870,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4016,Z7806,(R u14 Z478 14)⟩,⟨(R u93 Z1299 93),Z5237,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1995 39),Z6066,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u113 Z2933 113),(R Z7095 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z771 u80 80),Z4328,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1411,Z5368,Z1411,Z1411⟩,⟨(R u108 Z2217 108),Z6387,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7296 u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R Z7466 u80 80),(R u65 Z129 65)⟩,⟨Z1009,Z4620,Z1009,Z1009⟩,⟨(R Z1627 u24 24),Z5567,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2506 113),(R (R Z6781 u24 24) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z347,Z3799,(R Z7648 u24 24),Z347⟩,⟨Z1165,Z4854,Z1165,Z1165⟩,⟨(R u108 Z1859 108),Z5754,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2708 113),(R Z6935 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z525,Z4202,Z525,Z525⟩,⟨Z1332,Z5263,Z1332,Z1332⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6154,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z2988 124),(R Z7189 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u14 (R u12 Z790 12) 14),Z4403,(R u14 (R u12 Z790 12) 14),(R u14 (R u12 Z790 12) 14)⟩,⟨Z1444,Z5425,Z1444,Z1444⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6474 u24 24),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3333,Z7344,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3451,(R (R Z7399 u24 24) u80 80),(R u65 Z30 65)⟩,⟨Z906,Z4472,Z906,Z906⟩,⟨(R u93 Z1487 93),Z5458,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6582,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z194,Z3652,(R Z7507 u24 24),Z194⟩,⟨Z1035,Z4772,Z1035,Z1035⟩,⟨Z1736,Z5616,Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z6810,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z383,Z3875,Z7695,Z383⟩,⟨Z1198,Z5197,Z1198,Z1198⟩,⟨Z1943,Z5947,Z1943,Z1943⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7029,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u12 Z576 12),Z4250,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1360,Z5320,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z6278,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3038,Z7223,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R (R Z7424 u24 24) u80 80),(R u65 Z63 65)⟩,⟨Z941,Z4527,Z941,Z941⟩,⟨(R u93 Z1528 93),Z5510,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6694,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u14 Z264 14),Z3712,Z7541,(R u14 Z264 14)⟩,⟨Z1101,Z4802,Z1101,Z1101⟩,⟨Z1815,Z5663,Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z6840,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3996,Z7755,(R u1 Z415 1)⟩,⟨(R Z1251 u120 120),Z5221,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1971,Z6018,Z1971,Z1971⟩,⟨(R u56 Z2846 56),(R Z7076 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),Z4278,(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨Z1395,Z5346,Z1395,Z1395⟩,⟨(R u108 Z2177 108),(R Z6338 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7253,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R Z7447 u80 80),(R u1 Z101 1)⟩,⟨Z986,Z4570,Z986,Z986⟩,⟨(R u93 Z1580 93),Z5536,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z6760,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z308,Z3758,Z7625,Z308⟩,⟨Z1137,Z4831,Z1137,Z1137⟩,⟨Z1847,Z5712,Z1847,Z1847⟩,⟨(R u113 Z2615 113),(R Z6886 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4028,Z7813,(R (R Z508 u76 76) u78 78)⟩,⟨Z1310,Z5242,Z1310,Z1310⟩,⟨(R u39 Z2000 39),Z6082,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7148,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z776,Z4347,Z776,Z776⟩,⟨Z1415,Z5384,Z1415,Z1415⟩,⟨(R u108 Z2222 108),Z6414,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3263 u125 125),(R Z7301 u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3596,(R Z7479 u80 80),(R u12 Z158 12)⟩,⟨Z1018,Z4655,Z1018,Z1018⟩,⟨(R Z1654 u128 128),Z5580,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2510 113),(R Z6785 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3829,(R Z7656 u24 24),(R Z351 u103 103)⟩,⟨(R Z1171 u24 24),Z4863,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1863,Z5774,Z1863,Z1863⟩,⟨(R u113 Z2720 113),(R Z6944 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z551,Z4207,Z551,Z551⟩,⟨Z1341,Z5271,Z1341,Z1341⟩,⟨(R u56 Z2046 56),(R Z6186 u24 24),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3018,(R Z7193 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z794 12),Z4424,(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R u124 Z1452 124),Z5432,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6494,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3351,Z7351,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35679 ok35679)
