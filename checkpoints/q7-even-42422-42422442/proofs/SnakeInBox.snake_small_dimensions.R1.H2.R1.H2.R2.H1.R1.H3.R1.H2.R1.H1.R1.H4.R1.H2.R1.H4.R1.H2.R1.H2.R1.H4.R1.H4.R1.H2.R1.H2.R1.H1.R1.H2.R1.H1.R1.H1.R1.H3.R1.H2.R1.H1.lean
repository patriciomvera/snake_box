import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s20310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659824472116) (lf 57349) (lf 57349)) (node (lf 1466523) (lf 882795691481792520) (lf 1466523) (lf 1466523)) (lf 16443580645) (lf 3490127)) (node (node (lf 14295408787) (lf 107762541953032) (lf 14295408787) (lf 14295408787)) (node (lf 15503777927) (lf 1107975676205858852) (lf 15503777927) (lf 15503777927)) (lf 9298226494919463764140) (lf 112160655638556)) (node (node (lf 1351717) (lf 1098968479434702884) (lf 1351717) (lf 1351717)) (node (lf 9003002018649834291348) (lf 1153056760509939822) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986913337) (lf 9297933719155262193694)) (node (node (lf 103916265447573) (lf 1130534361507938372) (lf 103916265447573) (lf 103916265447573)) (lf 6241820749) (lf 3522845) (lf 138552693194836))) (node (node (node (lf 1613957) (lf 131953610063926) (lf 1613957) (lf 1613957)) (node (lf 12953559221) (lf 1107967979624333334) (lf 12953559221) (lf 12953559221)) (lf 7449927719) (lf 3539291)) (node (node (lf 10256777044238822162438) (lf 135250333057032) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 44535388921925) (lf 91264834207782) (lf 44535388921925) (lf 44535388921925)) (lf 62129856946225) (lf 7896017197248293535772)) (node (node (lf 126456052375686) (lf 1062940781927301158) (lf 126456052375686) (lf 126456052375686)) (lf 8191327264458147414166) (lf 2056427) (lf 105563719991326)) (node (node (lf 65424767508519) (lf 1107994370387132486) (lf 65424767508519) (lf 65424767508519)) (lf 1826911) (lf 3391789) (lf 98967589650476))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (node (lf 12953575607) (lf 135247849455648) (lf 12953575607) (lf 12953575607)) (lf 16175145191) (lf 3285391)) (node (node (lf 14564139157) (lf 1071941933398343700) (lf 14564139157) (lf 14564139157)) (node (lf 1504262754990161994) (lf 1099005860212703280) (lf 1504262754990161994) (lf 1504262754990161994)) (lf 140753663541480) (lf 7896125283639350624284)) (node (node (lf 1433647) (lf 138004279394352) (lf 1433647) (lf 1433647)) (lf 15101272277) (lf 141304224555201) (lf 100067101294636)) (node (node (lf 9076653869361651925158) (lf 1062968269717995608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12986944728738600517664) (lf 3408183) (lf 7896161321232462676012))) (node (node (node (lf 1433735) (lf 9298239994716249522262) (lf 1433735) (lf 1433735)) (node (lf 1153027620231151800) (lf 1108019656671526944) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68726792233005) (lf 3473789)) (node (node (lf 10478164998020239958042) (lf 138005219033120) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 48933972254741) (lf 1071986461069115472) (lf 48933972254741) (lf 48933972254741)) (lf 139104664461525) (lf 98966650126366)) (node (node (lf 1369155863667154988) (lf 1062950677531951160) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 1810587) (lf 3547567) (lf 131953610063926)) (node (node (lf 499755) (lf 1108015258960576620) (lf 499755) (lf 499755)) (lf 1925351) (lf 3522881) (lf 117659421818926)))) (node (node (node (node (lf 1204357) (lf 7527136373262611120182) (lf 1204357) (lf 1204357)) (node (lf 2056347) (lf 129749620228104) (lf 2056347) (lf 2056347)) (lf 15906676933) (lf 3391829)) (node (node (lf 10537312389) (lf 10402529288) (lf 10537312389) (lf 10537312389)) (node (lf 15638143175) (lf 8781532974780047196196) (lf 15638143175) (lf 15638143175)) (lf 7449960495) (lf 138548935098396)) (node (node (lf 125356406571173) (lf 137999849750566) (lf 125356406571173) (lf 125356406571173)) (lf 65426915254295) (lf 7852597337) (lf 7527082316872943042590)) (node (node (lf 134702859460773) (lf 1130538759554515012) (lf 134702859460773) (lf 134702859460773)) (lf 6241755165) (lf 3473695) (lf 131956428636256))) (node (node (node (lf 1105927) (lf 8855355995265201438784) (lf 1105927) (lf 1105927)) (node (lf 12685058221) (lf 9076861016248450646038) (lf 12685058221) (lf 12685058221)) (lf 16040927463) (lf 3440993)) (node (node (lf 10671546503) (lf 738675560972320788) (lf 10671546503) (lf 10671546503)) (node (lf 12249052440094493458500) (lf 1153040263003439142) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 62129722695761) (lf 7527091322972686172188)) (node (node (lf 11745468587) (lf 1130537658029604902) (lf 11745468587) (lf 11745468587)) (lf 1777753) (lf 14020088513050138345532) (lf 9298077834343338311710)) (node (node (lf 93696104730989123407855654) (lf 138003205521488) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 778327) (lf 3408175) (lf 9297978762848117375020))) (node (node (node (lf 145136138895364) (lf 8855401037858544992332) (lf 145136138895364) (lf 145136138895364)) (node (lf 12819292319) (lf 1107993268392067104) (lf 12819292319) (lf 12819292319)) (lf 16040960235) (lf 3539313)) (node (node (lf 118759605059732) (lf 85222218137622) (lf 118759605059732) (lf 118759605059732)) (node (lf 7584096337) (lf 140753326932016) (lf 7584096337) (lf 7584096337)) (lf 16577896691) (lf 7896161312436369653788)) (node (node (lf 11142112670088899674150) (lf 138004682096688) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 778333) (lf 141304157438144) (lf 138550008840236)) (node (node (lf 9076653868811560468630) (lf 1130537661385048152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 141302345490649) (lf 3309881) (lf 9298122878036193493036))) (node (node (node (lf 10134659219) (lf 138554572243056) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 7231871364596804927524) (lf 1613893) (lf 1613893)) (lf 132507057873069) (lf 86871887822876)) (node (node (lf 1302559) (lf 90170355744804) (lf 1302559) (lf 1302559)) (node (lf 102762974726248130400632900) (lf 1153051261475323992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1135041812513849524) (lf 116558836432926)) (node (node (lf 12148170899) (lf 1130538758749208632) (lf 12148170899) (lf 12148170899)) (lf 1826971) (lf 3260681) (lf 116561118134336)) (node (node (lf 1007667) (lf 1108016360619688046) (lf 1007667) (lf 1007667)) (lf 1876069) (lf 3227973) (lf 100067638165556)))) (node (node (node (node (lf 1409359877) (lf 7822338321638029361206) (lf 1409359877) (lf 1409359877)) (node (lf 4362575901) (lf 140751984590856) (lf 4362575901) (lf 4362575901)) (lf 15369543845) (lf 3490135)) (node (node (lf 14295408773) (lf 127553751547912) (lf 14295408773) (lf 14295408773)) (node (lf 15570878660) (lf 1062939679261327396) (lf 15570878660) (lf 15570878660)) (lf 1080995317913796782) (lf 7084324429206577840156)) (node (node (lf 56628540203047) (lf 891803996086911014) (lf 56628540203047) (lf 56628540203047)) (lf 103367511432038939215151126) (lf 1693418338862694456) (lf 98966650126366)) (node (node (lf 9002857885867424759956) (lf 1044943975603830854) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16980386013) (lf 3195173) (lf 2064508))) (node (node (node (lf 2617434119) (lf 8855392024062220468288) (lf 2617434119) (lf 2617434119)) (node (lf 16980091037) (lf 1107975676205760544) (lf 16980091037) (lf 16980091037)) (lf 16577847527) (lf 3162467)) (node (node (lf 14429642887) (lf 882790749048438804) (lf 14429642887) (lf 14429642887)) (node (lf 130306960629957) (lf 1062957271447273520) (lf 130306960629957) (lf 130306960629957)) (lf 13577312605488510795824) (lf 100066027552796)) (node (node (lf 59926672416805) (lf 107762541953072) (lf 59926672416805) (lf 59926672416805)) (lf 6510288981) (lf 141304224719037) (lf 9298113863140357341214)) (node (node (lf 105015777091751) (lf 130852286480464) (lf 105015777091751) (lf 105015777091751)) (lf 15101321375) (lf 3178801) (lf 7896071249239915102252))) (node (node (node (lf 1286277) (lf 9298239989218691383372) (lf 1286277) (lf 1286277)) (node (lf 96716463925156082222497824) (lf 1108004263508508704) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 9224444023324234301610) (lf 3449251)) (node (node (lf 237595) (lf 1071941933532561430) (lf 237595) (lf 237595)) (node (lf 14430150867) (lf 1062957271447371844) (lf 14430150867) (lf 14430150867)) (lf 9224480056519836713138) (lf 8855401011470265925660)) (node (node (lf 1071961176664260774) (lf 138005219033136) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 778315) (lf 3187075) (lf 138550143057966)) (node (node (lf 4362543159) (lf 1130534363923857512) (lf 4362543159) (lf 4362543159)) (lf 140752589668572) (lf 3473723) (lf 7896026214343152943150))) (node (node (node (lf 14161207443) (lf 85222217662472) (lf 14161207443) (lf 14161207443)) (node (lf 1459221260487139332) (lf 882795691481890852) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 132507057823917) (lf 7822131141761518780444)) (node (node (lf 10551960982613777399830) (lf 891802896575283236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 119311307415701) (lf 1153056759033544792) (lf 119311307415701) (lf 119311307415701)) (lf 65428660084791) (lf 138549069316126)) (node (node (lf 1089971177462849682) (lf 107762542051396) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 2056395) (lf 3522827) (lf 1572928)) (node (node (lf 1548459) (lf 1130538762775740532) (lf 1548459) (lf 1548459)) (lf 7047258149) (lf 3293511) (lf 105565196386356)))) (node (node (node (node (lf 4630683653) (lf 116560447045686) (lf 4630683653) (lf 4630683653)) (node (lf 8389107765) (lf 738671705970737172) (lf 8389107765) (lf 8389107765)) (lf 7047274567) (lf 3391835)) (node (node (lf 7822230220957683957892) (lf 130852286480392) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 614411) (lf 140748494864420) (lf 614411) (lf 614411)) (lf 131407344877742) (lf 8855211860285916020764)) (node (node (lf 100617059360903) (lf 972868789379727398) (lf 100617059360903) (lf 100617059360903)) (lf 135804116164807) (lf 1007731) (lf 7822284265248361283614)) (node (node (lf 1499191) (lf 1071965573368102982) (lf 1499191) (lf 1499191)) (lf 14832803997) (lf 3162407) (lf 7822230229749414133804))) (node (node (node (lf 1368199) (lf 9298122889031309770816) (lf 1368199) (lf 1368199)) (node (lf 4362592287) (lf 107756703318048) (lf 4362592287) (lf 4362592287)) (lf 16577781927) (lf 3228009)) (node (node (lf 7896026205551422750854) (lf 137998642053140) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 6376005703) (lf 130849266335792) (lf 6376005703) (lf 6376005703)) (lf 141303419363561) (lf 8855301932278463594524)) (node (node (lf 11611234469) (lf 10402529328) (lf 11611234469) (lf 11611234469)) (lf 14564384981) (lf 9445872513899808129212) (lf 117658348077086)) (node (node (lf 135801968418983) (lf 135250333057104) (lf 135801968418983) (lf 135801968418983)) (lf 53332555800657) (lf 3424565) (lf 7822338316140471222316))) (node (node (node (lf 1679517) (lf 117661971955796) (lf 1679517) (lf 1679517)) (node (lf 11806208975238511067168) (lf 1099008059235991584) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 68727060930637) (lf 3375485)) (node (node (lf 1269907) (lf 130852286480416) (lf 1269907) (lf 1269907)) (node (lf 1089988771796639890) (lf 9076861042636729712710) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7852433461) (lf 131951865233436)) (node (node (lf 62126769446957) (lf 1130512370469748792) (lf 62126769446957) (lf 62126769446957)) (lf 1827037) (lf 3416479) (lf 138550545711156)) (node (node (lf 12953526455) (lf 1099008061853302892) (lf 12953526455) (lf 12953526455)) (lf 1594336947366314084) (lf 3408193) (lf 112161863598126))) (node (node (node (lf 46732801187861) (lf 137999849668616) (lf 46732801187861) (lf 46732801187861)) (node (lf 1630279) (lf 1044925280483147812) (lf 1630279) (lf 1630279)) (lf 9298240007368016167116) (lf 94568469331996)) (node (node (lf 53328528793629) (lf 972867689868099620) (lf 53328528793629) (lf 53328528793629)) (node (lf 8117540287063797563540) (lf 9076870070726705397868) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1112522164304265398) (lf 7527046288075924013086)) (node (node (lf 64324987297813) (lf 1130531062973005892) (lf 64324987297813) (lf 64324987297813)) (lf 6510321749) (lf 3391773) (lf 138552156323916)) (node (node (lf 1564843) (lf 129749620097032) (lf 1564843) (lf 1564843)) (lf 7852564549) (lf 3490125) (lf 112162266251316))))) (node (node (node (node (node (lf 155653) (lf 9298239976024551850036) (lf 155653) (lf 155653)) (node (lf 2056371) (lf 90165322481672) (lf 2056371) (lf 2056371)) (lf 15638241477) (lf 3539279)) (node (node (lf 99516339626131) (lf 138001863180296) (lf 99516339626131) (lf 99516339626131)) (node (lf 126458200121478) (lf 140748494602276) (lf 126458200121478) (lf 126458200121478)) (lf 9298240007367613317292) (lf 116558702215196)) (node (node (lf 1315079681447600132) (lf 1107975678689460260) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 1761367) (lf 7986815065) (lf 94568603549726)) (node (node (lf 101716973625493) (lf 1098986071620747332) (lf 101716973625493) (lf 101716973625493)) (lf 8389369941) (lf 3359007) (lf 1736788))) (node (node (node (lf 11074183301) (lf 138550679928886) (lf 11074183301) (lf 11074183301)) (node (lf 12953559213) (lf 738672805482364950) (lf 12953559213) (lf 12953559213)) (lf 7986798663) (lf 3318163)) (node (node (lf 10671546515) (lf 138005219033096) (lf 10671546515) (lf 10671546515)) (node (lf 59928551710789) (lf 8707745999584586399782) (lf 59928551710789) (lf 59928551710789)) (lf 62129856913489) (lf 9297969746852769595420)) (node (node (lf 1035927981531652230) (lf 1130533259983028262) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 9076798002144061571222) (lf 14020088513050675347548) (lf 7822338308443889827870)) (node (node (lf 30239992635415) (lf 1130538759688732742) (lf 30239992635415) (lf 30239992635415)) (lf 6510338135) (lf 3457325) (lf 7084369473998944649260))) (node (node (node (lf 145136138895364) (lf 7896161338824648720460) (lf 145136138895364) (lf 145136138895364)) (node (lf 12953575599) (lf 17180262432) (lf 12953575599) (lf 12953575599)) (lf 16175145189) (lf 3342703)) (node (node (lf 12349259924) (lf 738675561106538518) (lf 12349259924) (lf 12349259924)) (node (lf 1504262754990112838) (lf 1071986461069115440) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 140753663525096) (lf 8855355975473992138780)) (node (node (lf 26941189349415) (lf 129752774836272) (lf 26941189349415) (lf 26941189349415)) (lf 15101272277) (lf 141303419248833) (lf 105564659515436)) (node (node (lf 9076653869361651925142) (lf 1130533263338471512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738600452128) (lf 3424567) (lf 9298113870836938735660))) (node (node (node (lf 1433759) (lf 131955757547606) (lf 1433759) (lf 1433759)) (node (lf 140750441922748) (lf 140753863868448) (lf 140750441922748) (lf 140750441922748)) (lf 110016382146554406048989228) (lf 3506557)) (node (node (lf 10478164998020038606868) (lf 17181138976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 64327403610133) (lf 1108015258624950352) (lf 64327403610133) (lf 64327403610133)) (lf 139104664330421) (lf 100066161770526)) (node (node (lf 1466419) (lf 1130533261190987832) (lf 1466419) (lf 1466419)) (lf 1827027) (lf 3178761) (lf 138550679928886)) (node (node (lf 499739) (lf 1130538762238869612) (lf 499739) (lf 499739)) (lf 1990887) (lf 3547567) (lf 131953073193006)))) (node (node (node (node (lf 1204359) (lf 8855301946572114755638) (lf 1204359) (lf 1204359)) (node (lf 9224227824150015983770) (lf 1062957271447273480) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15906676901) (lf 3424597)) (node (node (lf 12147990677) (lf 16844980232) (lf 12147990677) (lf 12147990677)) (node (lf 15638143173) (lf 891802891542118436) (lf 15638143173) (lf 15638143173)) (lf 13503521126143666995246) (lf 1277980)) (node (node (lf 125355869642884) (lf 1130504672680280102) (lf 125355869642884) (lf 125355869642884)) (lf 47834326425623) (lf 7852597305) (lf 7822230222052832739358)) (node (node (lf 134702859460757) (lf 140750642962500) (lf 134702859460757) (lf 134702859460757)) (lf 8389369885) (lf 3490079) (lf 1835104))) (node (node (node (lf 1543577607) (lf 9298077853035035983936) (lf 1543577607) (lf 1543577607)) (node (lf 12685058205) (lf 90163174998048) (lf 12685058205) (lf 12685058205)) (lf 16577798375) (lf 3490145)) (node (node (lf 12282224791) (lf 747682760227078164) (lf 12282224791) (lf 12282224791)) (node (lf 12249124504285802504266) (lf 9003074048749571244070) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 62129722695729) (lf 7822239228152575868956)) (node (node (lf 15772000427) (lf 1107976778201088038) (lf 15772000427) (lf 15772000427)) (lf 53332287348821) (lf 114852565098911132447113276) (lf 112160789856286)) (node (node (lf 93696104730989123407855638) (lf 138004279394384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6376054815) (lf 3457327) (lf 100067101294636))) (node (node (node (lf 17716813830) (lf 9298122895628379537484) (lf 17716813830) (lf 17716813830)) (node (lf 1581121) (lf 1107994367903711264) (lf 1581121) (lf 1581121)) (lf 15906726091) (lf 3252619)) (node (node (lf 14497022102) (lf 1044920335768289302) (lf 14497022102) (lf 14497022102)) (node (lf 62128917192781) (lf 1099009158747635760) (lf 62128917192781) (lf 62128917192781)) (lf 16443662547) (lf 8855392004271011168284)) (node (node (lf 11142328850567662002218) (lf 134150821412912) (lf 11142328850567662002218) (lf 11142328850567662002218)) (lf 761939) (lf 1157563658807279808) (lf 1409068)) (node (node (lf 1515577) (lf 1062977065811017832) (lf 1515577) (lf 1515577)) (lf 1153045214564942040) (lf 3359035) (lf 117659287601196))) (node (node (node (lf 12013707411) (lf 10402881584) (lf 12013707411) (lf 12013707411)) (node (lf 55531042086981) (lf 747687703466000420) (lf 55531042086981) (lf 55531042086981)) (lf 139104127639725) (lf 6346391615862070296604)) (node (node (lf 10551960966121102983190) (lf 137999715532836) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 102762974726248130400632852) (lf 9076870059731589120088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1103514964915290292) (lf 117658348077086)) (node (node (lf 16308936883) (lf 140749837656120) (lf 16308936883) (lf 16308936883)) (lf 1728715) (lf 3293449) (lf 117660629778496)) (node (node (lf 94905178124558540946620442) (lf 1108016358472204398) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7315726437) (lf 3293509) (lf 7527136372163099492404)))) (node (node (node (node (lf 2483101701) (lf 7896125297933001785398) (lf 2483101701) (lf 2483101701)) (node (lf 8389140541) (lf 1099008059235991560) (lf 8389140541) (lf 8389140541)) (lf 1892455) (lf 3277145)) (node (node (lf 14295670933) (lf 138004279394312) (lf 14295670933) (lf 14295670933)) (node (lf 15571026118) (lf 1071946878650286116) (lf 15571026118) (lf 15571026118)) (lf 1080995317913796782) (lf 7527046286976412385308)) (node (node (lf 1324087980348203014) (lf 1130512369261789222) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 135804250415303) (lf 1693418338057388088) (lf 7896026205547059920926)) (node (node (lf 9002839869819446395028) (lf 1130531063107223622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101304989) (lf 3227941) (lf 95669054717996))) (node (node (node (lf 4764917767) (lf 9298113881832055013440) (lf 4764917767) (lf 4764917767)) (node (lf 1564735) (lf 91262686642208) (lf 1564735) (lf 1564735)) (lf 16040911047) (lf 3195235)) (node (node (lf 14429905047) (lf 891797948303196180) (lf 14429905047) (lf 14429905047)) (node (lf 15906480325) (lf 118753162035248) (lf 15906480325) (lf 15906480325)) (lf 13577312605488242360368) (lf 7527136358968959959068)) (node (node (lf 90673421238059478307651620) (lf 138001863180336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1549291054346977364) (lf 141304224653533) (lf 116558836432926)) (node (node (lf 101717107859607) (lf 138004682096720) (lf 101717107859607) (lf 101717107859607)) (lf 14967038111) (lf 3244337) (lf 8855301941074556616748))) (node (node (node (lf 1417349) (lf 131955086458956) (lf 1417349) (lf 1417349)) (node (lf 11806208975238779568176) (lf 140751984590880) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1941613) (lf 3539321)) (node (node (lf 253979) (lf 90170355646496) (lf 253979) (lf 253979)) (node (lf 16309199059) (lf 1153040265016705092) (lf 16309199059) (lf 16309199059)) (lf 2007157) (lf 9298122869240100470812)) (node (node (lf 35737416622125) (lf 17181138992) (lf 35737416622125) (lf 35737416622125)) (lf 680011) (lf 3195139) (lf 1425454)) (node (node (lf 4362543157) (lf 1099005862830047336) (lf 4362543157) (lf 4362543157)) (lf 140752589668568) (lf 3506491) (lf 100067235512366))) (node (node (node (lf 14161436819) (lf 10402136072) (lf 14161436819) (lf 14161436819)) (node (lf 14295867589) (lf 891802890870849572) (lf 14295867589) (lf 14295867589)) (lf 139104396091597) (lf 7895918118056491204636)) (node (node (lf 12819095703) (lf 1130512369127571492) (lf 12819095703) (lf 12819095703)) (node (lf 134705007206549) (lf 8781713156148537688168) (lf 134705007206549) (lf 134705007206549)) (lf 135805928259798) (lf 1294366)) (node (node (lf 1482805) (lf 138001863278660) (lf 1482805) (lf 1482805)) (lf 1663131) (lf 3195157) (lf 116561923440716)) (node (node (lf 1548443) (lf 140753863868443) (lf 1548443) (lf 1548443)) (lf 7852630117) (lf 3342663) (lf 7822338320538517733428)))) (node (node (node (node (lf 4630814725) (lf 9298122883533751631926) (lf 4630814725) (lf 4630814725)) (node (lf 4094009373) (lf 738671708118220820) (lf 4094009373) (lf 4094009373)) (lf 7047274535) (lf 3440987)) (node (node (lf 1237015) (lf 138004682096648) (lf 1237015) (lf 1237015)) (node (lf 15772262603) (lf 1153040262869221412) (lf 15772262603) (lf 15772262603)) (lf 1974385) (lf 9297933718055750565916)) (node (node (lf 100067236438150) (lf 1130522264866586662) (lf 100067236438150) (lf 100067236438150)) (lf 135804653068487) (lf 1007723) (lf 7896071241543333707806)) (node (node (lf 31339772796967) (lf 1130534361642156102) (lf 31339772796967) (lf 31339772796967)) (lf 16980353229) (lf 3211559) (lf 7896017206044386557996))) (node (node (node (lf 1630343) (lf 117660629778496) (lf 1630343) (lf 1630343)) (node (lf 4228309039) (lf 5369102368) (lf 4228309039) (lf 4228309039)) (lf 15503777959) (lf 3309929)) (node (node (lf 12416376981) (lf 1044920335634071572) (lf 12416376981) (lf 12416376981)) (node (lf 7449747527) (lf 135247849717808) (lf 7449747527) (lf 7449747527)) (lf 141303419347177) (lf 9298023790048298139676)) (node (node (lf 15906218155) (lf 16844980272) (lf 15906218155) (lf 15906218155)) (lf 15101272279) (lf 9335178535360133824700) (lf 9298239963929923944478)) (node (node (lf 135802505322663) (lf 138005219033168) (lf 135802505322663) (lf 135802505322663)) (lf 53332555735073) (lf 3506485) (lf 7896125292435443646508))) (node (node (node (lf 1679533) (lf 131955623329876) (lf 1679533) (lf 1679533)) (node (lf 11806208974138999439392) (lf 1108015258624950304) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 68727060930605) (lf 3391869)) (node (node (lf 1286173) (lf 135247849324571) (lf 1286173) (lf 1286173)) (node (lf 1744981) (lf 1098997064119550032) (lf 1744981) (lf 1744981)) (lf 68727329169461) (lf 138548935098396)) (node (node (lf 1369129474381430828) (lf 138001057972280) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1810643) (lf 3449251) (lf 1474612)) (node (node (lf 12953526453) (lf 1130537662727225452) (lf 12953526453) (lf 12953526453)) (lf 1892581) (lf 3440961) (lf 7896161322331974303790))) (node (node (node (lf 10182981059645083369476) (lf 10402267144) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1468229559387742214) (lf 1062939679261065252) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 9298240007368016167084) (lf 98966515908636)) (node (node (lf 53330676293663) (lf 1044925283906158628) (lf 53330676293663) (lf 53330676293663)) (node (lf 9003002018649834406036) (lf 9076897092324469669996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 135805122822326) (lf 7822194193255813709854)) (node (node (lf 93091568025198314593337364) (lf 1062957274601717828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510321741) (lf 3440925) (lf 1671244)) (node (node (lf 1564827) (lf 134148203479048) (lf 1564827) (lf 1564827)) (lf 7852564517) (lf 3539277) (lf 7896161325630509187124))))) (node (node (node (node (node (lf 1161938600137375748) (lf 131953475846196) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1400987) (lf 1062939679260966920) (lf 1400987) (lf 1400987)) (lf 15638241445) (lf 3244369)) (node (node (lf 117108525670547) (lf 108862053597192) (lf 117108525670547) (lf 117108525670547)) (node (lf 14564253893) (lf 828752496758816804) (lf 14564253893) (lf 14564253893)) (lf 1957999) (lf 123155772080156)) (node (node (lf 1315106069726666756) (lf 140748495478820) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 65426915254343) (lf 7986815033) (lf 9297942726354516951070)) (node (node (lf 134702591025317) (lf 1130537660042870852) (lf 134702591025317) (lf 134702591025317)) (lf 6241820701) (lf 3408159) (lf 131955757547606))) (node (node (node (lf 13221666949) (lf 7822338327135587500096) (lf 13221666949) (lf 13221666949)) (node (lf 12953559197) (lf 738672807629848598) (lf 12953559197) (lf 12953559197)) (lf 7986798631) (lf 3375457)) (node (node (lf 12282159251) (lf 17181138952) (lf 12282159251) (lf 12282159251)) (node (lf 51132727140421) (lf 1062940778772955174) (lf 51132727140421) (lf 51132727140421)) (lf 62129856913457) (lf 98966515908636)) (node (node (lf 3154485291) (lf 1071947981182058534) (lf 3154485291) (lf 3154485291)) (lf 9076770979996205891734) (lf 14020088513050675347516) (lf 7896125284738862252062)) (node (node (lf 65424633258007) (lf 140750777180230) (lf 65424633258007) (lf 65424633258007)) (lf 794719) (lf 3506477) (lf 7822239236948668891180))) (node (node (node (lf 145136138895364) (lf 9298113888429124780108) (lf 145136138895364) (lf 145136138895364)) (node (lf 12953575583) (lf 1107986671322202144) (lf 12953575583) (lf 12953575583)) (lf 131957033582820) (lf 3457393)) (node (node (lf 14496743572) (lf 85222217875478) (lf 14496743572) (lf 14496743572)) (node (lf 6510223437) (lf 1099008059235991600) (lf 6510223437) (lf 6510223437)) (lf 1990771) (lf 9298077833243826683932)) (node (node (lf 34637904994343) (lf 138004547862576) (lf 34637904994343) (lf 34637904994343)) (lf 1777877) (lf 141304157569248) (lf 112161729380396)) (node (node (lf 9076626847213796245654) (lf 1071975468972752984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12986944728738332016672) (lf 3506487) (lf 116559775957036))) (node (node (node (lf 11678236806) (lf 138552827412566) (lf 11678236806) (lf 11678236806)) (node (lf 140750441922744) (lf 140753998102560) (lf 140750441922744) (lf 140750441922744)) (lf 139104396091627) (lf 3539325)) (node (node (lf 12684861589) (lf 17181925408) (lf 12684861589) (lf 12684861589)) (node (lf 64327672045589) (lf 1108016358136594512) (lf 64327672045589) (lf 64327672045589)) (lf 1135041812513980628) (lf 105563719991326)) (node (node (lf 3691421747) (lf 1071957876786708536) (lf 3691421747) (lf 3691421747)) (lf 1827019) (lf 3211529) (lf 1490998)) (node (node (lf 516147) (lf 1099009161364930670) (lf 516147) (lf 516147)) (lf 1990891) (lf 3178821) (lf 138550143057966)))) (node (node (node (node (lf 9798992004) (lf 9298023804341949300790) (lf 9798992004) (lf 9798992004)) (node (lf 4362575925) (lf 129749620490248) (lf 4362575925) (lf 4362575925)) (lf 16443547845) (lf 3539285)) (node (node (lf 14295474325) (lf 118757658394632) (lf 14295474325) (lf 14295474325)) (node (lf 127557845958852) (lf 972867685371740196) (lf 127557845958852) (lf 127557845958852)) (lf 132507192058031) (lf 6641602571436743295004)) (node (node (lf 125356406513796) (lf 882796796832153638) (lf 125356406513796) (lf 125356406513796)) (lf 65426781003799) (lf 7852466233) (lf 7896017198347805163550)) (node (node (lf 134702322458773) (lf 108862053679174) (lf 134702322458773) (lf 134702322458773)) (lf 15101305045) (lf 3522847) (lf 138554572243056))) (node (node (node (lf 2617319431) (lf 112163071557696) (lf 2617319431) (lf 2617319431)) (node (lf 16980091061) (lf 90165322481696) (lf 16980091061) (lf 16980091061)) (lf 15638257863) (lf 3514795)) (node (node (lf 14429708439) (lf 85222083657748) (lf 14429708439) (lf 14429708439)) (node (lf 12249124504285601153092) (lf 9076861025044543668262) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 62129722499121) (lf 7896026204447548293148)) (node (node (lf 128654538801323) (lf 1130538757541249062) (lf 128654538801323) (lf 128654538801323)) (lf 5973401685) (lf 141304224719085) (lf 7896161313535881281566)) (node (node (lf 101717107957927) (lf 129752774836304) (lf 101717107957927) (lf 101717107957927)) (lf 778271) (lf 3506479) (lf 7527136367765052981292))) (node (node (node (lf 17716813828) (lf 117661435084876) (lf 17716813828) (lf 17716813828)) (node (lf 35738221944865) (lf 134148203872288) (lf 35738221944865) (lf 35738221944865)) (lf 15906726059) (lf 3375481)) (node (node (lf 14497022100) (lf 1130531059885998102) (lf 14497022100) (lf 14497022100)) (node (lf 1513271053890756684) (lf 1108016358136594480) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 16577880275) (lf 9298113862040845713436)) (node (node (lf 11745452199) (lf 138005084799024) (lf 11745452199) (lf 11745452199)) (lf 761931) (lf 141303352131776) (lf 100067235512366)) (node (node (lf 35737953558581) (lf 1130533264412213352) (lf 35737953558581) (lf 35737953558581)) (lf 123709958095064) (lf 3391803) (lf 131952938975276))) (node (node (node (lf 14161191059) (lf 130852286586990) (lf 14161191059) (lf 14161191059)) (node (lf 1459212463857246212) (lf 8707610890496253411364) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 139104396091621) (lf 7084261378811794538524)) (node (node (lf 86441664369572614550798358) (lf 828752501791981604) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 119311307530437) (lf 1153052360986968152) (lf 119311307530437) (lf 119311307530437)) (lf 1135041811574325428) (lf 123155906297886)) (node (node (lf 12282388627) (lf 891820488761327684) (lf 12282388627) (lf 12282388627)) (lf 2056403) (lf 3326217) (lf 123158187999296)) (node (node (lf 1564861) (lf 1130538762373087342) (lf 1564861) (lf 1564861)) (lf 7852597349) (lf 3342661) (lf 7822284277342989189172)))) (node (node (node (node (lf 4630585349) (lf 112162400469046) (lf 4630585349) (lf 4630585349)) (node (lf 4094074925) (lf 1108015258624950280) (lf 4094074925) (lf 4094074925)) (lf 7449944167) (lf 3342681)) (node (node (lf 99516339626117) (lf 129752774836232) (lf 99516339626117) (lf 99516339626117)) (node (lf 15571026116) (lf 1098968476817162276) (lf 15571026116) (lf 15571026116)) (lf 131957436268718) (lf 7822194192156302082076)) (node (node (lf 1324114368627269638) (lf 91269867634726) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 119311441649815) (lf 1693417238545760312) (lf 100066161770526)) (node (node (lf 9002857884217955877012) (lf 1062958374113345606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832804045) (lf 3309861) (lf 6715425585324827770924))) (node (node (node (lf 4765048839) (lf 116561118134336) (lf 4765048839) (lf 4765048839)) (node (lf 4362592311) (lf 1062940778772611104) (lf 4362592311) (lf 4362592311)) (lf 16040911015) (lf 3178857)) (node (node (lf 118209782145171) (lf 1130512368053829652) (lf 118209782145171) (lf 118209782145171)) (node (lf 1062970472097464516) (lf 127550328799280) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192107241) (lf 7822284264148849655836)) (node (node (lf 11068532865974057410602) (lf 108862053597232) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 123709622509781) (lf 9445872513900345131196) (lf 8855401012569777553438)) (node (node (lf 135802102669479) (lf 134148673929296) (lf 135802102669479) (lf 135802102669479)) (lf 123160269340830) (lf 3309873) (lf 9298023798844391161900))) (node (node (node (lf 1679493) (lf 138552156323916) (lf 1679493) (lf 1679493)) (node (lf 11806208975238779568160) (lf 1108013059601661984) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 68726792478797) (lf 3187075)) (node (node (lf 1286299) (lf 91269867290656) (lf 1286299) (lf 1286299)) (node (lf 14295916691) (lf 8781713136357328388164) (lf 14295916691) (lf 14295916691)) (lf 8389566549) (lf 117658213859356)) (node (node (lf 62125695688749) (lf 882806692436803640) (lf 62125695688749) (lf 62125695688749)) (lf 1007699) (lf 3219847) (lf 100067638165556)) (node (node (lf 1405158271937331252) (lf 1071986464089030764) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 140752589652184) (lf 3350935) (lf 105564793733166))) (node (node (node (lf 7748434236364146507923) (lf 90170355646472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14295801989) (lf 90165322580004) (lf 14295801989) (lf 14295801989)) (lf 139104396091565) (lf 9297870667660967264284)) (node (node (lf 999903581552459926) (lf 90170356006948) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 134704470204565) (lf 9076861061328427384936) (lf 134704470204565) (lf 134704470204565)) (lf 135805928259766) (lf 6715389548831227346974)) (node (node (lf 31339638464533) (lf 972885282054144068) (lf 31339638464533) (lf 31339638464533)) (lf 9224371956932425629850) (lf 3162391) (lf 117661435084876)) (node (node (lf 2056381) (lf 1062930883167813640) (lf 2056381) (lf 2056381)) (lf 7315693637) (lf 3391821) (lf 8855355988668131672116)))) (node (node (node (node (lf 1220741) (lf 117659958689846) (lf 1220741) (lf 1220741)) (node (lf 8389107757) (lf 81369229557780) (lf 8389107757) (lf 8389107757)) (lf 7986864231) (lf 3473755)) (node (node (lf 47832446984211) (lf 134150821412872) (lf 47832446984211) (lf 47832446984211)) (node (lf 15705145547) (lf 8781713118765142343716) (lf 15705145547) (lf 15705145547)) (lf 62129856946281) (lf 94568469331996)) (node (node (lf 126456052433063) (lf 1044926383417786406) (lf 126456052433063) (lf 126456052433063)) (lf 135804116066455) (lf 2072827) (lf 8855301933377975222302)) (node (node (lf 31339772796951) (lf 1098987171132375110) (lf 31339772796951) (lf 31339772796951)) (lf 14832738461) (lf 3309863) (lf 8855247897879028072492))) (node (node (node (lf 11208417415) (lf 9298239982621621616704) (lf 11208417415) (lf 11208417415)) (node (lf 4228309023) (lf 129749620228128) (lf 4228309023) (lf 4228309023)) (lf 1908841) (lf 3342697)) (node (node (lf 14563860629) (lf 1062934734143586324) (lf 14563860629) (lf 14563860629)) (node (lf 12322920488879407054918) (lf 1062977062656868400) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 132507124990184) (lf 105563585773596)) (node (node (lf 15906218149) (lf 118757658394672) (lf 15906218149) (lf 15906218149)) (lf 15101272279) (lf 141304224686305) (lf 131951999451166)) (node (node (lf 135801968320663) (lf 17181925456) (lf 135801968320663) (lf 135801968320663)) (lf 53332287299617) (lf 3522869) (lf 9298077842039919706156))) (node (node (node (lf 112161730035844) (lf 138552693194836) (lf 112161730035844) (lf 112161730035844)) (node (lf 106115624304824) (lf 140753326932000) (lf 106115624304824) (lf 106115624304824)) (lf 62129722466349) (lf 3416479)) (node (node (lf 10478020867438799962132) (lf 135250333057056) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 64327135158293) (lf 1062977062656868432) (lf 64327135158293) (lf 64327135158293)) (lf 139104664576213) (lf 94568603549726)) (node (node (lf 1369155862660497452) (lf 972878684984377400) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1810635) (lf 3482023) (lf 116560447045686)) (node (node (lf 105565532897460) (lf 1108015258624950299) (lf 105565532897460) (lf 105565532897460)) (lf 1925349) (lf 3473729) (lf 116559910174766))) (node (node (node (lf 10537312403) (lf 16844718088) (lf 10537312403) (lf 10537312403)) (node (lf 15503909063) (lf 1071946878650023972) (lf 15503909063) (lf 15503909063)) (lf 8855504637150434525356) (lf 100066027552796)) (node (node (lf 53330676293661) (lf 1062939682415673380) (lf 53330676293661) (lf 53330676293661)) (node (lf 9002984002601856041108) (lf 1153055660864077932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986913385) (lf 7895981169550786134046)) (node (node (lf 134702591025331) (lf 1130533261996294212) (lf 134702591025331) (lf 134702591025331)) (lf 8389402717) (lf 3473693) (lf 117661971955796)) (node (node (lf 2056383) (lf 135247849324552) (lf 2056383) (lf 2056383)) (lf 6778560549) (lf 3359055) (lf 116560312827956))))) (node (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (node (lf 2056363) (lf 5369102344) (lf 2056363) (lf 2056363)) (lf 16443613413) (lf 3375445)) (node (node (lf 117110136283283) (lf 138001997414408) (lf 117110136283283) (lf 117110136283283)) (node (lf 15637995717) (lf 882795692287361060) (lf 15637995717) (lf 15637995717)) (lf 7584210991) (lf 131951865233436)) (node (node (lf 1315106070263537668) (lf 91269867372582) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 48934106488855) (lf 7986683961) (lf 95668115193886)) (node (node (lf 134702591025301) (lf 1107993270875504708) (lf 134702591025301) (lf 134702591025301)) (lf 8389369933) (lf 3440927) (lf 1753174))) (node (node (node (lf 13221798021) (lf 7896125303430559924288) (lf 13221798021) (lf 13221798021)) (node (lf 16980123837) (lf 1153040261929697302) (lf 16980123837) (lf 16980123837)) (lf 6912794663) (lf 3408225)) (node (node (lf 14429642899) (lf 85222083526676) (lf 14429642899) (lf 14429642899)) (node (lf 59928820162629) (lf 9002983976757023670310) (lf 59928820162629) (lf 59928820162629)) (lf 62129856716849) (lf 7084369465202851627036)) (node (node (lf 3154468875) (lf 1098969578946330662) (lf 3154468875) (lf 3154468875)) (lf 9076798002144061472918) (lf 14020088513050675216444) (lf 8855355976573503766558)) (node (node (lf 65424633159703) (lf 140754334302278) (lf 65424633159703) (lf 65424633159703)) (lf 6510338079) (lf 3522861) (lf 7896026213243641315372))) (node (node (node (lf 145136138895364) (lf 116561923440716) (lf 145136138895364) (lf 145136138895364)) (node (lf 12819292335) (lf 1098986069003108384) (lf 12819292335) (lf 12819292335)) (lf 7449976939) (lf 3482023)) (node (node (lf 118759605059732) (lf 1130512368188047382) (lf 118759605059732) (lf 118759605059732)) (node (lf 7583965261) (lf 1108015258624950320) (lf 7583965261) (lf 7583965261)) (lf 7986913395) (lf 112160655638556)) (node (node (lf 61026184060967) (lf 130852286480432) (lf 61026184060967) (lf 61026184060967)) (lf 1843417) (lf 141304157569216) (lf 131952938975276)) (node (node (lf 9076653869361651826838) (lf 1130534362850115672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12986944727638820388896) (lf 3522871) (lf 8855401020266358947884))) (node (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (node (lf 140750441906360) (lf 747687701318516772) (lf 140750441906360) (lf 140750441906360)) (lf 132507057873101) (lf 3383707)) (node (node (lf 990895282651873428) (lf 747687708499165220) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 64327135043605) (lf 9076861052532334362712) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980596) (lf 112160789856286)) (node (node (lf 12282405043) (lf 1130534360702631992) (lf 12282405043) (lf 12282405043)) (lf 2056415) (lf 3227913) (lf 112163071557696)) (node (node (lf 516139) (lf 1130537662861443182) (lf 516139) (lf 516139)) (lf 133056612319460) (lf 3195205) (lf 7896026217641687826484)))) (node (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (node (lf 4362575917) (lf 1062968266563715080) (lf 4362575917) (lf 4362575917)) (lf 16443547813) (lf 3424599)) (node (node (lf 12147925125) (lf 138003205521416) (lf 12147925125) (lf 12147925125)) (node (lf 14497136836) (lf 1044925280483409956) (lf 14497136836) (lf 14497136836)) (lf 131957436268774) (lf 6715389547731715719196)) (node (node (lf 1026919682631049348) (lf 1130511269750145062) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 65426780905495) (lf 7047159865) (lf 9297969747952281223198)) (node (node (lf 6936804533563976614036) (lf 138001997496390) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101305037) (lf 3244321) (lf 1966192))) (node (node (node (lf 4764803079) (lf 7896161332227578953792) (lf 4764803079) (lf 4764803079)) (node (lf 16980091053) (lf 1098968476816801824) (lf 16980091053) (lf 16980091053)) (lf 15638257831) (lf 3539297)) (node (node (lf 12282159239) (lf 828747553519894548) (lf 12282159239) (lf 12282159239)) (node (lf 15906480331) (lf 107757508788272) (lf 15906480331) (lf 15906480331)) (lf 62129454063665) (lf 9297978754052024352796)) (node (node (lf 1417261) (lf 138001057775664) (lf 1417261) (lf 1417261)) (lf 6510288983) (lf 141304224719069) (lf 8855392005370522796062)) (node (node (lf 101717107957911) (lf 138004547862608) (lf 101717107957911) (lf 101717107957911)) (lf 15101321431) (lf 3522863) (lf 7822284272944942678060))) (node (node (node (lf 1197998185629564939) (lf 123158993305676) (lf 1197998185629564939) (lf 1197998185629564939)) (node (lf 35737953509409) (lf 135247849717792) (lf 35737953509409) (lf 35737953509409)) (lf 15772246187) (lf 3424633)) (node (node (lf 1269787) (lf 1062934734277804054) (lf 1269787) (lf 1269787)) (node (lf 5839167571) (lf 9076861034940148318264) (lf 5839167571) (lf 5839167571)) (lf 16309182643) (lf 116558702215196)) (node (node (lf 16040452263) (lf 135250333057072) (lf 16040452263) (lf 16040452263)) (lf 1007709) (lf 1157563658807279808) (lf 131953073193006)) (node (node (lf 3825655861) (lf 1071984265065775208) (lf 3825655861) (lf 3825655861)) (lf 1153045214564942040) (lf 3440955) (lf 138550008840236))) (node (node (node (lf 12013723795) (lf 85222083428360) (lf 12013723795) (lf 12013723795)) (node (lf 1459221259950268420) (lf 828752495148138532) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 132507057823949) (lf 7526983236581629083676)) (node (node (lf 10551960982613844549658) (lf 882795697320525860) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 134704738771141) (lf 1153055659521900632) (lf 134704738771141) (lf 134704738771141)) (lf 7986667575) (lf 131951999451166)) (node (node (lf 16308920467) (lf 1130512371275055172) (lf 16308920467) (lf 16308920467)) (lf 1728667) (lf 3490059) (lf 138551351017536)) (node (node (lf 1548467) (lf 140753461534830) (lf 1548467) (lf 1548467)) (lf 7047258181) (lf 3162439) (lf 9298023803242437673012)))) (node (node (node (node (lf 2483200005) (lf 7896161326730020814902) (lf 2483200005) (lf 2483200005)) (node (lf 4094074909) (lf 1107966880112705556) (lf 4094074909) (lf 4094074909)) (lf 7986815079) (lf 3359067)) (node (node (lf 117108525670533) (lf 138004547862536) (lf 117108525670533) (lf 117108525670533)) (node (lf 630859) (lf 1107975676206120996) (lf 630859) (lf 630859)) (lf 131957436235950) (lf 7895981168451274506268)) (node (node (lf 1324114369164140550) (lf 137999850012710) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 135804250415255) (lf 1024123) (lf 7527136360068471586846)) (node (node (lf 9002857885867424645268) (lf 1130533262130511942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16980353237) (lf 3326245) (lf 7527082324569524437036))) (node (node (node (lf 1237127) (lf 8855401031261475225664) (lf 1237127) (lf 1237127)) (node (lf 4362592303) (lf 1107976775717404704) (lf 4362592303) (lf 4362592303)) (lf 16577781959) (lf 3211625)) (node (node (lf 118209782210711) (lf 85222083919892) (lf 118209782210711) (lf 118209782210711)) (node (lf 5436432455) (lf 129749620490288) (lf 5436432455) (lf 5436432455)) (lf 141303419363565) (lf 7896071240443822080028)) (node (node (lf 11068532865973856059428) (lf 138001997414448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14564384981) (lf 9445872513900345000124) (lf 9298122870339612098590)) (node (node (lf 135802102669463) (lf 138005084799056) (lf 135802102669463) (lf 135802102669463)) (lf 1843297) (lf 3391797) (lf 105564659515436))) (node (node (node (lf 1417373) (lf 9298122900026426048596) (lf 1417373) (lf 1417373)) (node (lf 11806208975238779502624) (lf 1071986461069115424) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 59930564993069) (lf 3219847)) (node (node (lf 1302683) (lf 118755510911008) (lf 1302683) (lf 1302683)) (node (lf 14430134419) (lf 9076861041537218084932) (lf 14430134419) (lf 14430134419)) (lf 8389566517) (lf 9298239962830412316700)) (node (node (lf 62126769446959) (lf 1130511270958104632) (lf 62126769446959) (lf 62126769446959)) (lf 104576584825608356753915930) (lf 3350935) (lf 105565196386356)) (node (node (lf 12416639157) (lf 1130534364192292972) (lf 12416639157) (lf 12416639157)) (lf 843877) (lf 3375425) (lf 7896125293534955274286))) (node (node (node (lf 1220629) (lf 91269867290632) (lf 1220629) (lf 1220629)) (node (lf 1026937276964839556) (lf 972867685371478052) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 139104127393965) (lf 86871887822876)) (node (node (lf 35736342749213) (lf 137999715794980) (lf 35736342749213) (lf 35736342749213)) (node (lf 9003002018649834406084) (lf 9003083094431732973676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 135805928128694) (lf 7084324430306089467934)) (node (node (lf 64325255864357) (lf 1044942876092203076) (lf 64325255864357) (lf 64325255864357)) (lf 1810525) (lf 3375389) (lf 131955086458956)) (node (node (lf 1564851) (lf 3221487624) (lf 1564851) (lf 1564851)) (lf 7315693605) (lf 3457357) (lf 9298077846437966217268)))) (node (node (node (node (lf 1351813) (lf 9298239977124063477814) (lf 1351813) (lf 1351813)) (node (lf 8389107741) (lf 9076861015148939018260) (lf 8389107741) (lf 8389107741)) (lf 7449927751) (lf 3490139)) (node (node (lf 47832447049751) (lf 138005084798984) (lf 47832447049751) (lf 47832447049751)) (node (lf 1679437) (lf 9076861023945032040484) (lf 1679437) (lf 1679437)) (lf 62129856946257) (lf 95667980976156)) (node (node (lf 126455515504774) (lf 1130531060959739942) (lf 126455515504774) (lf 126455515504774)) (lf 9076798002144061571270) (lf 2056435) (lf 9298023791147809767454)) (node (node (lf 31339772698647) (lf 1130537660177088582) (lf 31339772698647) (lf 31339772698647)) (lf 16980353181) (lf 3326247) (lf 9297969755648862617644))) (node (node (node (lf 13355901063) (lf 131954281152576) (lf 13355901063) (lf 13355901063)) (node (lf 4228243487) (lf 134148203610144) (lf 4228243487) (lf 4228243487)) (lf 1621357445551800420) (lf 3244397)) (node (node (lf 14564139159) (lf 1130533258775068692) (lf 14564139159) (lf 14564139159)) (node (lf 1504253957957566534) (lf 1071984262045827120) (lf 1504253957957566534) (lf 1504253957957566534)) (lf 140753663541484) (lf 7822338307344378200092)) (node (node (lf 1062952877763674276) (lf 127553751547952) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1777879) (lf 141304224686273) (lf 138549069316126)) (node (node (lf 7010591510958326464662) (lf 1044953871208480856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12986944728738600517712) (lf 3359031) (lf 112161729380396))) (node (node (node (lf 1302663) (lf 123159664394326) (lf 1302663) (lf 1302663)) (node (lf 1153027620231151800) (lf 1108016358136594464) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 59930162339885) (lf 3441021)) (node (node (lf 85837127663781805736280084) (lf 135248185573408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 64327403610181) (lf 1071984262045827152) (lf 64327403610181) (lf 64327403610181)) (lf 134706483601589) (lf 95668115193886)) (node (node (lf 1369155863667154990) (lf 1044936279022436408) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 2056413) (lf 3514795) (lf 117659958689846)) (node (node (lf 516157) (lf 1108015261108060268) (lf 516157) (lf 516157)) (lf 1990885) (lf 3506497) (lf 9298122879135705120814))) (node (node (node (lf 12147925139) (lf 138001057775624) (lf 12147925139) (lf 12147925139)) (node (lf 14430036103) (lf 1098968476816900132) (lf 14430036103) (lf 14430036103)) (lf 9298240007368015970476) (lf 105563585773596)) (node (node (lf 1297089473536073758) (lf 1071946881670430756) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 9003002017000365523092) (lf 1153056760375722092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986913369) (lf 8855211861385427648542)) (node (node (lf 134702322573477) (lf 1071964473856475204) (lf 134702322573477) (lf 134702322573477)) (lf 6510321693) (lf 3490077) (lf 131955623329876)) (node (node (lf 1466539) (lf 90163174998024) (lf 1466539) (lf 1466539)) (lf 15906709733) (lf 3457359) (lf 9298122882434240004148))))))
set_option maxRecDepth 524288 in
private def p20310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13641388be08a0300bc5f380470ad6188c2ce83170332108c53585b517d62a5c2808a95080229d421780ab145a093c032814102be126c2224423884e045a18bc02f17ce011c2b685d50be60c5c5128bc3152e2cec535842717d90c5e2b586230b6a159432b85e70ac6195418b80bf15090c9e2178b6e862f0c5c54b8423170629ac53a815b97de10bc53a81230282057c0ad845d064e09bc5434bef849e28b259dc42f15322cec5f6841f152612e45a04bed97aa09ea5f5c1bd062f0c5c27b4be7802a2f861458a869733067c5cc804a97b72a2c0178a91151a2fac5428bdb14d610bc09081b517c12f6e5468a8b005e109c5f18be714ea2fac54281b70856109c017804b0ad62f6c311859d022a051c54984b915312fae01785070a1a012c54c8a97152a15b42b5842b080213242ea86230be616745f48a6b167606f4512830704f6107c54984b908892cee27c8b3b06062a4c20f827a97d3109c08b827b03320c0c27c4be7944a2f961838b8b971609ea5edc4270aca15b42b586570baa188c31985f30b3a09ec08a830302822f6a5f1ca8b151a00bc5f0ca9717162f625efc6550ac6012a5eec427167613dc1f28303092209ec0a085f117a604525edc4f907ca131424983d9088e2a4a5ecc423060a09ea5ebca250b3217bc0cb8bc504f6066454b8bd5860613da5e9c6230b392f4600a826e979f051c08a4bcd88f60f9427242df87f20b7c1384327850e0a2c5458a03005e012c2b685d50be6280c0178a8d179a09ec2118326979b2a341828327952e13d4264850d15290c961928363064d2f2e19c82d106452f26264840d07cd2f1e1708270978b069c0cb4bc388460c3c13d4bc18c7601240e3c6230ad507160e281f7038d2efe08a8bbd972e01220cbc41b0062045a0c9c19703de064a5ddc38d075e0f325a5c04116952ee605683b3064513b6109820d041e1e7a274c38d06820f32241c4ed07be13a223fc48307ba11fa1e8c3910a7a0f422d1c6470b452ede26b84d910652ed62a383d28b4f178c2d34bb3824a052a5d8c411021d2ebe2248490975b13242734bab8722151a5d4c247037d2e9e20482b309052ae62ea863c956f132459d44fb899213aa27bc4f707c613ea55acab71572127455a43d5871a0e3c13b43d387aa0d641e945c38ca2170a5d2c3b10799134616984d097172e2c0254ba38342045a5d0c24304b9123e219848e973f00d413d4b9d886a0f9a5cdc1a700862e6608b8b97892e158a5cac0470b2316445c9c6570ac916ce32585b2972310fc08a8b8f892e18d22d8c6550b612e265c18b89008d2e360238b8b8bde2e2632a8562970f26dc5c2c4fd1375182e328860a899b0f9c28f84cd06e92e0e2cc85ef022e13bc13d4b818852111232dc23704a5156632d85590c4e0f025bfc21104a9193e32f85110ab7156c3274525842614925bec37d0a452c5e32a85ee8a4b145c29245238a2e148a0bec17d096e101c296854516822c5a5bcc51f16f12c5e1a084e482fb12dc203852d08f611e42a3854504460e3c1e6813b06ce0da424a8b41162e2cdc273817d04152dee1f7826e96f3132c1ba4b7789c614da154c29706f60aa2318c2490c6115562aa83c096eb034c11f80ee8c8308dc32044e189c213741f34b73843a11842944b718786155612b85538c5618b42ef40f581ae03d229cc3110c1e161a133c39b0a71099613381ed04c9001600285550aa52d7601f831d16b92dae18e8b6a96df06cc0904b6d87e204125b5c1bd0b2d2da6200844496cf10dc5b2c4c9036e13e2320c21304ad0ac620482b104ed15ce32b85728bd7188c2f546138cae16422cbc4c909f11636035820a8aaf155c2cb45898c82184a2c1c433087605422b0c58d078615843174097812e160a2aec55d0b112d8e224848e812f199c3124085812e02140064091810202440064b6187ca139a073c39901cd2d7e1ca82f896bb10dc1414b5b8c220f0a5acc43b05052d5e21d812296ab08941314b53844e098a2fec6670bf918fe325863e96a3132427245bd8ac216f25a7c51d0a712d3632b85e6969710ec09045ff8af2189a2aec55d0bfd168632e85a08c232c44313460f8ab6183a2e2c6110c5a17125a4c5b90ca215ea5a3c4d70432149a5a2c12902a12d0e1ed84f496830f8c1f2848e967f0f6c1ee848e967b157c3314b3b886213d2322c55d0c892c9e10d8b2696732c445994b3784460972599c21716652c1e0ed8b06966b147411784770a752c6628b8b189667145c1c584d70a4d2cc658f8254965f17642bcc65d0af12cb658f82528b6f19742db4b2b865a0b3c1754b2980ee134c17d4b278716116c2944b2582ce2c8e094822904152c86068838b01bd2c7e58885d8963b08ac0458258963705940d54b198716149a318c0d7015603d224bc6550b31125624a83e1092d17862b085e08b5f15842d745518aa218c41ec45ab8c8e16aa58bc2430a8d2c56034800c96270b4417d4b118cba196a587c5d7161b199c2c1458b8c5a162a585c1ef03812c261a682c0960f088412e457f87b218d432a863083cf079c09a455f8abe15fa582c2c9074a0f0a12dc3e507ba08c41cf825901ce14ec04584ea81cf035404680e684b3035407341df84b6077c12c4b0381a20dfc10880fd01bd12ce06983a7047203b21e3c157090e12ca14dc29b05690f161e383490789) (ReplayFast.packedGroup 6 0x99a54ac3ad16e92a4e1218b3680eb036403a44b381f612ca228c52108a114de28e85368a6b147429a453b8a3a14ea548c21f16310c9e01e8326951b01045ab4a8b87362cd2543c14f09292a16051800c94eb0c745b34a6b803215aa512c2471649280e2d9815e8b3f17542cf41ad835a082a32bc43109e5188e0a384a5172118265c7843e8bcf10e408e45b18c4e166632e86088ad70fbc5e34197887206d42cb404b80822d62001ca751406012c2cc85e7032e289400183030b622a2c18e8a84832f0c0c2d88a8b150e29ac55c80010006106c2b586230b3a065c08a8bc50332051c54b8a930a122adc54a45b1800610640178b8a8b33280c02586570bce2ae45438a6b0b622dbc2cc45b18006106c01d85b105052a1e0018b4b036a2a162818a969437004402446578006012c1948655887a0a4a31ec30704f5179e001804b0a1e2a122d8c43b086629ac5e78a928097012c5468a030b62286c0088655150a2ae42f38313152e01242b28a990ad9179e0258a8d140600042b2856d0cae17542f3863d16762a1c54b4655951a000c32a800315222cee21b84928b632a342d880c115092a6632b85d50bce18f4543c003050a2a64543829f07de2f4255cc02d005629ac51281b3169516c60258a8d1406000c05e8a250b62124c32ac313152116c6015841308762e64535449380760a0a1ecc3ef082a129421f404b951a012c545418b881a062a187c43907b1012e501802f000610642f7827b060600042b6856b0ac6175431186550c7a16741878a6b084606640258a85017e2f5a025c04b0b610c3e001841904f60c0c55c8a85017e28941878a97087206d42498597087e0fb454a4ab98006106413d830315712a462828a968927000c24d84ab094a124c5484ab98006142c2828a95152e132421c84f29533000c1428a8707de105c21f84fd093612ac2528a99152a2a445498407089214b423c4a8f957215b218dc4ab087d044e18d811291eb0e5417d44c5898a05722e5c6670b9607aa001c00300762a3c0018a8b140623d40148b3b017e02c405780bb151a286c00880450ada17542f98bd90b612cee545803914d6280c47a8029144a2cec5018a8b084e2f9454645ef8bde2dbe32a856300012cee5f380490182286c5f38a25084e15942b6856b0cae175431185e70be616745e1827b152e0c0c21584230332165c54a828b0c862a1a47bc3ff089212d423e48f5806e2a2c5428a250052280c2f8803914d5190e1fc863385ce09c22f8c4271731067e0cf84228b930664180c4c909e9000e0018a0285fb0bf41ad83008b6b100425c8b808b6313dc54b4575880214be2158444898b16c42cc44638caa15d220ec44708c50fce201828e8633007458a41bb834e2f0c2118bd30be1044e18c837480072a3c089800282b700bc5ec4113822610740ad41b9837206ec105415b87ae2a2c01783f302b5124e5b18a92891712d45d7415b82260fa40ad411395220fd4543828707ae2a2c017811307e710bc2158a6b152e2f8c5f38b88822700bc54883f5150e0fcc54a828b151a00042b685d50be62f6454b84c907ae15b42b585d50c4617cc2ce827b17d20c0c183811314d51226280804483170bd40c384ea80072a3c001818b083b10b41ff815a809b00b4025c42517450006025800100990f660da8120862f005413842f3896a10a424941d5896a2d8a0c5ca8f00062a2c017818b14d6109c0ea8423022a06641798be717c610ac54c84bb17ba0c5a179c427005e075408a8141008e15942b685630cae175432a86330be62e0c54b842b17d20f9426283d909122a4c25a849283ab00bc5ef859883170ffc217815b888a12ec54c411389f206f45124003951e07541448a8d000629ac0168113150a0bcc2b286570bce062c1438a87002a09c4170815b14362a5c0d380bb14490c5e549814714e90bce1798046831700b42b2856b0cae188c2f3859d022e109454b8287150e056e00a827105be0b8418b8a95030e286a089c289151a00b402585650cae179c2b586230b3a00b42838a99152e044c0cc819f0a5e0c745124113822e044c2108141152612e424a400395220a24546842d02b62a145b78a250242047c0158199036a05040258a970aca15b42b585630612195c2ea86230caa179c32185b50aea0284001842d09fe2a5454c8401088a0a1c53a849b09722a1c0ae8a9304de115c20e848a82b72a440c58a75050e2a1c00a804d0aca15ac32b86230b6a179c0ad45318af21612297c42d09f20a1c2648a8709f62a52280cb930bcd13ee00a82de862f005413882df05b62a5420084fa831706641448a8d085a141c2868a99152e2a540de81b9037610042648a2507ce00ac02585650ac6195c32a85e70aea062c050850105e7005418b418b899223dc47a806714360bcc141831906360dd4227820b031614c427342f385e614bc2724501865a09c418bc287150d07565488a8f151600bc5ed8be7008e15b42b585d50c4617cc2ce83170332108c53581d5150a06d40d98a97178628920eaca8f005e2f9c023856b0c46167418b8199084629ac21781d5083e2a4c54c84b9167e11120eac02f151e2f9c023856d0baa17cc2808a25178615ac311859d062e06642118a6b0b92159432b85e704f60c0c54b8a8f085e066453a81d5152a28b626484f283ab28b45f781d4945b)) (q (ReplayFast.packedGroup 6 0x2be457a828b15c62b5c15b826f04e20a9416785d282ff2b6409380b50c8e2ab42138a1500f62a7c009802d13ba278457380470aca158c3098497162e04140838423022a00cc10a8165047604942e785c3039e06aa093c07b153e0fc457a80b507d2300a03dc07b016a049c56c843305060cfc0bf8a1f17ea2bec50a80b50c8e2ab4016812715b20b7c5f28af485bf2854143828915ae2b9c16ec0150313122416f417f80f6049c56c80b508660a0c0bf8ad703122bd457f84b9080a11120c4ca15016a191c556802d03120cfc57341898022286c280856a82ff049c56c802708220a1c142810d15ea2b9c2848afb030a2fba093c0b5024e2bd42028c02824f049c0bf8a1f17ea2bec28480c115cd05fe09380b50c8e2ab42138a15005a004402485650ac6071c24b863b022a05040bf818515f60fb416e417f942a00445a68633003e0432093c0b50c8e2ab4213807b142a00b45678b99024e287c00880490c5615940a08b4d0c66142c57d82e507de2b5c013810d021605fc0c489e313be0194079813904150b9605a8647155a109c5678a15005a049c50f80110092071c31d862b02820b7621f849b0929049e5fa8b8880f700dc01d8ad9142a301457a8b99016a191c5568427145200b457182e50306287c00880490ac6125c08a8067084608ec50a802d0306287c0088049057215942b9818515f605cc03d82dd024d0b9601d8c05000e04342088290824f2854213802d016a12144ee89e102e6060c0c28a1f15f600441f680490aca158c0e38573000a125c31d807b022a2f5c1728127056e052c2d78356973302d43238aad084e28a450a802d17322b3a602c405016a300e5f38b808c8f00e43234c0187ca13aa5ffc22504b92ff62b6800097f715b40224bf980222f1a0bac01f0215040e0ba81028b8b1714188404387f605e40218591020d2f8e0118be297ef02d426c8b8108022bea5cdc411004e2e6a319c3e90822103c3198ad697eb008c207818d02192fce19f829497df2b3c2878bee97e31044013827697db09045834be789722bfa5e0c5b302b92be620c801307bb0fc45e0412d825a082a18cc3e507ba13aa05acaf906322bd420a8a15016a2a7c1f88ac7094a2faa5eec29f04dd02d600f8bdd15b200ec0068be7142a2b8c5638bed005600b45148aad087602d41414bed95f20c6457a84a3082a285400081c70c76197456b8563092e1084556843b05062fb405ac0b516952fb614280c497cf007c5f68bdd15b22be418c8af5082a285401d800d00d228a40158047038e18ec57184a30cba10fc56b83ed17ce2bea5f7c28515cd2fb657c831915ea285400a8ad700262a7c57184a30022287c007841517ce2bec1f68beb887e2fa631d81c700012f9e20882f5031a09dc02d810e97832f0421f4bdd97ba2b8a5f2c50915cd2f7615d8af8979f0ff45e34a5b804e2e8a18ccaf906322b6415d8ae28c3309c41378381059e0aac2fb8618863328544f189df0076296c015802d14522ab40008565050e2d3456b8bdd00762f3c18c8a1e94b72be45638a1514b6287c00880430ac6125c2108aad0aca2d3401d89e313be0a1c56b8bcf17bb2a7c00f8ba2979f285400883fd178e2f7252dca1514b600541438ad694b7285402385630ace125c2d9860515f22b1c2108aad007610b452d811e884310845e74a5b803a2b1c57c8ae3094e05040ae812f14b6007401d807d0019296e571805d053e0b3452d83bd17b92f8e2028bdf830604320bbc17717bd2f861fe826e97bf0fec0834bdd85122b9a319c63315f52f6e21d811e97af12bc21f4bd3803205d40834bd1881e04325e6c35906452c4e0498b12978b029c03a4bbb880a042a5d7c3630799155e2f68557020d2e8e21784051737048408f810d144a042a5c9c41102192e3e208810a9717184c0e781069713142c57d439d811608ac1ce82588b8317040d5426d803209b2091c14f086a048a323c14f0c8d00ce019863c889b076412e413b827611340964b8385ea09da5bbc3e108f12dd659f8b8096e710a40ea4b6f854e2dea136c2e104d92d9e1ff844496af102413b4b4788660a0a59dc38f05692cde04380748caf132432b4b3594ee0c245404b27885628b2592c16d00e92c661b283cc957318142f448f391e223cc1ba4ab78cba0fbc00c8637169a09c2333c41b022919761f7843e8ca32d0432b464b8a860992323c435023d18b60158b9a8c5700b45df46238836188a18dc3eb063505f6224817c84b7148412d41bb806a06ea0cfc035033d188628b8b728c3f14745bb42a9858a0aa206fc0d101bd03be06980ee8a57145c29540e181a20382071c0d101c5037606880dc81e3034c07840ed81a603b2075c0d301d5187628b8b268bc7145c5a345278a2e149a294c5170a51013e2f1804e8b8f178c2e345818bc616022e9c62d0ba515be316856e8c0318b431545f98c5a18022eac62d0bf115b62ea856c8bef191c2fb45b98ca216e22e8c65d0ba115c632e85708beb19742fa46178cce185a2dfc6670b7d181632586048b1f192c2c743578c420d5a30dc61b06ad186630e83568c2f185c1ab45d38c3e0d5a2e8c61906ad07ae2e981ea8b9f173c0f545cd8ba207aa2b8c5cd03d5013e2b8804e8adf15bc0274a998a5a101c5e64a9787ca11ea19ac3351775108e01a842289a3147c26842678a3a) (q (ReplayFast.packedGroup 6 0x3c4ecc039001927061b980d506d20d841b788f3138225b24eac0d512fe270447f49cb801e272a2cec59d128f31b44a349cb802a004c49888e913830acc09e805c932b00b4003800f177d16764ca859d1373001c62f459d8b3a266405a80d5136212bc57c88ff027a01744d6c2b30521167601680b501aa12942108623098a16741f7812f038e011c007805d056626e44b84995816a241c4888925094a2be446788e6918b23145e1894e8923112425b849092f7247449283d9121925ae5ad8528919f007c467496187fe25aa187c039061d250e17a85091201248619f828291fb02cc06348cf881604f408548bd83e60d8423f847d080e14da05ac0b5135922562808a1a8c5b109431645f181b20104006420587fa006c5ca8104816b250c06c80b50076003405a803b0be223f444a8013004200744bd88bd07fa00042b281c7169a18ec5fc89c10512272c62383d913a902d62f888fd112a004c06c8995040a00bc02389210ac600e458b800d004200744bd8291117a0ff416f8961064e233c323830f178602d2102c2050be207cc09f889511fa004c1b980d506c200d42138bbf008e001c2b181c700ba125c58b863b056a31ec0bf89ca8be3036400f800d0be200dc46745f19286225463f8921007626540dd89df000231fc490803b132a0aec4ea84310be2109c0148563038e125c58b863b022e09ec63d81990606272c2cb84af087e0fb44ec45f1806e233c00f897b007600a463f809b112a17c414884051902043263fc03918fd320600a8be3030a22f44ec84890c8531fe00f8c4c98fb0d141494c7b81ae0a1c14589951382109c31e8115119e05041524c7988360f7261bc03b186d31de003806498eb03dc3404ab9957209ba639c3eb087d1db601c80648ddb035406b86858eda1a1407b86ec98e324e44d88421122931be1c5821f0a5131b649c82bb126931ae54a8c69961e09525edc04117b5319e2d185dc8be3248446789950be22582632c4a1098b051c2628420849b0c1c1264bc19782164a4dcc96d057625fa4b5c4bb0889238e4b588e285e7112417948c9864e0c3c4648bc31371317e10281fb18bd12d625a89e5164e27a2631c4bb11492466144891898c300b45de842098bf054461b4c5d885e11124b5c24f12d52d865b0847a98b700bc5c6815a98b327141ec897498af25b44778af9805e2be262ac313032d314e2248b9c98a30fbc1f88931004e23a2627c613169a003c16d82711262009c4748c4f020d254e2968952989f0bc417788ad02f2252a626c0d9001931261ff8c490889312e216828e989312ec4a94c47986e053c6218920988b00ac0244bfd97fa17b2621c02d08362efa620c48904dd30fe06b814f00c930f61d38c2a987700b42104c39885e047a61bc0d700c92efe06b806502822efa61ac23904a930ce0178046973700d4311461f872e08b430f446f887601045cd446788ce11bc1f34bf786fa2cc429444e1803a306214dc29b09c115fe168833705f111b61bd8bf688bf11b423283e688af117c22b857e816f09241d980b701e930c61f183db09d530be14a828f085a0a0a616c3b3015a03d21e2c097078930ae0778c29812e0f0260fc339183d309e1d387208aff15fc21f444b88960a72612c2310a6d14ae1c383bb0a55301e1cf8c0698330e7c60c4c23841e054c6114c1b873e306a310c37b13c21882611c12502693086167861696f32de416c4c1f811a0be260ec3931639306e0458c198462096260bc3af067a0f322e1c1650b8530561be85e2982700e408d4c1182aa049422e813497532ea432f45738a8a09920a5c14b0ae60b0254fc077153d303e1218b069803101c600847c981b30340a5410988160422606c58b0b590d461558351077d302e1bc8331077d30260928155026914ae23083870a55301e1188b4e980b0e1c3104c038462039a5fbc29705552fbe19684d50a212ea630582ea823304645d4447188e211a41f3444d84821132567c165039e2b3a5f3c38f07992f96029800c85430a841744b99965a149a2dec5bd0c192e260b28b1589b62b3a57fcb1f0a512bee04d80c4959f086456745c3847a0eac04f84ef01e206ac2c3c5c30b0d0f1e16383c695eb0b5403a4ae78b021832571c53d07a52b66588852695af0eb40784acf82f616e432f8526958f088c2d74aad85a20c8254fc4d3032128a61d7833d079d287e14b82c0942b024c0c849e3828606a24f0c6630c020efa4eec3830bc518ce0c384828c630ec431845cf865e0f122e6c38309aa149a2d7c24304c516ae0b285ca8b5308541c0859180f2038a2b9c5af0c0515be20781088ad70a741ba43bb8cc217dc1554357880e139c1f2847885cb1014084426184820764130424d805a093216fcbd30b22000215bc03716290a662138114849b109c091cb8d04f503fe01c8122809f0a64027856f0c060d5c0f582c10776093407f42a5806e0192093c41b005a199c093811680f701ec563412782ca08ec0a585ab0b9901ee50a80b50c8e2ab4016807b153e004c02381c70c7615943098b4d024e2b8c0bf8af5050e2b5c1fe8271020e2f9c5fb417f88360fc45eb412782fe2b6409380b50c8e2ab42138a1500f62a7c009802d090a27744f080470aca158c5a68613092e2c5c08281070846045413d821502ca08ec09283a903d615c42d4814b02aa) (ReplayFast.packedGroup 6 0x44009801507fe02f400188ef11520a2c15988f904ee0b6c17a8901005e036406b88d3077a00042b18569162e16245ec833312061434181830711da230c01b81b7017102f646780b4813b02f4147400582be05dc0218005009f03644ec4005805e033c0ea8c5f006e011c2b285630ace125c58b858f02fe31c413d82bb057221b449288d10532108c18581450286068c04e809f009e00120afc0bf0852057a100cb630169075620f8427124905fe46c842111a905de0218103126a02fc0bb828b126200540ea842b02fe31320eac0bf0206057c4a3417f805e011c2b18b17006e23120bbc103127a0a3c05a8043020624d401780bf07fe03542ce82b300ba04bc09e88e9008e316c2b28563129e184c58b842b020a0f5c1fd827b18da0c0c25a8444820700ec6268043800e010c05a80bf02062dcc62f4103885e3122021c0b5017e010c0818177000e035c032814102fe12ec24d800f134a00bc0ea804711c6280c2b341d5805e001c0008563162e27bc15d88c882ff10bc5b380b482ef02fc081842f02bf075405a4103816a02fc5b989b8808702fc0818289005a10b400f801d0042003c00380b507fe010c0af88a9008e08142b28563025e2d3424b8be108420a7c47b88c082bf00b400f800f016a011c2b28563169a125c210815f17f209bc47c89c5053e081409788f682bf007c05a83d707fa045447f81278282122a021c02d016a22c44778c61008625fc4c1844907ce13244c38425177d040e05f801f024e0a24010800f02be05fc16f80010aca2d34309810312aa2f3c47641038042007400f81f30402063c1b7836105f2003c05a810311de190c1368901053e241425d852d06ad040e05a824f020605dc0978983131612ec54c42df92ea23e44ae83fd05bd093e1fe8bd282ff0dbc003836902fd057e05f8007024e0074144836906de057c457817f864e0c3c1918b5882bf007c00e88a9004222c41fe88b7001e02fc05a80010aca159c5a686130b662f84082829f025e23dc003801d1182129c06b80650282229c127815e824f02fc00f801d0042003c48688ab11ce0ff40008565169a2f1c48c40bf824e02fc48e817f13220f74213899487bb049c05f891d005a02d41ee88cf11f505fe01d812701b205fc47d801f001905fe05f8127123a24fc016817f12ee00540238563092e10844e784330aca2d341fe83dd003a22ec5e38921137d02fe093817f12ee105c2f8801d003e22ec47d83fd05be146c4af802b119602fc00089bf0aca2d345fc451b824e05fc4bb84170be2007c47d83fd003a22ec00a80b5008e08142b2812f169a184c13782710c86041c14f82db13a605cc20384eb09060f94296847d008230fc260441782fe0a421eec17f12ee0ff400a80d5008e08142b2812f06e72d345ee805c82ff02d406c80d508120084159827700ba04bc09e88fb02fe276448e417f802600b402385650ac6184c24b810507ae0fec08a89d302820bbc61b8292824f02d406a812702fe003c00a80130a3505fe093837302fe00ec1ee85f1004225c20bfc373007605fc09383dd988624520bfc37317d201040938c3f12720f644d8412786e60f7430c80070042007400f812702fe12bc61f88ad07de2fa41ec865d11fe230420b82df13d225945fe83d90c8629ac4f28c5518b122b647783f112fe21ae20a8bea82ff1864628801f11d2008449883dd003a22b405a8295000215945a68613189e190c083894b02e6254c24141278002186400f801d00420f741b981c70c7622cc0bf802d024d05fe0e3863b0aca2d3405a8907121a25ec45584af089210cc321865d124e105c203892b09920f9a093c3f10aca184c0838b6d042a071c31d8563092e033c0bf8c790cce21ac2518125024d22ce47788e911ce0fbc257841b087d18661b980d9007600321eec373016a03540078015002600441ee8409056609dc02e8285027a23e44a188a887bb233c4774373816a0f74224896d06e6003c00a8013002226b406a805d027a23bc454840904ee0bc4149451b96b62e521b9c3730c3202d406a898d005e011c2b28b4d0c2622cc02e812f16da146c5e148b3853e2dec5ad43738c3222cc3098291016a0dcc06a836906c20dbc20482b304ee017414982ef025e04f45b688f3120200bc20c83ed008e2a3c5eb4619816a11240298055003e00740108619116715940004619816a184c30c88b118ae23bc24d83f1020e11f40bc8407130518663098b4d016a0fbc13882db0a3622cc4788643020e26740b98407000213ac23e81c70992126c31d89a1082e197228dc3ef019e00bc20c80470ac6071c58b863b04f6186428c851b0aa125b605a80d5126a00bc20c859d008e15940e38b4d0c2618ec4b689c100ba008400e8c51126222b421f82710c86126c16d894b153222f24e0c29f05662dec498496d816a04bc09e8b6d11d1167606a89ca87bb16744a389df13aa266420a84a507ba2fa41ec43dd816a03644b68021001a270401483dc93ab02d406780d5005e106402385650ac6071c5a68613162e18ec13d8af910da311c30c897f13aa0acc5b6812f00b918661d4841907de2f5c30c826e988f21b41d48419019e008400f897f11fe0fbc5f08bd70c330a5c30c4af9816a129415d83d915f22f0c010801f18ad2f0e5ad80d5172b017409e800296b70acc4b849df81b2)))) (q (q (ReplayFast.packedGroup 6 0x5be06c816e937f08dc11a87d29373087429349b184360382268c21b09a10b5e003805c80ff01fc16b49ad874e0e8c39c49a5967a30124d0c23916fd025e04b83c2933b10ec1f349538566254a4ccc22d0a7526561cf853a89a3087c3da416985aa05a20b5c16b09a107ce10d81f2932311d445b4083810609624bac21101c120961bd837910490b5e16b8974931b2c3c455498b86fe0dec1bc86be930f0cbc198872c93070cbc198885892ff026c4a34561874e1584075497b8dee07ec336497780aa00320b4c169166d25d60b48bc492e307441fd44df86fa0dfc1bd86c489a3137c268496d89be0bea4afc95f01f619a607e866892cb0df41bf83790d99257e4aa86e48b1f00742c7495d8af207ea4aac0f90cfd254e2048490929f1b940e886e29297084410782130d35025e04b80ec928f0e9c61480ec928708e42cf493f865e0cc4417493d82d201fc03a41bf806e00e40df493986fa0dec41545578aae082a49ac44304ed24c61988730914b084c4528884925705141098b30924f0e9c11c89258786025c077492183a21bd248ec37d06f60de4422491986b601d236fc6df02a61b7248ac3a7047230aa295c461043a14aa488c00b000e02622c8c3ab013e03c21ccc40f09cd0dbe1cc836e8b0f08f42c3456f842e0e142c841098ade042429a417b841a05ea266c437099915c609282150ae104f6117813c921b08bc10548ef842e23ba483c1d303bd24164f185ca9207102c23c451189de0cb428845ab847616aa480c247168905be28f816f041523fe46a88fd967a2772461c0791185070e0b681c291f7088c13148f980f213640bd48f3885a0f9a27ac4c9186213d2478c24502bd23be59c85d911db074c12a4149880e2d8208fc0ab023e0522473c13f003e238e202810c91b3100422283e309cd235610b838500f2037a469c38b00f22c52468c23504a9109611e842491970f6c27348c98af2037a462c0271725161e04f83ab0356161c076425f8486097a461cb4902f5230609f88bd803e2f42453c8a70a99063e00f801d031d22ee121815e8267083c09948b7845a138c1cb853a82eb022c0ba48b387c61112458c2211741194e586809b01d513e613e829287cb0f941f084f8866f0cdc16885c784e62d7a0c8c5c70ca5042e0c78191021519262d38648915f0b4419b839504e60bda23dc3e108f521ee43d88aa915b0cdc17d41a5834a1442455c20f04ad05d60c88175031d06460c7840f032114e6092853891532c3454a48a7873611cc29d48a5963e095a191c2a7064514e6243853891430914583411f823e070a0bfc3ab02fd227622084bc823302bc08c488d8856223427a4899843e2c820dfc167037d21ce10f838b10e522460a38a5e823f10e401c811e911b0f7c22245e780ee03220cac1630329046e2f38a8d023600f419240dd80ee0372444c54f1485221610985269103075c47e413588a604d243dcc67184511de271847684cf11cc133487780420be243ac037018921ce2948871967a050a437c579028521b61bb8b1c815302a454246ed81462bd2333c0d902d22c8a30cc38b043e186406f4643867e032a31ec101031d186659e8a90812b17e42ef40838106025400645f3965e095a245c395091517c60c982b905f9167e58780ee8b3b112409f458f80fe00322abc169001910861ca827308420bda29cca95047e303228dc4b502a113065888144896b00e40904491804209da245c273056911de139834505f907561cc81d488db08e407744578bc2095a063c09b018d11460958450884b027c1d580ec88430dac15a4417883631ca1fdc21317ed0f760168048877b10645eb40b587f602d21b7c2d1183d0da6162846c86c30044622435780322f1a0fdc21b03f5050e10f81428647006c5f04299806a0a62185c0190c850b7e11280e68207102c08140bd881a02f215cc027171d09b61cf8c2484a3009c5d8424f848a30b2100c37b05960f0a0fdc38901c107ce1c481eb84aa2cbc07041d5810a09620ddc21f071615e458880df153e2a420dbc22d0126138c0c841a388ba115a0cdc3a306fe0f020bfc53901d905e611580e682ef055c32d415f8a7e2d4a0a4c0ab049206fa0a2c2130b99050e1c580e0827b11dc133410f846a054c092825103d6066c0a44103803e04f408740cf880e314a05fc02d0ccd02f60128b82816b05e4083404f84f2010e134828e8053008414a4005800a013c01d88850086223401b8871007221dc2138029016a222415d863d037622642f988a10b3e10c414c814109222292027c043000a22341b48361111221cc1e683bd009e0a3c14a842d000a21cc05a81f303f61bb44b08262809f0364010800c808702d40028043050a2204144889107de02f42f8800f003a21bc00f8875009e2274203804110f6222425780d917ca015405f8899082a0f6455b863705b6184c0838173090613ac29683e5098222f205fc005008602f40208c3e817b0a144408289112221ec44484af10ee106c32e86350076125c05e8433186e0a0c0a08315022a00c443840bd8076317a021c043016a0a44204802105660d1413b404f8c8605e42ab4043800a02d46318005008610a41004043910a222415d8898800b010c02780b5119e040c0028911005a05dc05a80bf11e2004c0238563092e10845b98998800b02d405f8043000a) (ReplayFast.packedGroup 6 0x13415c812f091e0a344c282b5052610a4215842f05ce0c1418d82bb126d0c6e0168c64860b0aec48942e786ce0db418f899b13da271c1828784856b12b424f894108522522146c18d06ce0d7c1e684a9009a0ae43c482c500b61dda0c6c28d09520ad40c6428d809a0ad4145828d12810ad602682b9056a0d0402d8bf0856b01341458453118a07f428e82e709850a36256818d809a0ae402d8bf10eee0d041628788809b013418d892907d2010421d828d11e6131c1cc818d12f20054153826f0bda15b41418295062a3114466418d851a0e6415a88b9009a0c6c494840f11e60634026831b169606d4205431b851a013447984c70732101425483eb063624cc487802d0efe188c0a08b0f13010c6e1cc828d098e01344798405095226745a68637082e242448d831a880b25e448f801507ea0a9c189c4f104dd0a3602688f3098e0e64467897d139a00541f7828d12462514172c41b095e2a3a146c8cf051a191c4eb428d919e013447989cd051a248c494840f13b614244e1804108760a0c1898b5a851b233c4be804d11e627341f784c7005a188c4a24147828e18aa026c291098e0a344b780150732101422a899707ea0a9c13785e90c7e013409782e51106266a172c49f08390136146896f073211544cb82a7098e00541fa826f0bca125c20285210a3e0b941f3842b085e111c4d18913133e01340c28958898f0a3426388f3110d220e290851f1571115614688f3056a115425d89a6898f0a3444384c70aa3233c44b44c7898e148428f8893113610cc1f3840f113e13f428488a313e2223a263c39911060a9c24f848508a60ad425e8776888f104c214842b1336268c22384c70aa11dfe0168a988a03051c05f44f18a020f721ccc28d131e23cc4d584f1051a263c47989ab0a420dc4104836706be103c2668399164513c64db84fd0a1226ec4f889a888ab148428e890285cf2c1c2a4428d851a0b9c467897c85cf0b9c5c1440b92ae262218bcb17092e108c4f784f10aa21e4422a877a85cf0a3420282e712e624cc256878e85cf148428f8b84851b0ad418b88b91706101418b83f5051a006415a82e716a60b6c13885ed0ada30cc44542e780ee148428f835f0a3a0db417f89b705ce2dec3c0845907ce11043bf4317851a0ad4290851f0a3a0c5c4d7840b08f2126c5b789ab08322adc16d82e709ca26da18bc31704f20a3a18bc28d16622c844de83f905ce0c5a590c51f0a3a2c82598c2b50ef60d04162878a937b233c4ed4317919e0c5c44b48b9854e1dea18bc02f002a0c5a146c8b9051a2e0c2028be30a42147c4de8b31170b11041f34b8384f20a425bdc77909aa1dca5b7c4bb13790a3645c8b7b054e2dbc1464b7f8576275a5b7c4050a42147c46782bb13ae2ae621483e6851b0a9c1468bf5119e258c55c89cc851b09e4060828c917322e45b78b7b856a1dea5b7c2a7119e22fa4e8c02317bd0ad61b8835f119e0ad23a7c1470e9d261647984111252247c4e882b892af141427e8957073226124f3c9ed09fa279a5b0c4fd113d1d3644d8879040e07f40a8874d10f923ce20288f28e9b051c3a64b158872256458a8992933b00545b749298a42147c4ce418d92ae25e4285898482070634081491b96c2246c1cc892913e213f449649f18a3e27c25b0c52106e208241b3835f0a0624b4266840f16c12d8e1b3841106be14841b88209099a24b41cc84fd12512d86284892896bf245c1cc892907da2fa41de49f1886e0c4c27949c9891e1044290837104120d9c1af8af907da267c4e484cd0a0627c25adc4fd00f52be65ad843f095e2be25adc52106e208241b3835f131e26dc2668b84961f148458743998a3e14741cc494d891e147c28e893716b60e644a64b5b89fa25442188949057624ea547c43f151e0f725acc41b0a3e14742b181c7162e18ec4f78495093610fc27783ed13e20e660c2839893a3123c21989d1025e00b44a084c5094e26aa479c5210a3e23ca18bc489062d2d4e28f851d09c92d2628589b6966f104428f851d166d2ce624784110a420dc4104836706be1334219850513da127403d4b3785de1392598c1f503fa147412e8546964726ec282895a9643103c2724b158a0a268a587c43309312be625189370866252232ec3db09e5123e290851f08220f9a18dc5210636242c4ab841b07b219744b3849b091d0c6e29083710a3e08241b3835f063613341f3843315f214144c44af987b214144f6431b8816103c18d841b0a1624a218dc31b1573142c4ed4a9f854e0fd455c82cc93cb089c4f24105826204124b5c2cb08b225aa54cc41b17212a3611c83a716e12a161d3837d124923460e888d094d70ec412280f4948700541fa8270917b061445e4a15894e1312501c013008d27be2138b9e8be72c0c07e85f293d311743a449e58a8214da4f1c8990a6203b2131c2270a82098a2b9c1591155148e0ed857285d3059c0eb8a148547193c44241e3866213541c38517059e0e8c60586250c4e166458882e90a4e148c0f182a30c2d277e111844c93b3084c0ac845b15fe22aa4eac15904a5099e113853f04cd274e1db854c91db083447649cf87460cbc1e049cb93ba136c5d449c5842e037a4e0c039187111de049847689a308442684591847a1642376c0810dd902d600b80b4821f16b4087496b86fa25aa0f5c21103d5)) (q (ReplayFast.packedGroup 6 0x21fe43f8a4e910b0a2c528487f899a28dc1438a4b0576142e3238a5e899b00d452043138a16298201ac9fd099a295401a8a4907fa00b4527887f0626081452f829f054e04bc47b807a899b00d452483fd110900d6009803514aa0fc44414035806a049e1438a4a806b27f45278013110e109c01a82bb14be133421485650ac6184c24b8105022a049c03d488794aa0fc44fe88858026220e1728a4e90ff13345cb8c3a90d71294435487d851629244fe82a707ea00540178c4081bb0d8c06e85c68c9f0df426b864f0bc521ee11889948c3303645f246038422155229cc1d3081d08ae0a9822a8a430ce430c404d809a14821f4c07907d111be0aa853888af0134237434d809a296a101c22d04050d262008bac855f0abc225410f8bbe043a115c23710f5020e1158082858303ec49341e181f624520a5c23706920d34160814b0c06078422b440f881e0f0243cc8a90c49200e28e890c8feb0e443cec3b1068e0f323c4c3fd06251e161c481ea82f707340b2817a8be708442f9477f86fe2c12209c2c908251dde1c6834317490a8e1c184d5065a0a8a1b8c37d01f6084c0e983710bc51d3e30889ce8e9b0cbc4a346f986fa2212342c3310aa1199e1bf81ea8c7f0df41e0463981f218d61e0862b8bfe26c20efc94303bd188e1638a1e8c33138c5894617885a124a2f6c09f039e13bc11e8b1a8bd331a407645e582a6196a2e8c40116a116ce15086168b0f0e8c2a8456d89b20baa12bc21315fe095a26ec57916222264594852687970e1403c83ca8247004c0914313802a0c4a240c01d056d033e067844909ba12020aec3fd05c205722b3c44908660f9a2a8c379078114d605280af12ed14a6010895304ee103429d441b883600b40098529022e01241f88b8b0ac914a60168013177914860118ba28a3f22545fc4505859e13fe1c189ca89fb13f427f879708b21e7227fc46108b61fd227ec7f70f3e117440144f18e52087437c44cd805a280a263c04d11d506fe3f0848710c5063e12381670cce063c0df800c898b014400641af819a06bc06244c384222342247c61f1322153223ec21f01c511561218b44888f13544dc443986fa10c62f1832f13c11076112844c840f23f42b741f5809a081c0fa813e882f026c04b441386fe0844546441191ae1742207c55304a9102e4ae8626880f0b141e14405961a10921ddc2c7052e0eea1f4c38507c3136459543dd845e11d429a43cb91aa2b9c17543bd82ca24121ccc53f0c3d0dc658f8c3486db0a9c504436782ca073c277858686c3076c132435f84262e6218fc219165a277218bc2c50c410c160b288d285d30e441d783ca812f0e9c11e809685cf0d1c1e942b5934a07ea0d8c4d300ee18620d6c1b103590a361ed83e108f908261f8843e8407138c17441fd843a116c1be85288383101c2968bac820b0fdc08241b3871a0f320d0c95f0d090636132825d044e15120c2c601078105861f883bc82bb006c138414787222792026c15d028e26a4026848f118a06344ad8185136e142427f8160831b141c2878161937610ac4d5415d82c2051c0ae89aa82c30a2c026415d82ba051c4ad8b49166e01320aec147009a123c462818502ba10e45c3804d091e05742178147135505760a3804d02ba0a2c4d5415d82ba051c02689bb118a061427e89b682bb01344628185009a123c218842b086e051c49d898f136e245c4d589b307da2e6a0a3c04d082205840d089d1051a05744c2804d091e104c4c988b5085210bc00889371336051c489415d851a013420881a113a223140c28161091e104c15c812f031a267c45a83ed002224dc25782e515f2244c31c863b0b66071c0ae83610282231c0d98c12831b0134208892903422d8c026848f118a0a34208836706be14841b88209099a06840c28161031a104c01682b5008e071c31d8285139106860b0804d091e1044290837104120d9c0fe835f04060b9c443887f1252133421988790382228c0d0874c85cf0584026848f05ce10bc21d8b1485cf058402682b9025e123c1738985132624dc4898429005a28544cd42e782c20634467804d057204bc2478997128a258c4918433167200b426289d682c3013424781610872148428f8411173a10bc1738305057627b4282896685cf0134462818502c2123c21782e7060b063418242e7809a123c0b084390a42147c2088b9d0576279a146c18d0aa105860b0818d051a12bc25382e7009a0c5c247428d831a233c4a24161809a123c0b0818d051a0c5e2148305919e2732173c8cf13ad05860b0828d831a233c5bf4161809a123c218828d02c224244968b5f0a0a242a0b0c04d091e10c413c818d056a05844a88505129a24ba0b0c16107b90ad602684110022233c03d88bf0a0a27444b14161809a123c21882b9025e158c2b38497162e16cc211829913de05840a081d109de2d644b4428d809a123c21888c51146141443f818516c10636026848f0822114c0c682e7112612a415a828d110d0ad643e820703fa24a42198879097a226c0a8874e851b013415c848f031a0b9c44984a907d6104c28e8279051a21e415a8431087e228c31a805b062d0a360c6804d0822148428f8b9d05190b9e026818d091e23cc21482b5910e0a3615d889a831b114c0c6828d009a123c15a88f3086612f215ac04d091e1104149428d831a) (q (ReplayFast.packedGroup 6 0x29a31bc21915b1184e1bc86128c470df41bd88548c370de41bd87228c270dec42344db89b61c8a307c3310c1d029e053800c8c1f0b2c1bd84d508b22df433086630bee18041a845e384fe0a3a2cdc3a5058a302a020c3a5058a01022b2c3311065157619f8aee825b01ac096455786621f022a0c37906f6210a285c211041a1a82280c487176513ee1bf837b0d81133631785e1120d12d624386228913090c2a28b5488af085c070444987be2a5a21fc34717cd10d640084db10b10fe611b83f888670d14091441b843a0f5a20cc45908b61eea115c45d0455104e11a881c881308e439c43f9846a1f421fac2370fc10fc61bf86d2807b135c01e43ef82ce047a1f6c4db07062b3a1ecc3ad090e2a542ae862286e70df41b943d78b9a184434243d182ae08dc5b8404782ae011a1e7ca95161a0e021e5c23f05922a121c0c5d70c4a196412a863f0a1a1be21b9cc050c22101a1abc23902a62634172434d871615dc4d843238816080218bc57702850c561a280c88627089c226431180ee2712185c21101ee027c1d585e885e703dc11c81ea85cb03dc54a42bb841a2342137c0e703de014413742b7811601fc26280b10189096612c8089053301f41354259815a30b40fb81ed00be096448c84c485170e9418b428985920efa142c0a5015e1312137c6ed04d7017c006425786fa1d3c2f1425184620e7c2944209872215041e7420589c62a2a0d6c33b182e069e5d583d2833f13641e5418389ee0272091c12309a61084229887282fb150c47d416188a621ea0aec54107a5053e1c983cc829b1354452414b88b231ba09cc4e906c6171a093c3b31559048e4388a90822b0e4429d410580fa1312081c20f13a903fe198873281e702ac061805f012103960ac8412819f2aa40d38a26817f122c1b585c6816b0e4c60b409d89de005a026c3b107a1011e164848702960b02022c34515d901061be89e113b900f60e9835e806b0df412b4027873614ea011caa70a5a2aa200cc03f0505005e5208027146e27f400b8a49002a008c31d81c7007200641488295087600d2011c01914aa008c0138a370032295400b8a4907b2297c1f7843f0832292c0208435029e03fc14180b700c900d6023802b05060c545104027803229544fe8017149200541f78882804712bc527401993fa005c5248019146e00d40118a17004e00b428f83f50079008e0118a45003228dc5f180be807b2dcc03d402794be008c5228019146e00b40138a3117c6285c50d8563092e00f201aca51003228dc1448a4b006a290461d8a5f16e601ec43e8a4e806b006451b80bf0b362d340118a45002e29245f18a17061622f45304023803228dc0168017149200545de8019146e00b400b8a49002a12240138a31003228dc0168017149200540118a4b0512294427d8a4f14c201141eb83f5022a00d403d4045802e29241378357054e285c081807a8047006451b802d002e292400a8b8d003228dc14c8141033e009c51889ef004601ec1798a5f007b30ec5204023802e292400a83f51486008c13740358282006451b82f311222902011c2970752288400b8a4911b6237c167826b0702186c307831106ae285c01182b6804f00d400cc027149e00643238a5f0576292c14480cc803327f41938a210056005c5248027142e00640228565169a0c2c53088bd14620c8c0ae807b14a22dcc1448a5f0576292a013c9fd149e005c5248015004e2884015803d14622fd453083f9008a15945a6826f054e233c03d403d949e009c510802b002e292400a842f008e15945a6832300f625845324027804e0c0c217803d009a0a0c525404d802e09e404e4027938227f400b8a49004e2f8c51883fd00360c9c510842f11ba238401584b5029a06b402382050aca04bc00e80e506e5009e0138a4b051200ce24080ca804f27f401788dd0072191c0268a5f1462107c091401793fa005c01384811441009e00b802714aa0a2c0198a3117c6026c0654033804e2954093802714aa0a2c528802f0026133451b80b5144201242b285630c262c5c019841f14be053c52082f3020a01ea05ac4cd146e005c0128069007a0032013c0b5004e28da05ac0cf016a005c2668a310306016c12840cf802e02f4530850914a20bc45f880bf899a28c205ac017017e009e01380b4817f291451b841b14622fd418940b59496142c15d8a4e804f0a1452880271482005c05e80b5056601ea05acbf517b628c40a08013027100d62668a36802f005c52040278a12298200bc027142e27f40088017006a292c4fe8a37005a295452782e507d6011c03d8563092e140405f8a5f028210cc224403593fa005c51b802714aa285c0088a4f05760b9452f83ed07d6298403d817d14c9005e28580171462237452782bb01e5005e0138a55142e005c01a83f1146e27f4104807b0812058431b861316da02d40978a610566254c067886b14bd058652a834d14960584527434d806a28dc52a834d0876053c224c4490931082601a8a3714aa005c25581050c2618dc10484150a150d3652f8415094a082209cc4ab026304140988bc081e7115c5254027942e009c01b803b007228844fe8a4b146e00441268884804f22141438a4b10fe28c44fe88dd069a28dc50b801111c20934510802d0092158c24b829902820a9407980271776238c11481390aad) (ReplayFast.packedGroup 6 0x1cf4070867688330154390422b80ae1bfc1db88871836153c4af839d08fe297411588610f8e00d4424422b88321f24115884a92bf0e9c3d88839043a0f5c0bc882e910f0cfc15b46ff9836221c02b895f02ae054c37f495f8e3a055437b495b86fe254619881e091d7033403b88eb019524ce301863e9237022c48d4175960e07dc0ed822102e9242602880a68a470edc29148fd867e033246fc1d701660c52465c3ef070122d610788fc8a03055428044cf87c6232a02ac0550eb505c626781708bf309d449f45ad8bf216b2450c6bb0d22237c35a405580aa22843b845f98c0217e458483be8f0b148435a4765916a2022341c4d50d050dae1ca848b04e60dac48482fe854713bc41142498652048a0b4c1d10545015602a875a81c30e9410880fd06fe2542047c57901c1015602a808f12b61a7a047c0fd049226fc04780f589ee005c3e984ef0fc101c60b4808700e223d202ac24b076e256c12480550a9a1d9436c86b101ea1b5427b84ef092a121c580476580aa09241bf80fd01ea13dc00b876510c6207426185df0c022c123b2c0fd046e0e8c19784ef0bda055c41040f5867e256202ac24912b6015407a868a8d930cbc19886c881eb08dc07e80f509ee005c0a687850aab07443b2414d909a13bc40a40f581fa08dc047c0f5015a256404783290186072c1d288be80ab01544ad868a80ab016c11b80fd029a11cc49988b700aa13dc4c180170aaa0e8c27785ed02a61eaa2aac0fd046e1f2c0a983a50bd9053602d80fd06fe256c11b805512be260c0a683a303361554313815316221f3c0a287c4829b08dc3e5886510b2054c0a6495f81fa092c1db854912be258e1a28a5292bf0ca4091895e80ab015407a495f865e21924aec2c5077d256e58e805100e9256607a808f12af02b406242a389de0a8a4a8c2c907a12536107869c914f08b427188a70c3d180e43786268aab252c4b285548bdb0dfc30145c182ca08ec2b885c08a2308fc56b41918bda06442884949811a246a29ac53502da25da0e1c0a50385190611c80f70b3e1902004c29118fa2d5a003c009000e02e24a2c51d144a018430c45e3867e178a4a1c0e300ee030a4a0c0cb030e0312093c4f706020ce421b8126815f02bc0528be491c30f6c59f851a914b0e5c45243dd8a7e099447083dc92770ce406240f580fe09aa03ac0a906b60d6407a81f700be09ac2c78074926f07440f543618a7e0d82499c0ab00be075c2c780c290ef0b5c02e809110ed05b60b6808115e924be07b819e925b22a42eb4929868a0332242c21b182110861a28420858712141614927868a09cc61745bd87d216f447c48ab8b3e22aa1f7cb0d01dd04ce092861118ce04ca124c1d704920fba492c0f70f09248e04880c4923f16dc2ec859c92370a14061490d8a9a243247cc21711f1230e10b856f09b2230a48cc56f15ce0fa248bcc3116d124560ac8ac8921f01e448749138bc2040e0e9810282ef074c0bb490f89b205ea486cc07180209b22f3c09b0bcd242e0e881f286170744185419f859e0cb40cf490980ee038a483c2d700c90bae16782ea920b16641f448c187523082150c0d307560cb416782a08b17074c2ce44dd843e1372087ca950b16043a452c22f0a7622dc46047b398960a52327c235117d174e277864e82ff08f4277817e82c3134c0b0836885430a842e944658f6a25ac3d94319858a22920f1c2c503c5060e3d586110fa504b62778764810b060c38a40838a3a018c60c8231073e0354124805f098a0214041812d08ca0c62481c1f7037523f61bc840e91f708e439548f7841e08343cb48f388ba20f2451c0610019089645186bc83ab08940ea48bd859618822eacbed0d49169610d835188ba0d42295c297058a135c295435185960d442d28c0886a30dec30085d506a10f7629f822707ba11d445e813e91d7026c4f148e183f2057a46fc3a508352376164872691b71cfc60287028bff0e942ff840691af2a5433b48d3874a101a444c20f04261ef21abc0f706ad011e07d8046861708f4185440786f6101a255c4ad0955161e19585868433083410c4667847222222f4c0fd0ccd043e107810e845308e42f4418f8452063a468c22f08ea14ea467c23704721c1a466c37d0426103a362c21304221b12463c2370fb122fe1bf8211081d22e616482c5105100d611b8034916b203460287a2914b08fc37648a383f61eda01ac15308c200d23c9c6270af21e4a308c2370c211e4e0fd87928c23054c45545e5841e2342258c45d0961167610785e48ad70514308859a8963055425845338f9a11643e74499893204ac2ce446b8a6611ac2b5432589b21cc213ec27d08560c9244fc293051e100c5c0489b87be2d0a44bc437060122561bf889386f21b3a2c6c3db16ed129655a84ab15ba129457044ab894212ac56f40d981b2163210cc219042e1aea448c331106921e643c8b048a430e5c290488f81260cda445c43708560a4a444c2350e29221e1db8888910b0514367488386621b3215fc3a5052e0b1415f487f8662103a43ecb3310b921ce19886ce836322bc0d8833690e30df41bf86ba90d7135c3fe47ed900e217446a86da804b009406247bb85260a3c20182768e9f0f6c13b46ed874e249218cc31910f51a865db87ef09aa1fb2323c35b17990bae26a82ea8c770cc442340a78162))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c4ad87c4869703fc1a585a284bf0dfc12f81e10f6d168e07f869d0b460e9c1bf83c10bcf189c2e7c57912e9168e07f8551981e1eda260c6670e2a242c39544678e5e0cac39a40ff80c603fc379440580c6303c39043f1874e0f0431286d5080a1ac207fc46710e6119c36783f108ce03fc1bc81e081ff03fc12f86bc88cf119c217869888cf03fc1f8825f1122119a12fc22d03b6097a1f8c4c10aa20fc4367455189821544072885a8aa3256c260cc0f0ee1119e1bf85a287e30de44a840ff80c603fc23386fb00c61c041d2806307e219aa233c0ff08cd0d2e607834a81ff173c07f80630bce183c39984c10c4e0e942a8460f981e179c2e7806305e1179e2e780630e7d173e07f89650b9e179c607821d074e07841eb86b48bcf303c0f086ba8b9f03fc4b285a3874e18d20d0cc0f108103fe0d0806301fd06860d083a7110608741eb86ce8343168c607889104720e9c19485e9039606842868a908b070cc434a436b8c5e17841b5452386fa0dfc34d446f80c61c0a233c3a70bcd111e38c841b0ded10be198878287b31b9437486dd0dc608d445a4121969604842178292878b22c42a4425f8a7e097a148c33f09260a421dcc67d03a219fa112c22510590dae3a18741098619e21a5c3310f5d0bfe3db844710690bc637b83c50e31043e229810e85a71dfc35342b980c225da0c9c6d3084a1aba038c39505aa021c038819305fd0976169846683270ae417881928457232431341bb8b06124a0bfc21b06fe037a0b1c09f0e990556212809f161a18942e789cf06960ee40bf410f89a60daa058c0550162058c08781bb00ae05520ddc17502ab1ce407c86d4821f043c0b180b1044201540dd836103b6015c4d6825d10ca07dc11981550e7106ee08781630162088402a81db06c22c1c43289ad03ee08cc39c817502ab1b540dd858501dd043e0b180b100aa043c291873901f2306c36a410f8ea601540b18739021e016c43183d91099043e3a980550162058c39c823f01a60884115829f03b611bc23f81550f8e21840928517056a1b44045810e82ab1f2c22e8155147911be4318c1b074e1b5419187ca845701543a980b102c61ce442681db047e0e9c02c846f0456183c3e386d110c218ac1e0832911d5183e2378059045621e2237c05908de1f1c37f869688df0e9c237837f0c560f0423b898288df0164368846f0d2d179e3e785e70d39043e602821d08c2043a0cec69d0db6067435845ad81f2140611f83a70db21b3c19885010592121c2d645e787e21f122d1c33110b913c62bc89b082c702c40ed833f02c50c66243873c82c700cc47e413798360b7c39484f107ae1c8a087c6590cc2172c2d181630c7a04da058c0b10ea6015408783190bce1baa301c6d312e21ab218cc0550162043c38d8753063220e430180f90d6e015c0bc87b1127e0a2a301c0b10ea6043c02a84c50e350f3e02b81790f62106c417431986f6306c35b80f90631043e058810f0ee9084e02b81791836222442183d7109502c61e782130ea602c42f3c0fb098b0dec18c40b1879e084c3a9810f016213141d3823f01f61b142f38b0d01f608fc1d380ee8bcf0e043bc44c58a42262c31d85e68163015c0bc808b01f608fc1d3807f1836222448e82b70652131420780b10396030a109c3cf0426180c0bc89548c07043c109852112720f3c416851186321d4a109c3cf042603e444386bc8427043c3a98213079d0fc610f83d6842720944488784834b180c469410f821e0f3c3a981a507e20e7407d823f074e084c28845e781f61e12288c6d306ae016c3e443f1876e229c1ce805b01f622542f381e0834b20ec087c3cf07e2043a0cec21d024a145c11f80d30662173426a86590cbe2c342e5855b0a2206740d243f180b20e6e07c80fb0d79043e1f883cf0ea60e6c02d839d021e183c35cc09311bd183e2f3860e821f043c0f0888f047e0e9c077894b047e0e9c58685d70c220e04339c3310f85043e069834f06fa0dfc357810f0d35183e4b281e087370edc1cd88a7163a22540f0805b0bcf2a5458685d70c22106619887c487e30f3c3a983f1111e0e7402d8835074e228426883d710810fc611f83b7114e20d41bc833118790f3e02a86f287970df41bf8674878b087461383d685830dfc1bc8670818f031c259422b86fa0fc2102c2cb11b906c61be83790e61068632c8663161a157c07685e71131011e02a8047036203ec07e81a10e6a19cc0bc839d18361cb4392860f0e6d06c60d8871d106e03e444386b88363068438d80f90d6e05e41ce8c1b105e209c307883883430edc44381a0808f06c4431875300aa08ac20c81b1008e20dc37f86b683631d4c20c8055045608140d88047078a0f2c108837f047e0e9c54a8585161a0b042bc82c5160601dc1c083cf066e21421e7c33110b50f2e11f83a70dae084e10983ce878b1a6436c41b18ea608fc1d383c5107a1ae41be821f07ae20c40d888b90dd90f163a986ff07961aea102c41900aa1d4c11583c510920814198852110b5081634c82050d860dec0f0469986fe0782102ca95161a07842eb83790c221b2c10286989093011c3a943c5883201543a9822b078a1ae442483310a4220c2424c37f0f0b08fc61e43c58ea6106402a822b078a1bfe1bf8878878b0f141988784878b2a5416483c4883301543a9822b0832) (ReplayFast.packedGroup 6 0x1c40588101065e03b2080c173011605e409b88b708a6080c271822d00e21d4c11f80d3012602c4181834f06fe0dac0a281250c22054c10781330bae172c0808194828b0554347413781160edc1cc81db01ff06dc0fb818c811705cc03880b107460c0c02a875301fe064c045898703620f0431785e1028a04dc0b382370c22168c178413782e601c402a80b1074603fc0c9808b028a0e740d88303130e0f043138b1111b604da0a2c6710cd6106c33a408b832605cc03880b103f60cbc045817300e21d4c11f819301fe02c41d183c1128e189c317809f162217840a280590b461d94308860e828b051430888a0828b1a6c34a81450d21022e0b9807101620cbc0b9819303f601c43a9823f01fe02c41d183c1128e189c04d809f0b32039403b808b17da1abc17586aa83f721b44b2419380e203fc60d889302e602c43a983030d920e8c02a83c10c4a2c3446b416b928e027c3584167888e1c7a07fc17300e202c4181805501fe261c0cd86270af20dfc4d8811982e601c402a870281ff05cc03880b1065e0dfc076c0710f0a1d4a072c1db018501c603880ff00c605e433b80ff01da1ae4072811906fe01c403186f1056a1b9c4d6886f0c4e09241e040ed81da01c4031816706fe05ac38985e7139d05ae1bf8235126d059e07f82d10672039408c80ed06fe01c40318715046a130c0e881f30bb21cfc26e83950e550466031807101da03fc10185210232092c1db88a70981046637e89210dea0cbc1d1864e81db01c420240e588de01c607f807101ca03b408c81d702ce083c11c83a701260bfc1c04167840605e4344411981fe05e407281190326048c03880ed0472303c049816706520cbc356860308a602fc0b5419381fe024c19b8071047203b407f817901ca046436d867d02d707441fd84610d8d059e11c83a707722332091c6af02aa1b4a08cc07101da083c07280ff02f2303c1d38093076e138c29088a702320ca41f8837b09f605543544119847217c40e5859f186903b607280ff02f21a72072c07101ca0d3407680ff04061e42076c0e500e203b407f80710472024c27181190d31039603880ff02f20d2c038823901ca03fc04984e304be046619485f1039617a2076c34d04720e9c2cf84c30ec501c607f8179181e03b40b3820303ae046435c887102461a4435d86b7043a273c3138b11180a149c35984d300e225da091c0ff02f2303c076820310e21ae41d3855102460ad40b583c106520f620b5c0ff0406303c268817910e2075c04986271622149c26983450be1048e6078203108103b607f8179181e1af40728c0f074e03fc0c985e502d603b415a812304360dfc1d3832903430f04047c08f0c4d05ae1bf8c0f01260edc1cb84e30c3e22dc45384bb09ee05ac22f81a107820ca4149829505f60a042fc82d500190686313857903f620b20c9c37f181e0e9c07f809306720b4429084d10326068415a83cf056e149c26988f51059068629081a083270e9c3d187b5047a0fbc18b4123824620240aa882681db20e40aa880c81cb03fc0bc809301da08e40c9820303ae0d2c07282d30bae0bfe58684b301360c52169c5730d0d039607f817901da064c101834b01ca0d343c642b787de19620c9c0ed04720b4c07f8179056e119419185d70bb22c34588847703260bfc1be89d9084a1b4223bc0e5069a207c185886088cb03b407f8179056e0d2e4a5874904720e9c46542b781fe303c15b43238ae61a1c261876081db0b4c07f8179181e0e9c076820310e20c8c1e183c10c3a0ca41a589cf0d6d0d2e09188b8864703fc60780ed04061edc3138b11069503b616980ff02f2303c1d385e506d60dfc19180ed0782187419482b507b3048c4e7882686d71a9c0aa86b68647303c07f82d30bca05e41d38323078611dc45c43238c4a2c3431586a7084a1ada169c0ff02f2303c04985210d720b4c11c832306d60df44ec8687069b08e41d383ef06990dae11c85830bbe18041b5833709bd0dae582878c8647148c1b58b050e8d0b4e07f8179181e148443882d106720e9c04983d90646119432c86630c020b4c405823d07dd0b4e60783a707de08f41694465937230140fe84d311ea20a2191c6bb107a0c8c19b882a87b30e9c34887b5043e11941ec45838ae6160a30ec9cf107103b6312862701da2c34588861d03fa202c21288368c3b20e404f880c8bcb1e8c0aa87b08b071b5c261881e87b30cdc3d640ed874e18943138b0d162212cc076823d10162034353861d0f450f3e11e880e8697303c2c142ff8d5e07f441042b793a6187a0b1c62716221cfc602872a81ff058c07f8063056e092c2d1894f05fe261c4d683d885ff221c07f42f18e021bec490892a856f058c031834b181e0bc438f4213819a030c194897e82c703fc2d18b1d06ee306c15b888702c61d7c4e7862716221d740a2876282c708e458e8377074e058c4438b1d06ee016460d82ff07860b1410942ff8c4e18bc58885e10bca18d215bc0ff0b462c741bb80591836303c1d382b7127e0bfc1e086250c4e2c34588863a85ff0f3c41c42b7874e03fc58e8377056e0ca41e086271622306c60782ff108118ee21287648a6714cc3df46358f8205143e4460f8f5205143d245a383ae246a2c1c83f03fa21021a5cc1b01ff018c07f870301fe168c1a585828aaf0cbc2ab434b81fe)) (q (ReplayFast.packedGroup 6 0x47e020867681af010406b40f382161cca076c0710e21035e07d808a81570e8c21c8840813b01c43d04055847605941d181cf065e13bc2e081ab06aa1712020c0410222035c02a813300aa035c04e81350082044413780ed00c6017c05583a507ea024407980c503960ca409388cc81db204c3d386ad01fa0ad202ac0d7013a04d4020806300aa03b41d1837d0246205408f882c81db03b40318055013a03f412b4123858a10c206bc0d7013a04d4020811101d21f2c295884c81af0274031817500a902760208111013a035c0918133903a047c41d4123826a0104137811101ae13ec04e80710a16048c031805f01560e941fa809101e603140e58329081e049e07e86d4824701c440987e70f4e1ab420981d301fa07ca06bc09d026a0104076806301ae047c41188150f561f4c19788f10b4a208208fc1d901e5035e3b880ed0746027409a804101fa035c031805f0156024407980c503960ca445f819b046e1e4c46340d786fe20543d5840b139d027604e8199026a010408880d7024621943e5884d107623c403181bf10c60b1408f84b10c921212088c05f01220442091c09d033204d402080e901ae03f409b85d90bbe15e43008b0300ee04441d2840710990446056893a81af09bc06b86d50db60ecc61680ad05a214741cb8bcb03da0dd4093844b0a75027604e81110f9e1edc03181328223027407680630246015410d837f01a204443c8813380aa03b41bf80d103320c0c27b88f1092a04cc3a9411182ca0e8c3ea81cf065e13bc1628297047604941df86250c4e18a42df85cb0bea156c0d485190556144c08881a28247015404e80ed06fe03440cc830309ee04d442a882d0fb223c40a6832f10a6125409140ed808209bc345409d83320c0c27b809d0496066409a804104de01c436386a506f60cbc03180ec826f03f415d4135808205ec09b813482f7017c29a4137876602b419c82d106422ee444b88ae826b017c493409d81fa0272099c32f09de1e3c091c23b02ca0e8c1648487077e27ac31385710e95047e3ea824f0fc1038636d80e110d102de36a80e110c5020e0c983be80831e0c08f8083016e016412c898300821f2c432828b10990106031805500b2048c031805500821e42091c82d0f7e215409b841d0265047e05b8c1909c20a62041c0b704b2016408f808310ba1f1442389830515020e05b805900c6047c3ee824b00aa01c41db8c19121a01dc04187c50246206208fc0b700c6015412c8059023e155c0bd80b704b2047c2ab83790496018c02a83a500b201c41db8c19121a01dc04187ab026a1efa08fc183016e018c02a825900b206541d2898302a608dc1bc819d06f2047a0cec03d10a906560c1824b016e018c02a825900b201c41db8c19121a01dc0418123103a0de440a859b032716c41f04183816e018c12c80590306064c3eb856b0fbd064e3ec81e30fc9060e12580b700c6015412c83a500b201c41db8c19121a01dc04187e106f20cac3ec81350fa505ee3e780410f7d04d616283bf0c4e16dc2fa816102f504ce40a828b1045048e0928153041a073448f859d02f6176426985a1026a21ea08cc159099a2c1205bc0b70f05042e46a85790c4e0e9434240b78216018c02a868b11aa15e4313858706f202dc1d283c30232093c02a8379024623c40994123849e0b2443140b780aa23542bc85d902461dc405b80550576060a091c05511aa15e431385870bb2085c1bc83a507820ca43b883f504aa064c0e5812283270aec3e886110f4d06360e9887e82eb0cbc09b416782ca073c461410b8f06042c4c5868b01fa059c0ba818d049e0e943e5884d0b520b142bc862713060efa0c6c24f00e220020bac0e900f20b3c19584ff074a241431383bf058a215416488f110a5059e038882d0f6e1fc42d483a50af20b143138891077d047e16283bf0c5e17842c540ed87461b1c34e86b10d7a1a7c0e682c501da1672085c89502161a2c0318055049e047c08c81458266216442e8983103204de0e785d2826701e44c18133103a21940e78b88826701e416784ff0202208a091c0ab0195047e127806300aa099c189878306620e943c3811f0202208208fc2c9077e2414313411980c609140ec844d03de047a087c32b0a09042e34580fd0ee104060b281cf0b7903b62a983be80e305cc03880e980c60152061c73b0e3e117448a408b8cd21c82042c00700b901c6379808b00e20214061817900b203ec42087b7105a2244145408b8116030e0ba8221010a01c407483b703b603b4583844d03ee040407f817301620c0c04980c3000e042a080c07101f202140ce875281ff03e436740ed83b60f14132408598360214045c39b00e102161db81db06c203fc0428c0f0ea60d840388c1b0b59021603880f918361a72038c08b02f204040b9807100aa021407683cb011602c43a989cf0c4e18bc2bc8b110bc2184408c871f0cda25ec10e8c6f1372043c38b411982e601c402a80ed0cee05cc0ed822100e202c402a808501da0f2c4e78627160e240c39f410181da0462042c17300e20154076808b040602c4181808481db05cc03880b1065e022c0bc80ed02460404038875310e2148c4968610824705cc03880b1065e05cc04582df020201c4058830302660df41bf8bed024504ce0ed808b00e21d4c11f8093128e026c061410182e6) (q (ReplayFast.packedGroup 6 0x1dc3ad878f06f6117416583bf0c4e17d42cc82ab06a603542b6877c81ab0f843c1407d874e0dec31c405580aa01643bd4055808201c402a896501aa1a2c06b80ed10ae1cb460a83a700f903b64b283a30e6603e41e082570c4e15e43f640d7821603e406b8737182a198c2af856e81af042c07c8079021e1cfa06ac6a50436035c06a87fc81af1c341d380f9030903561d1871101f20f5c4034055806a01040388227013e099c45d844d0ff21bcc06a80f9021603d442180551021035635486bf01861b0204fc09f018e035407c810b0f050356063809f006a089c06a81d91742140434f40d58d9e1b54069c0c30d61031e02086f2817f040438a409f806a089c02080710e220e9c352837f01f20f04313857902fe01dc05f81d9013d02fe5d08753047e084a04fc07101f220040aa87e880fb03e42ac4035806a1edc03e80d5006a035c3b34089850a031203ec035013e01c403e8089017e0cfc0df84830d4215941628ada817f01f406b81ed013d022603e803501ae027c0f6882a80fb00d406b809f008201c43b3807d01121c7c41c80bf106602341a28929018a0a140ee40bf81a61fbc16d84d9090602fa004c0090979030e26c81cf032102fe1bd82c5052e166c4da88c10c49022606b809f00820edc60180c280fb01c406b80350ece0edc044883908fe153c03e832f15d20d1424186a115f9022606b809f00e20edc601890c80fb11844794035811200d406b809f00e2031c076813300fa06fc1bd823901f60e9c05f83710ce502fe03884ed0a7101f61bd807109da03ec1d3807d0bbe18041e08329017e155a03ec07d026701c4276823901f60e9c3cf83d707021e6458684b3013607dc3cd8155065e1e5446681cb129103b63cb83710f79031e04f8089006a035c60180c706f603b40f6820d047203ec1d385570a7103b606b80350112027c60180c706f6306403b80fb074e01c407687990c4e07b42fa85990f36058459540c780e223dc3cb87b906f2063205fc08d125203140e5817a811300d409b407d847203ec476403583ce02fc04f8071036e04cc1d380fb047200d403e82b7180901f607d83a706f6083c03e81f7031a1e0201ac0fb074e00d43ac407d813602cc11481cd0ec500d6063803500fa022445187528267027c0f380bf008204cc48481f70ad61ba2099c133036e027c05f80d7008201c40f781f70e62120c49884d9067e06ac56d41f7811a24ea0f7c09f121202fa0f6cc19020a300c12885e283cf02fc04f81bf00e2010406b81b70e5603ec1d3820f123a079c0f6818d847203ec0c641ed86e221120f3c7f707ae1fca0dfc08d06720dbc01080a7018906de04f8c19020a035c60182510bc602fa0cdc3a303d9031e11c80fb180a031c33183290c0218fa0c9c2370e0906163ff83d70ff5040e0f38102817f01044d680d7013e02fc0cd8c03030a06dc42641858082035c04f80bf1806064c4d680710c4608e404681bf03de30140638663065206120f7c2391806083c40381ed865e14e20dfcc03037e21520f1c345018906fe1b887f8818f3014230865907f62c340e580c6833702fc04f804101ae01c41db819b037e15040f185490906298c21a895110ad078e06b8541013e09440f083291832041401d828e837f01c406b80bf0c26010404f819b065e07820cdc9ad0c36261c1e086270336166460c80770e721c441f08732836f0dcc43240bf813e035c02080fb017e300c0c9c73f0e56035660284610cc217dc1b440bf817e03ec02089ad01ae01c41db861b01aa1524241898703360efc395873f0326196432f860b0e66145c26a89f30b660b3c39c41ab858a1ca20cdc62716221cfc0c9cc050df2136c38440d581ae010404f83b70187306403e823104a20e7c28e80d5076a030c29d825b053a2de41ba40c3983201f41cf851d01aa0abc1ba82d907c6132c13684bb05220a5205fc0fb013e010406b83b7017e300c2a5847f01861cf40ac845b1591030e0618728817f03ec02080d70336186c05f86630c02064a0cdc0d7013e01c41db890c8327066c0c987328337186c39384670245064e4d68205077e0cac39c40ed80e203b2079c52f0391035e02c809e817f1cf40fe873e813f035c04f80bf0335027e05f809f01e6035c0c980d7017e06ac04f41b1908220d447f87f0835701c43f881a9821620d20d1c23f0fa903ce05f883f059202fc0208c2701ae027c1bf83c30c4e13c43db40d7813e03e402080bf0e41027e05f86bc80ab034c04f8054817f035c07980be823f0b143de4119858a1e5a079c0fd074e08e407785850af20dfc4ba40ed8d0a1e6205fc0d7017e010407e8071029902fe02080d70232047c07688cf017e03f4079411f81ae03f41bf8133023e173c2ec411f81fa010408f81a302da0ae20d1c66711d905b6052816c823f03f402080f281af035c08f83a7047203bc58685d700e223b4352418d874e06320cec5110fd5066e11281958bfe20b20c9c193086621020c9c34504e61ecc1ca8473053610820a6c14d0cee25d42bc85d90c4e060c46988fb11d9060e469870882f7026c11440bf808209cc1a287b30dbe17cc03b80bf04ba171a0bac273066e0a3c13f80908233010439e80d7023e04dc099837f023105361bf837b0cdd04de0208702826b234c5828726826701040764127874a0a22091c3a512b9) (ReplayFast.packedGroup 6 0x36c47685d90bbe15e430080df00ee03fc05b833f12ae04d207fc8d30fb103b6069821706fe066c02240e5809e006c1db854d027a039406980fd009e0edc2a684950faa1c8441f883b090e044419f889115d9039606980fd008b0cbc1d1837f092a22e41df86270b320fa43ea8835107e121c022404f81a60dfc00d804f01f20e9c07283dd01da1d4c11f80ef187a1614197857900e2050c40340ed88ae15dc2c08b0d0cca03bc599823f0fc901ce03980d30036022c02d80f90faa131441640e581ca034c02780f906fe006c07680e300e2016c0ce40ed809e1d4c06980f906fe25d4454857681cb034c02780730116006c02d80d301f20dfc0ca845681c701cc063c32f1879022e0e985e8809f006c0698109009e022c02d80c701d20dfc39f81430af2189c4e780710305031e1bf84570af216043138665139e2ccc432824f0e7d022e027810901a6022c074871100e20cbc39f83a31265022e00d810900b6013c069808b0e420e941bf88cf01da23bc0d583c28117034c027810b0212006c1bf805300be115c061858101d6199443e404f8036022c074804f00a60424069837f01861cfc10f80e30e22076c03880e512860cbc03b857b0c16031c39940e3868a008c0ed86e08117034c10b801b009e014c084837f0186022c39f8b330cc6157c2b780e301fe1cca045c01b13be034c1bf824f00be03ac0a2404f81a6036c02780e90115013e00d805b009d042600d83dd0212046607486f2821f03a4388410981a60424085801b00b6043c00d8053018620d41a2839701d60314468803b05ea0a3a087c0d30212042c0b981d30036034c1bf80db00a605340f580c300be08dc07587dc8213006c06980fd07ba042407487208213006c02d83dd009f006c02980d301fa013c061c0a90549013e08485770afa15e42fe85f70c4e20b406182bf05520ca40274109842e0dfc2b780e3106a03fe03b81e281f7055c32040ed8c5e17843138b111666064c47640d9822220ea037cb3310810026030861900a6228c094805b0446277c2d782430012123425c84b703ea04fc10580d9118a01bc14880c48013090c09484550a362d2c220800881d70d1449140d788ea2292020c12900b6090c5638c0f13be0e5c45284530a5a0014401804100c200d404888ad0769034e00d80570d15033e02b86c6818f0e0c17540c386f6048a05fc20d02ed02c607b89a080e708e40d1407182e602c2020c07302e100d628e846a8037034c061803500360b7c05f80cf00e201041a280c7074e0b5c048805d018a09d404d82fd01d615842698585023218dc08f40d3818e010401a82270036030c03883450f4200d4061801b05be02fc067869d0f7e0b1446986270af2271422680770f56105c06240cf86fe0dec34940bf813e006a020c0c3008202fc07c87028187031c05f80f906fe006c1a283a7006a0b7c04f82d7136202442bb8653018902fe00d803505be1a2a04fc34504e605d41478617052902762a285ae81071ecc22282948037006c3e2809d006a02fc00d8083019e034c20e80590f56030c04f87ca81a701c406980d50d39034e1d3879f0d1a087c07c83d6819f00d405f801b0082099c45d80cf0aae07b448340cf813a00d41138071017e14fc13282611176020c00d80d50d3a306413680c1017630c427a811d15e2033c3a040bf817e034c0388483013a006c02c83b709b211fc2a2853315f9034e00d87cd017e306403b809d00b2006c3df8419059601540f687ca813b006c04e40bf8036020c04e80d500361a72041c01b026d01561bc83a3010500ce18c8706804700cc066401b885e0154011801b00b2027e19f8051014e031408285e304fe09dc2218292807300e4090407d874e03e411583c08037006c02086f300fa027c4b283a7182a198c30083c101f21a2a04fc6db01f2042c42e407d8082006c379896500e2201c10e83a700e201f41e080f90cf501f63138b110b9a1ff2011c01b00aa00d402083b70046016424486f3074e027c05f807d0f1d02fe10a87790f1a0d443a8409f876e151423f807109fa0cfc574407d917a1dea011c07100aa006c1db85450046120c2ae84d709b22172011c965100e20140fe809f0cc5006e02a8035008201c411380bf04ce22ec29f844d04ca042403e8c1904a2301c13680c10176134c27a8a270236008c5698a9b14222bc400d862c80fb034c06b80ed00fa1a2a076c6810ee6035607c810a81a703543fc40bf80aa034c05f80fb0d1608541bf80ec81f702fc03887fd0d4a086c1bc80ed81f20e9c0d040bf80aa02fc069c05903d902fe01a805501a602fa06bc6770e66059c38a40d383b202cc32140bf80e2010416087110e661c540e781650cee1cf447c85bb013f18040934055806a01c402a809f01a6035c20e80bf0516219442e80c3104502fe1d3837b100e3014310865f0cc6182c40080bf0ff9035e04f805501a601f41d3837b0db618843678c050cbe182c33180bf0da9034e04f805506f60a7c0208163024502fe28b84d50541027e02a829f006a01040388227013e22ec29f815f089a0994084823309ee02fc60c8251180e09b406080bb09a630c45698a9b15e22844513811d003618b401140bf86f601c406a80bf00fa1b540b580d301fd02fe3998739017e19da06ac6e100fa1a9204fc055008201c404f8c19135a)))) (q (q (ReplayFast.packedGroup 6 0x452068c35b175d031e0968786817f11641dd814a816f31d437340ab86ba2c62054c647182d02761d7833d0411006e00d883a812f0f4c5d583cc812b2b342568ae4811f0084617408d867a2562045c48b06ca13a2044c3db08f501e625584a5094e12bc579400980122a7a039c0090665018e00482cc809f0024427404d811a0d0c044404186760ebc5f3403d83860ae2019c0090f1600f401980410daa1fd4031863110021ddc0e980d107f2083c0398153024a16742eb804d0b56145c432404d90360c7c40b4041807a00cc20488010daa1ce407b81d3016217642bc88d510b202c42ec857901ee07cc10783430116213201ec045009e00cc020803d09360d1c0d3879c807b018c31889bf0eee01e40478097009a02a41c5803c811f018c0a9809c80f31b6403c804d0db501060278631011e1fd4020408f8eee013a020c041100d013e019804f012a074c34580ab011e1ccc1f485bd0c1a0794489408f89360d0c1c680b70e56023c5da40b782b2083c1c482c708ba0a5c15585fb0bc2169c08140ab83a60eac07b815903bd025602780330d4a1c440ac8239075603dc455408b81ba13a2027c0330eb6022c04a804f0e7a1d6c04a804f01560d0c07b823903a6083c27480b103e61764429857901b9013e05b804f0e7d02de0e980f7033e0d9c02780f704722174411816d06ae07cc3f282b910a9025636c804f0db5022e045875a80df00ec5a340338eb600cc03788650012217c36a81d3166619942f080b10cbe16e439c863107622074274890f10b101be0048033012a219c04a875b00661b6c03780a9876218c4274882302022172037c73f0f9e08e41d580f700b621541c4806e812b1d6c022868b1666197c30583e90cca178432c80d10a2e022c03183b10c6213a42df81d3041a1f7440c89bf0cb613bc1de408b83a61a2c59986650bc202c437940798d9e05a435840738fb61f7c18287d08067022c3a5875b03a602a403c805b0066102436a8739124a2132019c05b0152074c05b80330cee1b1c1d480950d3e01cc2e186b0812b02fc04a84b4806700243c5834300b6074c10680d1006601cc27b86f3075603dc18580b10452005c40a85d9061a0c241c48297082101ce004878b068601ca019c753017e175c2ee8b0d0bfa1914172872b00660ea41e38297058e0af421e8279052502de004878b0686074c106873d0db203dc1b38821016e01cc3f140b781ee08e463540798152074c05b88590daa1ce403c838501ee02c459789c4816f1a2c02d81d3016e08e41d580f70b3e02c205bc0d10e661cac1f483850b7a0a5c30381e9118102ae431873d10b624bc36c40a980121fd43c5409d8fa604043ee409790c6208442d81010db101ce030861900e5023e0d983d306c60d94139848b0a5a0bda045c009009e1e2a03ec07d0e161354387407d89ae0c92038c07110d61e02038c4d509b21d6202ac45107cd013e29e82e6808f0cb428a404580121e2a020c7fd02d21fa200dc4ef101d002600d8045076e011c1118c0f0012027400d8045008e303c004805b13be034c02780f900c60dfc1db804100aa1fa411e88050ff20b2c3764055874e03e41bf80d510320554423885910b60b2c100833f012e189c04d857906220312023c04700e2034c02780f90036022c02d8841034a20b2023c3b700e21524069804f01f2006c022807d008e015407c81b0808f011c3ad40718ee201c4045c04f0116034a038c071011e013c069801b008a0dfc4a287f1085e0782045c2390aaa17a2038c08f003608bc069804f008a0edc1cb8071091e15345a78453000a022c3f882390bd207443aa408f81a6013c07c80470352034c00d8045009e011c02d8071042e0e9c07c837f1172023c1e1408b868a01ca03ec1d711ca063a039c129048e200c0308091035d01c609480d680ab01841a2809102da228c13a8c2f05fa0a54059857f0692191a027c04500c61bca023c23901150116069837f009e01143a9804701f2015403888791009015611f80d301f20dfc063404782320116022804f008e034c00d89df00e6034c07c837f00aa2a52039c0f906fe1f8c3e982c9047a1bb2037c0ef00ab14c422b4047808a011c379824f0f0d011e0698217003601144ef837f06060cbc02380f901aa055403e80f5103201dc11f834515f6251a023c01b008a277c18184f7065e013c06984950ea6011c38a831909de040457583450e65011e027832f01a61e3c023878300f20b2402a40478036017c07580530151011602780d300360edc2a68045008e1d4c03780710fe20e9c07c837f042220141e880fb0596201c09e87f880df034c07c837f01c5011e0398045809e0114074810f008e01bc467872080df01143a980e9009e034c390832f074603f42f681570e790116037823301b201bc022804f01a602dc41f82c9015502de07e823704ae1f92037c045009e01bc05b8721009e034c1bf88411666198c300883f1076049c0888890816f011406980fd11de013c06d80e10fc901be06980b706fe01bc19786630c02049c41f40b7842e0dfc07e819a808b02dc119804501b303643908c2d1075036611988cf185a0fd2022c0b701ca006c02783b70a9a04f4069832f0216013c1db854d008a08dc4b187dc816f013c1db854d003604f407280ed01a602dc39080d9035102de069821706fe) (q (ReplayFast.packedGroup 6 0x46008802d00622ac402180450cce0d7a018c3fd020e164c2ca8605038e018c000836c805b281c5578ab3143a2a84018802d0a3d03a6092802101d10496039828e81d3100c074412384fa13e2090c0d30202048401082b0824301cc06780d3017a036414a84bb0b1a2582060c0c101a202ec07e832104fe163a00cc019008a1a0c26a80f70e65011637880f70d11008e011804480db01b4022405780ae0112043c0870089039e073804480c3018402240418082011208fcb3b008900f601e8044816b02d4022408b8116011206ec0dd008902a60548044813b0274022411d829e0112074c0e9008903460688044815702ac022411b8eee011204bc097008904665148044822f10fc022411582fa0112089c1ad008904465f38044821f1e74022410d94d60112085cc1d008904265da8044820b18c402241038c960112080c335008903fe274804481fb0ebc02240fb8682011207cc38d008903d61d8804481c3150c02240cf87a60112064c3cd008902fe1c98044817b0e3c02240a1851a00142c6408d945628e44fb8789146501e6022829317ce0a5401d83af05662d1c03c407386760112033c24116161132028ca91167a11f2026c051018a041401d804c80af0d1c05e404d851e0a4c20180e0804705e41a1804d03ba008a02ac7690ed619fc48c8756809302fc351404390821d9c230874280630fdc1fe8ad0802f13dc0638016802b0054431402f84222532015c47100a900663b484d50edd00562778820802300444ff80af14ee00ac016802f1446299c539801514de0c9c53c8503006100564ff802d14ce00bc539843b0056288c0578a770a1a141c53f8b6b15010046022801114f2010c0678a73085a0a1c53880150152124a00ac9ff002a02bc53b80431502141c5378019017628641708066808727fc021801114f210ac00c89ff015e29dc26388e9050e29c400a82dd009229fc2b48401099216241f3807305b60b842e8804509d628641c8822d030e2c9c180831d01ea044c02b844f0371010e0218a7280cf01cc5fd8614802302bc53b850914fe140c540850f14de023453a8a23086e132421e801913fe0a540c58a190022019c024856308c61724050408d815e1952018cb5d1501006601889ff015e0c0c0218a73085a023459a80191445023601889ff06060232018c0af14ee29e42818a81015e29dc0648a23060e29cc21b8a7906061424541850f14fe195c5378597032e29f40cc81d714ce10540e0803114f6045c1f5849d0c110326064843714e6033e02189fe81930c0c53c80af14ee14242878a7f16ca29ba046c04314e602341438a70811b0234511802b015e29dc00a8b27031229fa046c04316ba29ca021c0af14ee010c5118307008a00bc13c80af05260f4c2f780f8808702bc53b808d017629bc00080430a1a29fa046c0cf005e02bc53b8a19002201242b18569092e1624064808d008629fc1718bd500e5032650c8011019e02bc53b8a23019209341878a668087033c057888b008629c45e482790526158c58b8497005e02341f28303008a03e41e9408d833206f404640f984f6107c2138a7d14ce12e454340cf950202bc53b85ef02b5010e13c80af008502362118a66809f033c02780f70e55013e0278777009e18c4046884d108e05a440a40cf819e1efa07ac33b011503be49e8b2503b902a619e80a8801300540044033849600ca076cae3008903ae06c899881cf0d0409c40db8126076c066407980f2129407380da81d30f5460b40e7894a128c2548ac281cb03dc00b40bd8c2e0a3a002c005015e0a5405e861701b2034e60b8044817b001414780af868e011202bc52f0389002e0058064800b015c00282ef01b208bc05e4057804602bc11780051516014c06c804501a2034c60b8529028e015c049803580661dc2002c0d9045e14ec22980050a6e2a2c02283c90a520bb401a40af81b208bc05782ef017b016c29440af81b208bc02d8529017a138c07180c5015e0772071c15d0089038602c827681bf13544354061868e018406f8c2f12a6008449a84bc81bf12e45a3829281ab2d1c44e8282812b00fc5a3408b8a7a0ba2043c54305cd01b619e80c4807b090c01e812905ce150c470822300da303c1a3805b00a61244451810d00720a3c0b7813f0ace0542036c06d02520b9c2a18243007a0d0c4708335037631f444f8c5d08a901b619a806d071a0d0c06881f101ce0184493887680db01b41c682e70a86090c131803d181e0d0c06882fb05f2133c20684e71682146a036c34100d901ee03d80950942127c55d406d81aa01844bb806d010e090c1c682e70a86098c0458ba702920bda06ac01d01aa075402e40d585be0b5a05fc4d90d9902261ef865c807b01140ec864b0f1e00f4022824304c61e4201ec03d008a090c131841d01a900f605f84d7093601141218263007a2fb40ec8a9300821944070842b099e022406f40e1893628b427983df0892111406fc079094a2b042518aca817f10742ea81d9008a090c1318bed0c96201440380bf0ff20ae40528347019503761a3802281b72af424f8abe81b30e44022403d83b2091c5ff868b007a099402285430f1d00f65d08227048e1e4405f803d0ef5035e06b80d913d21de206cc45b08b21d1206bc8530e8e11843c640d58d161dec3c880bf871602fa069c2fb16ae) (ReplayFast.packedGroup 5 0x37408481d7000a0212008c0f9000604642908546801302fc02c80d30059000e00480030f0d00260578087000603b406e81cb0012004408581d70026043c06483a10056175c3268659002e00c401180b1110900c6420801b17de20d2015cb0d002e164440786b101ee11b200bc7330e7e1c840b48714802702bc06e80090022042c06780d1010e000c05e80610026241c02987bb007600342c7801701dd008e27b82a30e7e039436d40178012004405780bd019e000c03082a5002702bc02f808f00e9004604380dd03ba041405780cf0006002c030805900660152005c0af18ee0194061800b10ea013404c4009815e033c05580d1010e000c07c809f004621dc0048443088212e4015803501f2024c4b6400981f202bc04f80d10006046c043802310ee04bc06e80ed052a31f4134804b007601bc048806501aa240417d845303ba134c00b8771008a14940278661070e17dc14b82ac800703740208101015e018c0548003020a00c444d8295004a09da001c087016a02bc045810100c601b4060849b01fa0484068804101a60ddc0e5832104fe18cc001800900221a82004c0af00c601b4060807701a203f4190827f04f202a406980410202022c05a808700fe019400487330e221cfc10386768013072c1bb800905e6014442040098d8e1a9436d86cf04320fb414b83ad0b9a1ac432c81b5120217f4161400380ca050400180091499000e350807d05e6000a004c9fb14b228fc0048a4717e2004c517407f803a0172031c0af016600c401480a68063021c000c00103b900b63a78492803f00b401e8c77054a1db4032803b003e00c40ed8102805b00f463b82a50eda019401d801f00b60f6c214802d00c602bc0628083012609da031c0e1097d00b602d8062803f016c11188e3005a007c47380638882028200fc02d0856088c00f81ff03f204ec0e48115015e048c024c0c7008701ec3c7402d80b600b40fc81150063111405783f2805b00b4002822311ce0ffc0438478805b088c09588e708d22d9a00fc429093100663c781590d39004e0098130802301f407b800381be0122000c07301fa025c03980cf01a603641bb80fd022203a4143827f00fe05cc0808121016a12e42c7800d11020314066800f169602b40e5801f17ca241c0a080010022000c51d4011802227e451a8c6114ad0046021866703d61a2a001c08d14720a9c51e4001893600640088001000604c45708a0d18c22a92000c02d0062018c1fe81070b2a071c2f5800104e2283c17089f480c728145368c61153900c602182a7016d00b601680430262011405b8a6914022a24230831a805b282c5518c6115a9))) (q (ReplayFast.packedGroup 4 0x94c12a801901ee1bbc063807a8037199c2eb85db161a156c0788733008e1ce200ac00700061e3c00d807a8027004c00a80eb002f254c02b4015815e001c0018108802700dc06e800703ba0294006802100ad003e07a8007000602bc04b4007815e001a005c003003e2364200801109c9001e0038117001e004c003802301fe0474010800b007a0172007c023021a028c010826a800f005c149803b0046001c01280c5001e0a0c5a383db001a008c015800f09ee005c00180810029001e071802b005a008c0ed800f09ee03d41ac8363002e000c05d8007007e025414183db099e0bec00ac27700f20acc00a402d81ea00ac00b800f019a032c03480b9007e0a4a015c017001e0764065829316ba012c0334015802a010a011c0170529007e1ef88b2802f005c0ec80dc802f008c007800300562e0400b80830566012200bc02b0006005c00f80f90f760084041401f802e000c01580c901ea020c00f802100ba0b7c3dd402b802e0fca011c42b001e000c0448444802f0a1c02b800f8202005c0018041013a01cc12780dd0242076c0ec803916ea223448b80a9003e029c007807101ae2bdc5628aab18c2284a00bc073052602d45f98041049e008413f805d007a0192009c1db01b9004607d80db01f6024c07380c501f2042c0018011021e) (q (ReplayFast.packedGroup 3 0x1c0018109015e000414982950052002c0048003000a017403c878e801702bc0008029052600ec00680dd000e00440b681dc800302bc06880070006000407c809f0212300c0028876800302bc06e800700060004062801d001625042c7818100760a3c3dd8953004e0422005c00f0016005c0578001018a013400e809900d6244406e80070156004c03f811f00ca100c0ee8003048e31740794013801602bc00080c5003a016c30b87ba8017001c001811280030374003800b01660002005c0af0902026c21e80cf01ba072c001801309a6002c29685750b6a245c06c8c19000a075c08780c907420054333802f0036) (ReplayFast.packedGroup 0 0x15e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20310 : (runProg 6 (evenMask 217) (s20310,get4 s20310 0) p20310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4309 u20 20) u63 63) u84 84) u127 127)
  have u81 := (R (R (R (R Z4310 u20 20) u63 63) u84 84) u127 127)
  have u33 := (R (R (R (R Z4311 u20 20) u63 63) u84 84) u127 127)
  have u97 := (R (R (R (R Z4312 u20 20) u63 63) u84 84) u127 127)
  have u72 := (R (R (R (R (R Z4798 u8 8) u20 20) u63 63) u84 84) u127 127)
  have u39 := (R (R (R (R (R Z5396 u20 20) u63 63) u84 84) u103 103) u127 127)
  have u68 := (R u100 (R u76 (R u72 Z185 72) 76) 100)
  have u71 := (R (R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88) u104 104)
  have u70 := (R (R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88) u104 104)
  have u69 := (R u71 (R u70 (R u65 Z221 65) 70) 71)
  have u6 := (R u70 Z247 70)
  have u7 := (R u71 Z300 71)
  have good : Claims4 f s20310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5642 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1494 93),(R Z6796 u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2550 113),Z3686⟩,⟨⟨(R u76 Z489 76),(R Z5990 u68 68),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u100 Z1801 100),(R Z7510 u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,Z2785,(R (R Z5079 u20 20) u84 84)⟩,⟨⟨Z883,Z6390,Z883,Z883⟩,⟨Z2188,(R Z7851 u64 64),Z2188,Z2188⟩,(R u60 Z3056 60),Z5220⟩,⟨⟨Z1345,Z6556,Z1345,Z1345⟩,(R u45 Z2334 45),Z3458,(R (R Z5401 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5704 u63 63) u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u93 Z1527 93),(R Z7305 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2588 49),Z3741⟩,⟨⟨(R Z536 u12 12),(R Z6022 u68 68),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1925,(R (R Z7570 u88 88) u104 104),Z1925,Z1925⟩,Z2844,Z5121⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6430,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z2237,(R u109 (R u93 Z3151 93) 109),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z1369,Z6594,Z1369,Z1369⟩,Z2382,Z3528,(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5752 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1580 93),(R (R Z7432 u80 80) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u100 Z2660 100),Z3823⟩,⟨⟨(R u76 Z607 76),Z6218,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u39 (R Z2001 u7 7) 39),(R Z7675 u88 88),(R u39 (R Z2001 u7 7) 39),(R u39 (R Z2001 u7 7) 39)⟩,(R (R Z2891 u88 88) u104 104),Z5159⟩,⟨⟨Z1148,(R Z6472 u88 88),Z1148,Z1148⟩,(R u100 Z2279 100),Z3306,(R (R Z5315 u20 20) u84 84)⟩,⟨⟨Z1408,Z6634,Z1408,Z1408⟩,(R Z2458 u64 64),Z3574,Z5488⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z5858,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨(R Z1655 u80 80),(R Z7486 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2754,Z3877⟩,⟨⟨(R Z695 u6 6),(R Z6344 u80 80),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z2151,(R Z7808 u104 104),Z2151,Z2151⟩,Z2989,(R (R Z5195 u20 20) u84 84)⟩,⟨⟨(R (R Z1227 u8 8) u20 20),Z6514,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,(R u109 Z2317 109),Z3339,(R (R Z5359 u20 20) u84 84)⟩,⟨⟨(R u29 Z1470 29),Z6683,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2511 113),Z3619,(R (R Z5576 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1498 93),(R (R Z6824 u68 68) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2554 113),Z3708⟩,⟨⟨(R u76 Z496 76),(R (R Z5998 u68 68) u104 104),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u100 Z1852 100),Z7527,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u39 Z2803 39),(R (R Z5086 u20 20) u84 84)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R Z6404 u88 88),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z2199,(R u60 Z3066 60),Z5238⟩,⟨⟨Z1351,Z6564,Z1351,Z1351⟩,(R u45 Z2338 45),Z3464,(R (R Z5408 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z5721,Z88,Z88⟩,⟨(R u93 Z1531 93),Z7390,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2602 113),Z3760⟩,⟨⟨(R u76 Z543 76),Z6178,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1946 u6 6),(R Z7617 u64 64),(R Z1946 u6 6),(R Z1946 u6 6)⟩,Z2852,Z5129⟩,⟨⟨(R u93 Z1070 93),Z6440,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2242,(R Z3182 u64 64),Z5283⟩,⟨⟨Z1382,(R Z6604 u104 104),Z1382,Z1382⟩,(R u45 (R u39 Z2393 39) 45),Z3538,Z5452⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5803,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u93 Z1591 93),(R Z7451 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2708 113),Z3832⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R Z6262 u104 104),(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u39 Z2038 39),(R (R Z7681 u64 64) u88 88),(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R u113 Z2921 113),Z5172⟩,⟨⟨(R Z1169 u7 7),(R Z6480 u88 88),(R Z1169 u7 7),(R Z1169 u7 7)⟩,(R u45 Z2297 45),(R (R Z3313 u124 124) u127 127),(R (R Z5325 u20 20) u84 84)⟩,⟨⟨Z1412,Z6644,Z1412,Z1412⟩,Z2467,Z3586,Z5497⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5871 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1712,Z7491,Z1712,Z1712⟩,Z2764,(R (R Z5057 u20 20) u84 84)⟩,⟨⟨Z724,(R Z6354 u88 88),Z724,Z724⟩,⟨Z2157,(R Z7826 u64 64),Z2157,Z2157⟩,(R Z2995 u124 124),(R (R Z5201 u20 20) u84 84)⟩,⟨⟨(R u93 Z1286 93),Z6528,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2321 109),Z3355,(R (R Z5366 u20 20) u84 84)⟩,⟨⟨(R u29 Z1479 29),Z6694,(R u29 Z1479 29),(R u29 Z1479 29)⟩,Z2522,Z3635,(R (R Z5597 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5673,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1503 29),(R (R Z6868 u64 64) u68 68),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2558 113),Z3722⟩,⟨⟨(R u76 Z500 76),(R Z6006 u68 68),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R Z7541 u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,(R Z2835 u127 127),Z5091⟩,⟨⟨Z954,Z6414,Z954,Z954⟩,Z2212,(R (R u60 Z3075 60) u64 64),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z1356,Z6578,Z1356,Z1356⟩,(R u109 Z2358 109),Z3489,(R (R (R (R Z5417 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5734,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1536 93),(R Z7409 u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2612 113),Z3765⟩,⟨⟨(R u76 Z547 76),Z6194,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1967,(R Z7647 u88 88),Z1967,Z1967⟩,(R Z2864 u64 64),(R (R Z5137 u63 63) u127 127)⟩,⟨⟨Z1108,(R Z6454 u88 88),Z1108,Z1108⟩,(R u60 Z2254 60),Z3197,Z5296⟩,⟨⟨Z1391,(R Z6614 u104 104),Z1391,Z1391⟩,(R u109 Z2412 109),Z3545,Z5458⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z5812,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1627,(R Z7472 u80 80),Z1627,Z1627⟩,Z2731,Z3861⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6278,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u109 Z2110 109),(R Z7743 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2942,Z5179⟩,⟨⟨(R Z1196 u88 88),(R Z6488 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2303 45),Z3318,(R (R Z5338 u20 20) u84 84)⟩,⟨⟨(R u60 Z1420 60),Z6660,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R Z2485 u80 80) u104 104),Z3594,Z5526⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5966 u68 68),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z7502 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,Z2773,Z5066⟩,⟨⟨(R Z750 u7 7),Z6366,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z2177,(R Z7832 u64 64),Z2177,Z2177⟩,Z3015,(R (R Z5206 u20 20) u84 84)⟩,⟨⟨(R Z1304 u81 81),(R Z6538 u104 104),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2325 109),Z3370,(R (R (R (R Z5372 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u93 Z1486 93),Z6704,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2526 49),Z3649,(R (R Z5607 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5692 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1507 29),(R Z7203 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2578 49),Z3735⟩,⟨⟨Z510,(R Z6014 u68 68),Z510,Z510⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7545 u64 64) u104 104),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R (R Z2839 u103 103) u127 127),Z5098⟩,⟨⟨Z979,Z6422,Z979,Z979⟩,Z2229,(R u45 (R u29 Z3124 29) 45),Z5261⟩,⟨⟨Z1360,Z6586,Z1360,Z1360⟩,(R u109 Z2362 109),Z3498,Z5436⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5741,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u29 Z1556 29),(R (R Z7424 u80 80) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2616 113),Z3795⟩,⟨⟨Z564,(R Z6204 u104 104),Z564,Z564⟩,⟨(R u39 Z1982 39),(R (R Z7663 u88 88) u104 104),(R u39 Z1982 39),(R u39 Z1982 39)⟩,Z2871,Z5144⟩,⟨⟨(R u70 Z1127 70),(R (R Z6462 u88 88) u104 104),(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u76 Z2272 76),Z3208,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨Z1401,(R Z6622 u104 104),Z1401,Z1401⟩,Z2446,Z3566,Z5474⟩⟩,⟨⟨⟨(R u72 (R u70 Z288 70) 72),(R (R Z5842 u63 63) u127 127),(R u72 (R u70 Z288 70) 72),(R u72 (R u70 Z288 70) 72)⟩,⟨(R Z1631 u64 64),(R Z7480 u80 80),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2748,Z3873⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6334 u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z2133 u97 97),Z7789,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u60 Z2962 60),(R (R Z5189 u63 63) u127 127)⟩,⟨⟨Z1216,Z6500,Z1216,Z1216⟩,(R u109 Z2313 109),Z3331,(R (R Z5350 u20 20) u84 84)⟩,⟨⟨(R u76 Z1445 76),Z6678,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3615,(R (R Z5558 u63 63) u127 127)⟩⟩,⟨⟨⟨Z478,(R Z5980 u68 68),Z478,Z478⟩,⟨Z1765,(R Z7506 u88 88),Z1765,Z1765⟩,Z2781,(R (R Z5073 u20 20) u84 84)⟩,⟨⟨Z781,Z6374,Z781,Z781⟩,⟨Z2184,Z7844,Z2184,Z2184⟩,(R Z3049 u124 124),Z5213⟩,⟨⟨Z1327,Z6548,Z1327,Z1327⟩,(R u45 Z2330 45),Z3452,(R (R Z5388 u20 20) u84 84)⟩,⟨⟨(R u93 Z1490 93),(R (R Z6788 u68 68) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2530 49),Z3677,(R (R Z5624 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5648,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1495 93),(R (R Z6798 u68 68) u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2551 113),Z3688⟩,⟨⟨Z491,(R Z5992 u68 68),Z491,Z491⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7511 u64 64) u88 88),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2786,(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6394,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,Z2189,(R u60 Z3060 60),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z1347,Z6558,Z1347,Z1347⟩,(R u45 Z2335 45),Z3460,(R (R (R (R Z5402 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5707 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1528 93),(R Z7308 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2589 49),Z3756⟩,⟨⟨(R u76 Z539 76),(R Z6024 u68 68),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1930,Z7592,Z1930,Z1930⟩,Z2846,Z5125⟩,⟨⟨(R Z988 u81 81),Z6432,(R Z988 u81 81),(R Z988 u81 81)⟩,Z2238,(R Z3179 u64 64),Z5278⟩,⟨⟨Z1374,Z6596,Z1374,Z1374⟩,(R u45 Z2383 45),Z3531,Z5443⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z5796,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1581 93),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u100 Z2666 100),Z3825⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z6238,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u39 (R Z2003 u7 7) 39),(R Z7678 u88 88),(R u39 (R Z2003 u7 7) 39),(R u39 (R Z2003 u7 7) 39)⟩,(R (R Z2892 u88 88) u104 104),Z5161⟩,⟨⟨Z1149,(R Z6474 u88 88),Z1149,Z1149⟩,(R u76 Z2281 76),Z3310,(R (R Z5316 u20 20) u84 84)⟩,⟨⟨Z1409,Z6636,Z1409,Z1409⟩,(R Z2459 u64 64),Z3575,Z5492⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),(R (R Z5859 u63 63) u127 127),(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7487 u64 64) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2757,Z3878⟩,⟨⟨(R Z696 u6 6),(R (R Z6346 u64 64) u80 80),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z2152,(R Z7810 u104 104),Z2152,Z2152⟩,Z2991,(R (R Z5196 u20 20) u84 84)⟩,⟨⟨Z1254,Z6516,Z1254,Z1254⟩,(R u109 Z2318 109),Z3351,(R (R Z5361 u20 20) u84 84)⟩,⟨⟨(R u29 Z1471 29),Z6684,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2512 113),Z3620,(R (R Z5583 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5659,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1499 93),(R Z6843 u68 68),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2555 113),Z3710⟩,⟨⟨(R u76 Z497 76),(R (R Z6000 u68 68) u104 104),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u100 Z1858 100),(R Z7531 u104 104),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R Z2809 u63 63),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6408,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z2204,(R u60 Z3067 60),Z5240⟩,⟨⟨Z1352,(R Z6566 u64 64),Z1352,Z1352⟩,(R u45 Z2339 45),Z3465,(R (R (R (R Z5411 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5723,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1532 93),(R (R Z7399 u80 80) u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2603 113),Z3762⟩,⟨⟨(R u76 Z544 76),Z6182,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1948 u6 6),Z7624,(R Z1948 u6 6),(R Z1948 u6 6)⟩,Z2853,Z5131⟩,⟨⟨(R u93 Z1077 93),Z6442,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2243,Z3183,(R (R Z5284 u63 63) u127 127)⟩,⟨⟨Z1383,(R Z6608 u104 104),Z1383,Z1383⟩,(R u45 Z2395 45),Z3540,(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z5805,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1606,(R Z7459 u80 80),Z1606,Z1606⟩,(R u113 Z2713 113),Z3854⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),Z6270,(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨Z2044,(R Z7682 u88 88),Z2044,Z2044⟩,(R u113 Z2927 113),Z5174⟩,⟨⟨(R Z1172 u7 7),(R Z6482 u88 88),(R Z1172 u7 7),(R Z1172 u7 7)⟩,(R u45 Z2298 45),(R Z3314 u127 127),(R (R (R (R Z5326 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1413,Z6654,Z1413,Z1413⟩,(R Z2482 u104 104),Z3589,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5907 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1729,(R Z7493 u104 104),Z1729,Z1729⟩,Z2769,Z5058⟩,⟨⟨(R Z746 u7 7),(R Z6356 u88 88),(R Z746 u7 7),(R Z746 u7 7)⟩,⟨Z2159,Z7828,Z2159,Z2159⟩,(R Z2996 u124 124),(R (R Z5202 u20 20) u84 84)⟩,⟨⟨(R u93 Z1287 93),(R Z6530 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2322 109),Z3357,(R (R Z5367 u20 20) u84 84)⟩,⟨⟨(R u29 Z1483 29),Z6695,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2523 49),Z3639,Z5599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1504 29),(R Z6875 u68 68),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2575,Z3729⟩,⟨⟨(R u76 Z501 76),(R Z6008 u68 68),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u104 104),(R Z7542 u104 104),(R (R u100 (R Z1869 u68 68) 100) u104 104),(R (R u100 (R Z1869 u68 68) 100) u104 104)⟩,(R Z2836 u103 103),Z5093⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6416,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,Z2223,(R (R u60 Z3077 60) u64 64),Z5252⟩,⟨⟨Z1357,Z6580,Z1357,Z1357⟩,(R u109 Z2359 109),Z3491,(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5736,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1553,(R (R Z7411 u80 80) u88 88),Z1553,Z1553⟩,(R u113 Z2613 113),Z3767⟩,⟨⟨(R u76 Z548 76),Z6198,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u70 Z1969 70),(R (R Z7660 u88 88) u104 104),(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R Z2865 u64 64),Z5139⟩,⟨⟨Z1117,(R Z6456 u88 88),Z1117,Z1117⟩,(R (R Z2264 u12 12) u36 36),Z3198,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨Z1394,(R Z6616 u104 104),Z1394,Z1394⟩,(R u109 Z2421 109),Z3547,Z5460⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),(R (R Z5813 u63 63) u127 127),(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R Z1628 u64 64),(R (R Z7473 u64 64) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2734,Z3864⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6294 u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u109 Z2115 109),(R Z7753 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2946,Z5181⟩,⟨⟨Z1203,(R (R Z6490 u64 64) u88 88),Z1203,Z1203⟩,(R u45 Z2306 45),Z3319,(R (R (R (R Z5339 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u60 Z1426 60),Z6662,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2486 u80 80) u104 104),Z3595,(R (R Z5531 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R (R Z5970 u68 68) u80 80),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u100 Z1749 100),(R Z7503 u88 88),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2774,Z5067⟩,⟨⟨(R u71 Z767 71),Z6368,(R u71 Z767 71),(R u71 Z767 71)⟩,⟨Z2181,Z7833,Z2181,Z2181⟩,(R (R Z3046 u124 124) u127 127),(R (R (R (R Z5207 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1307,(R Z6540 u104 104),Z1307,Z1307⟩,(R u109 Z2326 109),Z3413,(R (R Z5383 u20 20) u84 84)⟩,⟨⟨(R u93 Z1487 93),(R Z6705 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2527 49),Z3651,Z5618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1508 29),(R Z7207 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2579 49),Z3737⟩,⟨⟨Z512,(R Z6016 u68 68),Z512,Z512⟩,⟨(R u109 Z1905 109),(R Z7551 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2840,Z5100⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6424,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z2232,(R u45 (R u29 Z3125 29) 45),Z5262⟩,⟨⟨Z1362,Z6588,Z1362,Z1362⟩,(R u109 Z2363 109),Z3500,Z5437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5742 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u29 Z1564 29),(R (R (R Z7426 u80 80) u88 88) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2617 113),Z3799⟩,⟨⟨(R u76 Z594 76),Z6210,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u39 Z1983 39),(R (R Z7665 u88 88) u104 104),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2877,Z5146⟩,⟨⟨(R u70 Z1131 70),(R (R Z6464 u88 88) u104 104),(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u100 Z2273 100),Z3209,Z5308⟩,⟨⟨Z1404,(R Z6624 u104 104),Z1404,Z1404⟩,Z2450,Z3569,Z5475⟩⟩,⟨⟨⟨(R u72 (R u70 Z289 70) 72),(R (R Z5849 u63 63) u127 127),(R u72 (R u70 Z289 70) 72),(R u72 (R u70 Z289 70) 72)⟩,⟨(R Z1632 u64 64),(R Z7481 u80 80),(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2749,Z3874⟩,⟨⟨Z671,(R Z6341 u80 80),Z671,Z671⟩,⟨Z2136,(R Z7800 u104 104),Z2136,Z2136⟩,Z2965,(R (R Z5192 u63 63) u127 127)⟩,⟨⟨(R (R Z1222 u8 8) u20 20),(R Z6504 u104 104),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,(R u109 Z2314 109),Z3333,(R (R (R (R Z5351 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z1451 76),Z6680,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2506 113),Z3616,Z5566⟩⟩,⟨⟨⟨(R Z483 u12 12),(R (R Z5982 u68 68) u88 88),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7507 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2782,(R (R Z5075 u20 20) u84 84)⟩,⟨⟨Z787,Z6378,Z787,Z787⟩,⟨Z2185,Z7846,Z2185,Z2185⟩,(R (R Z3050 u124 124) u127 127),Z5215⟩,⟨⟨Z1330,Z6550,Z1330,Z1330⟩,(R u45 Z2331 45),Z3454,(R (R (R (R Z5389 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u93 Z1491 93),(R (R Z6790 u68 68) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2531 49),Z3679,Z5632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5649 u63 63) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1496 93),(R Z6801 u68 68),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2552 113),Z3691⟩,⟨⟨Z492,(R Z5994 u68 68),Z492,Z492⟩,⟨(R u100 Z1846 100),(R Z7514 u104 104),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2787,(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R Z6398 u64 64),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z2197,(R u60 Z3061 60),Z5233⟩,⟨⟨Z1348,Z6560,Z1348,Z1348⟩,(R u45 Z2336 45),Z3462,(R (R Z5404 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1529 93),(R Z7312 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2590 49),Z3758⟩,⟨⟨(R u76 Z541 76),(R (R Z6026 u64 64) u68 68),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1935,(R Z7607 u104 104),Z1935,Z1935⟩,Z2847,(R (R Z5126 u63 63) u127 127)⟩,⟨⟨(R u29 Z1044 29),Z6434,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2239,(R Z3180 u64 64),Z5279⟩,⟨⟨Z1376,(R Z6598 u64 64),Z1376,Z1376⟩,(R u45 (R u39 Z2384 39) 45),Z3533,Z5447⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z5800,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u93 Z1582 93),(R Z7442 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2676 u84 84) u124 124),Z3829⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R Z6246 u88 88),(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u39 Z2032 39),(R Z7679 u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2893,Z5163⟩,⟨⟨Z1153,(R Z6476 u88 88),Z1153,Z1153⟩,(R u100 (R u76 Z2283 76) 100),(R (R Z3311 u124 124) u127 127),(R (R Z5318 u20 20) u84 84)⟩,⟨⟨Z1410,Z6638,Z1410,Z1410⟩,(R Z2460 u64 64),Z3578,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z5862 u63 63) u127 127),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7488 u64 64) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2762,Z3879⟩,⟨⟨(R u70 Z714 70),(R (R Z6348 u64 64) u80 80),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z2155,(R Z7813 u104 104),Z2155,Z2155⟩,(R Z2993 u124 124),(R (R Z5197 u20 20) u84 84)⟩,⟨⟨(R u29 Z1255 29),Z6518,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2319 109),Z3352,(R (R (R (R Z5362 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u29 Z1473 29),Z6690,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2515 113),Z3632,(R (R Z5586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z5661,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u29 Z1501 29),(R (R Z6858 u68 68) u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2556 113),Z3715⟩,⟨⟨(R u76 Z498 76),(R Z6002 u68 68),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z7539 u104 104),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,Z2820,Z5089⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6410,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z2205,(R u60 Z3068 60),Z5241⟩,⟨⟨Z1353,(R Z6570 u104 104),Z1353,Z1353⟩,(R u109 Z2356 109),Z3467,(R (R Z5413 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5724 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1533 93),(R (R Z7403 u80 80) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2604 113),Z3763⟩,⟨⟨(R u76 Z545 76),(R Z6186 u88 88),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1949 u6 6),Z7625,(R Z1949 u6 6),(R Z1949 u6 6)⟩,Z2856,Z5132⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6444,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,(R u60 Z2245 60),Z3195,Z5292⟩,⟨⟨Z1388,(R Z6610 u104 104),Z1388,Z1388⟩,(R u45 (R u39 Z2397 39) 45),Z3542,Z5455⟩⟩,⟨⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R Z5806 u63 63) u127 127),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1620,(R (R Z7465 u80 80) u104 104),Z1620,Z1620⟩,(R u113 Z2714 113),Z3858⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),Z6272,(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z7683 u88 88),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,(R u113 Z2933 113),Z5176⟩,⟨⟨(R u71 Z1186 71),(R Z6484 u88 88),(R u71 Z1186 71),(R u71 Z1186 71)⟩,(R u45 Z2299 45),(R (R Z3315 u124 124) u127 127),(R (R Z5328 u20 20) u84 84)⟩,⟨⟨Z1414,Z6656,Z1414,Z1414⟩,(R (R Z2483 u80 80) u104 104),Z3591,(R (R Z5505 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5939,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1734 u33 33) u36 36),Z7496,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,Z2771,Z5062⟩,⟨⟨Z747,Z6358,Z747,Z747⟩,⟨Z2164,(R Z7829 u64 64),Z2164,Z2164⟩,(R Z2998 u124 124),(R (R Z5203 u20 20) u84 84)⟩,⟨⟨(R u93 Z1292 93),Z6534,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2323 109),Z3359,(R (R Z5368 u20 20) u84 84)⟩,⟨⟨(R u93 Z1484 93),Z6696,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2524 49),Z3641,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5679 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1505 29),(R Z6876 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2576 49),Z3732⟩,⟨⟨Z502,(R Z6010 u68 68),Z502,Z502⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u104 104),(R Z7543 u104 104),(R (R u100 (R Z1870 u68 68) 100) u104 104),(R (R u100 (R Z1870 u68 68) 100) u104 104)⟩,(R (R Z2837 u103 103) u127 127),Z5095⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R Z6418 u104 104),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z2224,(R (R u60 Z3078 60) u64 64),(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z1358,Z6582,Z1358,Z1358⟩,(R u109 Z2360 109),Z3495,Z5431⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5737 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1554 29),(R Z7418 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2614 113),Z3793⟩,⟨⟨Z554,Z6200,Z554,Z554⟩,⟨(R Z1971 u104 104),(R (R Z7661 u88 88) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2867,Z5141⟩,⟨⟨(R Z1119 u6 6),(R Z6458 u88 88),(R Z1119 u6 6),(R Z1119 u6 6)⟩,Z2269,Z3206,Z5299⟩,⟨⟨Z1395,(R Z6619 u104 104),Z1395,Z1395⟩,(R (R Z2433 u103 103) u127 127),Z3550,Z5462⟩⟩,⟨⟨⟨(R u72 (R u70 Z286 70) 72),(R (R Z5816 u63 63) u127 127),(R u72 (R u70 Z286 70) 72),(R u72 (R u70 Z286 70) 72)⟩,⟨(R Z1629 u64 64),(R Z7477 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2742,Z3866⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6298 u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u109 Z2116 109),Z7759,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z2958 60),(R (R Z5182 u63 63) u127 127)⟩,⟨⟨Z1205,Z6494,Z1205,Z1205⟩,(R u45 Z2307 45),Z3320,(R (R Z5340 u20 20) u84 84)⟩,⟨⟨(R (R Z1434 u12 12) u20 20),Z6674,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,(R (R Z2487 u80 80) u104 104),Z3613,(R (R Z5541 u63 63) u127 127)⟩⟩,⟨⟨⟨Z455,(R Z5974 u68 68),Z455,Z455⟩,⟨(R u100 Z1753 100),(R (R Z7504 u88 88) u104 104),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2775,Z5071⟩,⟨⟨(R Z773 u80 80),(R Z6370 u104 104),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2182,Z7835,Z2182,Z2182⟩,(R (R Z3047 u124 124) u127 127),Z5210⟩,⟨⟨Z1321,Z6542,Z1321,Z1321⟩,(R u109 Z2328 109),Z3422,(R (R Z5384 u20 20) u84 84)⟩,⟨⟨(R u93 Z1488 93),(R Z6759 u68 68),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2528 49),Z3672,Z5621⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5697 u63 63) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u29 Z1509 29),(R (R Z7230 u88 88) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2586 49),Z3738⟩,⟨⟨Z528,(R Z6018 u68 68),Z528,Z528⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z7557,(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,Z2841,(R (R Z5101 u63 63) u127 127)⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6426,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z2235,(R u109 (R u93 Z3141 93) 109),Z5264⟩,⟨⟨Z1363,Z6590,Z1363,Z1363⟩,(R u109 Z2364 109),Z3505,Z5439⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5748,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1565 29),(R (R Z7429 u80 80) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2628,Z3800⟩,⟨⟨(R u76 Z595 76),Z6214,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u39 Z1998 39),(R Z7673 u88 88),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R (R Z2889 u88 88) u104 104),(R (R Z5147 u63 63) u127 127)⟩,⟨⟨(R u70 Z1140 70),(R Z6466 u88 88),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u76 Z2275 76),Z3304,(R (R Z5309 u63 63) u127 127)⟩,⟨⟨Z1406,(R (R Z6628 u64 64) u104 104),Z1406,Z1406⟩,Z2453,Z3570,Z5479⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),(R (R Z5852 u63 63) u127 127),(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7482 u64 64) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2750,Z3875⟩,⟨⟨(R Z692 u6 6),(R Z6342 u80 80),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z2146,(R Z7803 u104 104),Z2146,Z2146⟩,Z2978,(R (R Z5193 u20 20) u84 84)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z6506,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,(R u109 Z2315 109),Z3335,(R (R Z5356 u20 20) u84 84)⟩,⟨⟨(R (R Z1461 u84 84) u124 124),Z6681,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u113 Z2507 113),Z3617,(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z486 76),(R (R Z5984 u68 68) u88 88),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u100 Z1799 100),(R Z7508 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2783,(R (R Z5076 u20 20) u84 84)⟩,⟨⟨Z793,Z6382,Z793,Z793⟩,⟨Z2186,(R Z7847 u64 64),Z2186,Z2186⟩,(R u60 Z3054 60),Z5216⟩,⟨⟨Z1337,Z6552,Z1337,Z1337⟩,(R u45 Z2332 45),Z3455,(R (R Z5397 u20 20) u84 84)⟩,⟨⟨(R u93 Z1492 93),(R (R Z6791 u68 68) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2532 49),Z3680,(R (R Z5637 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5652 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1497 93),(R (R (R Z6821 u68 68) u88 88) u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2553 113),Z3707⟩,⟨⟨Z495,(R Z5996 u68 68),Z495,Z495⟩,⟨(R u100 Z1847 100),(R Z7523 u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u39 Z2797 39),(R (R Z5084 u20 20) u84 84)⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R Z6402 u88 88),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z2198,(R u60 Z3062 60),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z1349,Z6562,Z1349,Z1349⟩,(R u45 Z2337 45),Z3463,(R (R (R (R Z5407 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1530 93),(R Z7382 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2591 49),Z3759⟩,⟨⟨(R u76 Z542 76),(R Z6174 u80 80),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1936,Z7615,Z1936,Z1936⟩,Z2850,Z5127⟩,⟨⟨(R u29 Z1056 29),Z6438,(R u29 Z1056 29),(R u29 Z1056 29)⟩,Z2240,(R Z3181 u64 64),Z5281⟩,⟨⟨Z1380,(R Z6600 u64 64),Z1380,Z1380⟩,(R u45 Z2386 45),Z3534,Z5448⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R Z5801 u63 63) u127 127),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u93 Z1590 93),(R Z7450 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2682 49),Z3830⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z6260,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u39 Z2033 39),(R Z7680 u88 88),(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R u49 Z2895 49),(R (R Z5164 u63 63) u127 127)⟩,⟨⟨Z1155,(R Z6478 u88 88),Z1155,Z1155⟩,(R u100 (R u76 Z2286 76) 100),(R (R Z3312 u124 124) u127 127),(R (R Z5323 u20 20) u84 84)⟩,⟨⟨Z1411,Z6640,Z1411,Z1411⟩,(R Z2461 u64 64),Z3579,Z5495⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5868 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7489 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2763,Z3881⟩,⟨⟨(R Z720 u80 80),Z6350,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z2156,Z7825,Z2156,Z2156⟩,(R Z2994 u124 124),(R (R Z5199 u20 20) u84 84)⟩,⟨⟨(R u93 Z1281 93),Z6520,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2320 109),Z3353,(R (R Z5364 u20 20) u84 84)⟩,⟨⟨(R u29 Z1474 29),Z6692,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3633,Z5592⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5662 u63 63) u127 127),Z35,Z35⟩,⟨(R u29 Z1502 29),(R Z6864 u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2557 113),Z3719⟩,⟨⟨(R u76 Z499 76),(R Z6004 u68 68),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),(R Z7540 u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,(R (R Z2834 u103 103) u127 127),Z5090⟩,⟨⟨(R Z934 u81 81),Z6412,(R Z934 u81 81),(R Z934 u81 81)⟩,Z2209,(R u60 Z3072 60),Z5245⟩,⟨⟨Z1354,(R Z6572 u104 104),Z1354,Z1354⟩,(R u109 Z2357 109),Z3471,(R (R (R (R Z5414 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5732,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1535 93),(R Z7408 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2605 113),Z3764⟩,⟨⟨(R u76 Z546 76),Z6190,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u70 Z1960 70),(R (R Z7644 u88 88) u104 104),(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z2859,Z5136⟩,⟨⟨Z1095,(R Z6452 u88 88),Z1095,Z1095⟩,(R u60 Z2248 60),Z3196,Z5294⟩,⟨⟨Z1389,(R Z6612 u104 104),Z1389,Z1389⟩,(R u109 Z2409 109),Z3543,Z5457⟩⟩,⟨⟨⟨(R (R Z218 u6 6) u7 7),(R (R Z5810 u63 63) u127 127),(R (R Z218 u6 6) u7 7),(R (R Z218 u6 6) u7 7)⟩,⟨Z1623,(R (R Z7466 u80 80) u104 104),Z1623,Z1623⟩,(R u113 Z2726 113),Z3860⟩,⟨⟨Z618,Z6274,Z618,Z618⟩,⟨(R u45 Z2084 45),Z7725,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2939 113),(R (R Z5177 u63 63) u127 127)⟩,⟨⟨(R u71 Z1193 71),(R Z6486 u88 88),(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R u45 Z2300 45),(R Z3316 u124 124),(R (R Z5336 u20 20) u84 84)⟩,⟨⟨(R u60 Z1417 60),Z6658,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R Z2484 u80 80),Z3593,(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5962 u68 68),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z7501 u88 88),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,Z2772,Z5064⟩,⟨⟨(R Z748 u7 7),Z6362,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z2176,(R Z7831 u64 64),Z2176,Z2176⟩,(R u60 Z3009 60),(R (R Z5204 u20 20) u84 84)⟩,⟨⟨(R u93 Z1299 93),Z6536,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2324 109),Z3368,(R (R Z5371 u20 20) u84 84)⟩,⟨⟨(R u93 Z1485 93),(R Z6698 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2525 49),Z3642,Z5606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5687,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1506 29),(R Z7200 u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2577 49),Z3733⟩,⟨⟨Z503,(R Z6012 u68 68),Z503,Z503⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7544 u104 104),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2838 u103 103) u127 127),Z5096⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R Z6420 u104 104),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z2225,(R u45 (R u29 Z3115 29) 45),Z5259⟩,⟨⟨Z1359,Z6584,Z1359,Z1359⟩,(R u109 Z2361 109),Z3496,Z5434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5739,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u29 Z1555 29),(R Z7421 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2615 113),Z3794⟩,⟨⟨Z557,(R Z6202 u104 104),Z557,Z557⟩,⟨(R u39 Z1978 39),(R (R Z7662 u88 88) u104 104),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2868,Z5142⟩,⟨⟨(R Z1120 u6 6),(R Z6460 u88 88),(R Z1120 u6 6),(R Z1120 u6 6)⟩,(R u100 Z2270 100),Z3207,Z5301⟩,⟨⟨Z1396,(R Z6620 u104 104),Z1396,Z1396⟩,Z2435,Z3564,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z5841,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R Z1630 u64 64),(R Z7479 u80 80),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2744,Z3868⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6323 u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u109 Z2122 109),Z7761,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z2959 60),Z5188⟩,⟨⟨Z1210,Z6496,Z1210,Z1210⟩,(R u45 Z2312 45),Z3328,(R (R Z5341 u20 20) u84 84)⟩,⟨⟨(R u76 Z1442 76),Z6676,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u49 Z2490 49),Z3614,Z5553⟩⟩,⟨⟨⟨Z459,(R Z5978 u68 68),Z459,Z459⟩,⟨(R Z1763 u97 97),(R Z7505 u88 88),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2780,(R (R Z5072 u63 63) u127 127)⟩,⟨⟨Z780,(R Z6372 u104 104),Z780,Z780⟩,⟨Z2183,Z7843,Z2183,Z2183⟩,(R (R Z3048 u124 124) u127 127),Z5211⟩,⟨⟨Z1322,Z6546,Z1322,Z1322⟩,Z2329,Z3451,(R (R Z5386 u20 20) u84 84)⟩,⟨⟨(R u93 Z1489 93),(R (R (R Z6781 u68 68) u80 80) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2529 49),Z3675,Z5623⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5703,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u29 Z1510 29),Z7285,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2587 49),Z3739⟩,⟨⟨Z531,(R Z6020 u68 68),Z531,Z531⟩,⟨Z1924,Z7559,Z1924,Z1924⟩,Z2843,(R (R Z5114 u63 63) u127 127)⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6428,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z2236,(R u109 (R u93 Z3150 93) 109),Z5266⟩,⟨⟨Z1368,Z6592,Z1368,Z1368⟩,(R u109 Z2365 109),Z3506,Z5441⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5749 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1567 29),(R (R Z7431 u80 80) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2651 u20 20) u36 36),Z3813⟩,⟨⟨(R u76 Z601 76),Z6216,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u39 (R Z1999 u7 7) 39),(R Z7674 u88 88),(R u39 (R Z1999 u7 7) 39),(R u39 (R Z1999 u7 7) 39)⟩,(R (R Z2890 u88 88) u104 104),Z5158⟩,⟨⟨(R Z1143 u88 88),(R Z6470 u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u100 (R u76 Z2277 76) 100),Z3305,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨Z1407,Z6630,Z1407,Z1407⟩,(R Z2456 u64 64),Z3572,(R (R Z5480 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u72 (R u71 Z331 71) 72),(R (R Z5856 u63 63) u127 127),(R u72 (R u71 Z331 71) 72),(R u72 (R u71 Z331 71) 72)⟩,⟨(R Z1654 u88 88),(R Z7484 u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2753,Z3876⟩,⟨⟨Z694,(R Z6343 u80 80),Z694,Z694⟩,⟨Z2150,(R Z7804 u104 104),Z2150,Z2150⟩,Z2982,(R (R Z5194 u20 20) u84 84)⟩,⟨⟨(R (R Z1226 u8 8) u20 20),Z6510,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,(R u109 Z2316 109),Z3337,(R (R Z5357 u20 20) u84 84)⟩,⟨⟨(R u29 Z1468 29),Z6682,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2508 113),Z3618,Z5575⟩⟩,⟨⟨⟨(R u76 Z488 76),(R Z5988 u68 68),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u100 Z1800 100),(R Z7509 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2784,(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R (R Z802 u8 8) u12 12),Z6386,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨Z2187,(R Z7848 u64 64),Z2187,Z2187⟩,(R u60 Z3055 60),Z5218⟩,⟨⟨Z1342,Z6554,Z1342,Z1342⟩,(R u45 Z2333 45),Z3456,(R (R Z5399 u20 20) u84 84)⟩,⟨⟨(R u93 Z1493 93),(R (R Z6794 u68 68) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2549 113),Z3684,Z5641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20310 ok20310)
