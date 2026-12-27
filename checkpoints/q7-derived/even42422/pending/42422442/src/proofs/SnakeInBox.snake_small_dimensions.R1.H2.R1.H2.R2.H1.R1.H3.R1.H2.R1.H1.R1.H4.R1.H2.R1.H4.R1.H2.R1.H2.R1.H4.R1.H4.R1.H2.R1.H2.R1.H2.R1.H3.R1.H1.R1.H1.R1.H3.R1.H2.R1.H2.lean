import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36124 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3211559) (lf 9076734940747651481668) (lf 548883)) (node (lf 3825606695) (lf 10201137176) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115941660810297348) (lf 936833943771676680) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 738665114269679624) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 8264916051025648255006) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 1130517865612050452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722662989) (lf 6789194529629104635916) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 86321931657363) (lf 918817891968114712) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 112161729380396) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 1130531060959739942) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279995991730552880) (lf 14496858148) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 828746454143238280) (lf 116553870278723) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 1080969471201968192) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 1130538760359821392) (lf 6510321749) (lf 6510321749)) (node (lf 135256306679992) (lf 16375611508) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 1071975472529522768) (lf 7158066364012550996100)) (node (lf 10920724719606016802824) (lf 6420178592157042720796) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 98531217821732469624815622) (lf 747682759690207244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 972878683709046792) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 3228009) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 8855301933377975222302) (lf 3288719405) (lf 3288719405)) (node (lf 1071971074081079438) (lf 11141341222) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1080994218402152620) (lf 82473304375316) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6641530511650192507012) (lf 13087506460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16577405095) (lf 7896071250339426730030) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415303) (lf 1044931880975925296) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367650955440) (lf 14496956464) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10478164998020038606860) (lf 14228414548) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864795044384964764) (lf 13690830920) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338079) (lf 1130537662727225452) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443547838) (lf 1062968270321975332) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 95667980976156) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101532530700077023240) (lf 1130533258238197772) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449927751) (lf 8560226073697495678984) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745353871) (lf 3178869) (lf 11745353871) (lf 11745353871)) (node (lf 532529) (lf 139648580960286) (lf 532529) (lf 532529)) (node (lf 16174948557) (lf 2056408) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 7674674278363839266836) (lf 16175194343) (lf 16175194343))) (node (node (lf 118207768879251) (lf 810742501865848876) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 123156980039726) (lf 12416622745) (lf 12416622745)) (node (lf 15101272279) (lf 1130531062167699512) (lf 15101272279) (lf 15101272279)) (node (lf 16443662517) (lf 127556503011396) (lf 16443662517) (lf 16443662517))) (node (node (lf 8191210140077751713934) (lf 17047249022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 123158993305676) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450695248) (lf 7305577260705321746440) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3391749) (lf 7674728336952530599984) (lf 3391749) (lf 3391749)))) (node (node (node (lf 11208417415) (lf 3195219) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 112160655638556) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1044920335231418382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 972858892767887372) (lf 1908841) (lf 1908841))) (node (node (lf 1225023082331209736) (lf 3383707) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 16308936883) (lf 9371756731943835041836) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879316) (lf 891802896575283236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856946225) (lf 7305739397988488773654) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13745439023113) (lf 11677491246) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007679) (lf 1144013269854912564) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 1130538759554515012) (lf 1827037) (lf 1827037)) (node (lf 17114783959) (lf 13959692368) (lf 17114783959) (lf 17114783959))) (node (node (lf 125906229436549) (lf 9371720692151699734552) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115490054320) (lf 1130481580922486792) (lf 106115490054320) (lf 106115490054320)) (node (lf 827459) (lf 107761266884616) (lf 827459) (lf 827459)) (node (lf 3490073) (lf 972886383511781432) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1098997069488488516) (lf 1204357)) (node (lf 7046897703) (lf 8855355973274968883224) (lf 7046897703) (lf 7046897703)) (node (lf 125908377182341) (lf 1044920334828765192) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 972868788104249352) (lf 1990819) (lf 1990819))) (node (node (lf 1946263563) (lf 3473761) (lf 1946263563) (lf 1946263563)) (node (lf 105015240155279) (lf 7084333437505344225310) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730827) (lf 1107970730417373204) (lf 16040730827) (lf 16040730827)) (node (lf 110016382146554406048989228) (lf 972885281047347212) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108525670547) (lf 13087473688) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702859460757) (lf 9371900847131911159852) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834291348) (lf 1130534359494672422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107185) (lf 134151425392676) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972878684850667656) (lf 589891) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575925) (lf 112163071557696) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 138004682965102) (lf 6241820701) (lf 6241820701)) (node (lf 134155989614776) (lf 972868789983297572) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 127557845385320) (lf 1409392645)) (node (lf 1400875) (lf 9371657643955939688476) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 828747552983023628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 828737106817253384) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707914) (lf 3244397) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362477615) (lf 1080950779504295966) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 16845766704) (lf 1712209) (lf 1712209)) (node (lf 1080994217999302828) (lf 90169885884436) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7822230220957683957892) (lf 864780749256523806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855785096216887446) (lf 9371810776238875213870) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 118211661586583) (lf 1071953478740197424) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 11812208688) (lf 16577896691) (lf 16577896691))) (node (node (lf 846763051944411276) (lf 14362632278) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523358271) (lf 14362001480) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 138005084897396) (lf 15101321431) (lf 15101321431)) (node (lf 70927023743041) (lf 8560081975002093977638) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1543626759) (lf 3375433) (lf 1543626759) (lf 1543626759)) (node (lf 90673421184014633310388236) (lf 98966515908636) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679563) (lf 1130485979371716622) (lf 1679563) (lf 1679563)) (node (lf 6912794663) (lf 1044953869933412360) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435940877) (lf 3309941) (lf 5435940877) (lf 5435940877)) (node (lf 106114751783085) (lf 7895990184446622285868) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 16846258284) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 972891878654083092) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268893319) (lf 918828892922937388) (lf 10268893319) (lf 10268893319)) (node (lf 1515673) (lf 139649654702126) (lf 1515673) (lf 1515673)) (node (lf 123709622493337) (lf 1130512371275055172) (lf 123709622493337) (lf 123709622493337)) (node (lf 134705544077493) (lf 13154385988) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 417827) (lf 85772107743256) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241712) (lf 117661971955796) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1585337444088922192) (lf 8781316786604770230280) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3547567) (lf 972891880533131312) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 116558702215196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 1130534357884059662) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161865) (lf 91268860657676) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161191059) (lf 3277185) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 8855301941074556616748) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 1062939682415673380) (lf 134704738771155) (lf 134704738771155)) (node (lf 70926084202577) (lf 8560172038198548529174) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1261021641035644936) (lf 954862087988478004) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548467) (lf 112162266251316) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 1130531063107223622) (lf 1810587) (lf 1810587)) (node (lf 2023639) (lf 16376332404) (lf 2023639) (lf 2023639))) (node (node (lf 1026919682161262724) (lf 95667712540696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 738675560167014408) (lf 680003) (lf 680003)) (node (lf 876611) (lf 127552476479496) (lf 876611) (lf 876611)) (node (lf 3473693) (lf 8707800052675719594040) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 8707800060372300988486) (lf 1204359)) (node (lf 7046832165) (lf 9371900836136794882072) (lf 7046832165) (lf 7046832165)) (node (lf 1026937276495052932) (lf 1130537656016338952) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 7231916385199915925512) (lf 7852597349) (lf 7852597349))) (node (node (lf 5167751181) (lf 3162467) (lf 5167751181) (lf 5167751181)) (node (lf 131404458745999) (lf 9371729702649489375262) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027382927) (lf 1130504671606538262) (lf 14027382927) (lf 14027382927)) (node (lf 132507057873101) (lf 90169483231246) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108525703317) (lf 864780749122306076) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 123156845821996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 828759098861748272) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507057856721) (lf 101166210285606) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1286299) (lf 963882476215304259) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 117660629778496) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 16846094464) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 972874287541518372) (lf 2056427) (lf 2056427)))) (node (node (node (lf 78582687194285503361908741) (lf 3506497) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11611234443) (lf 774704902646890524) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 1130512367516958732) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080497671) (lf 3162479) (lf 2080497671) (lf 2080497671)) (node (lf 62126769446959) (lf 8265060166213724373022) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 13154607172) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 108861583835156) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 17044108140551) (lf 918841536971112478) (lf 17044108140551) (lf 17044108140551)) (node (lf 1107989974287171734) (lf 8855355985369596788782) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8191327264458147414166) (lf 138000521494576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 14497022008) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 15033172035) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581247) (lf 1144046255204073544) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 6051162634893771505672) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 972891879862042662) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292621) (lf 8855301932278463594524) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 1130494775464869902) (lf 1663115) (lf 1663115)) (node (lf 15638257831) (lf 118756383653896) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288440841) (lf 3228023) (lf 3288440841) (lf 3288440841)) (node (lf 105564995961004) (lf 9371729710346070769708) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 16846340214) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 101165136543766) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171532435) (lf 11544059948) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526425) (lf 8265006135112823734324) (lf 12953526425) (lf 12953526425)) (node (lf 778333) (lf 138003206406212) (lf 778333) (lf 778333)) (node (lf 69826975162455) (lf 129755660517446) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1466531) (lf 86871619387416) (lf 1466531) (lf 1466531)) (node (lf 11806492703664571351088) (lf 123159664394326) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1013431976714764496) (lf 7305586267904576503816) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457297) (lf 118759068008496) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4899151881) (lf 3473751) (lf 4899151881) (lf 4899151881)) (node (lf 26941189316623) (lf 131951865233436) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 747682760227078164) (lf 121510062301325) (lf 121510062301325)) (node (lf 131957033582820) (lf 108861046964236) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1220629) (lf 774708756306296856) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 954857684640268332) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007239381) (lf 1130504672680280102) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722695729) (lf 972891878788300822) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84122774184073) (lf 954868679756480547) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 9371900851529957670964) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 1130538759688732742) (lf 1826971) (lf 1826971)) (node (lf 16577798361) (lf 130857453863016) (lf 16577798361) (lf 16577798361))) (node (node (lf 11745419399) (lf 98966247473176) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 792718755695558664) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 135249057988616) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 1044936277210497080) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3408175) (lf 1071975471858434118) (lf 1335435)) (node (lf 3825606665) (lf 131951596797976) (lf 3825606665) (lf 3825606665)) (node (lf 47833655336967) (lf 698139315498287116) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564549) (lf 8560081958509419560968) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3309923) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 98966650126366) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966907023) (lf 1130534358420930582) (lf 14966907023) (lf 14966907023)) (node (lf 132507057823917) (lf 9530507278) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626117) (lf 954870333855924252) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416606375) (lf 139649520484396) (lf 12416606375) (lf 12416606375)) (node (lf 135804250415315) (lf 1130512369932877872) (lf 135804250415315) (lf 135804250415315)) (node (lf 1085498367919587536) (lf 135251071254566) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1286173) (lf 13690830915) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 131954281152576) (lf 12953559197) (lf 12953559197)) (node (lf 1008927826794610844) (lf 1130537662458789992) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 115457138711704186097745982) (lf 972878685588095012) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 7084333436405832597532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 138003205947404) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 972886380290555912) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222795) (lf 3309935) (lf 11745222795) (lf 11745222795)) (node (lf 7583703085) (lf 117658348077086) (lf 7583703085) (lf 7583703085)) (node (lf 6510223433) (lf 13959913552) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735787) (lf 129752305074196) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10256777027746147745798) (lf 13087522846) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35737953542169) (lf 116559910174766) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 936849887965347896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1675403390463148084) (lf 12349079608) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 855771350710796430) (lf 16107724912) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564847) (lf 116561923440716) (lf 1564847) (lf 1564847)) (node (lf 1826975) (lf 78074452492296) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 8707908129171172032550) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 954848888547246108) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 1130511268139532302) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 1062924287440945160) (lf 16577781959) (lf 16577781959))) (node (node (lf 1225005487863463944) (lf 3187075) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 131954281685164) (lf 7822230229749414133804) (lf 131954281685164) (lf 131954281685164)) (node (lf 1744981) (lf 792723704772952100) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 127553416003606) (lf 1974385) (lf 1974385))) (node (node (lf 14429708439) (lf 864786796906020910) (lf 14429708439) (lf 14429708439)) (node (lf 1007677) (lf 963869282075738164) (lf 1007677) (lf 1007677)) (node (lf 761883) (lf 1130533261996294212) (lf 761883) (lf 761883)) (node (lf 17114783987) (lf 14497218640) (lf 17114783987) (lf 17114783987))) (node (node (lf 88255274414894044026257412) (lf 7527046284777389129752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 139653010145376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958062288) (lf 90169080578056) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326229) (lf 972885284000137272) (lf 3326229) (lf 3326229)))) (node (node (node (lf 83572078723204) (lf 3440987) (lf 83572078723204) (lf 83572078723204)) (node (lf 91276186993368266130636814) (lf 7084324430306089467934) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886822541) (lf 882790749048438804) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 129751768203276) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 89620398800920) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 7822338316140471222316) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 936839992360697894) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926084153393) (lf 96768029491236) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 119309428007063) (lf 12885450816) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 9372026952319524274228) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1062963871671484496) (lf 2056395) (lf 2056395)) (node (lf 16443580601) (lf 15838740588) (lf 16443580601) (lf 16443580601))) (node (node (lf 3288653861) (lf 9371810764144247308312) (lf 3288653861) (lf 3288653861)) (node (lf 55531042086981) (lf 882790748243132424) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 6789140484234552836104) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 9076689904751377694788) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 1044953873959944260) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 1143997876692123672) (lf 3288653833) (lf 3288653833)) (node (lf 97926681115943859833552900) (lf 1130517864806744072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 6494001586253917896712) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155303) (lf 8855211861385427648542) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 138003206012948) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 972874285930905612) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190675) (lf 963853888912908312) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 8265096202707324796972) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 1062940781927301158) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225898279994892218925104) (lf 127554355527716) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 972861642219094152) (lf 116561319460936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056347) (lf 12885491776) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 138002668978256) (lf 6510321741) (lf 6510321741)) (node (lf 135256306548920) (lf 16509829238) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1089541) (lf 3473723) (lf 118761215492176) (lf 1089541)) (node (lf 10920940892388130586632) (lf 711654507863588892) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 12027736550504384708614) (lf 1130494775330652172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907278172292) (lf 3309929) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622125) (lf 105563719991326) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978771065159822) (lf 16845684774) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8855504637150434525356) (lf 7305586274501646270484) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822122132367603810436) (lf 1144000075715338268) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16577405079) (lf 8265006131814288850990) (lf 16577405079) (lf 16577405079)) (node (lf 119311441649815) (lf 1130531061630828592) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085497268139327664) (lf 127555160834096) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 85837127663780156267462668) (lf 14227767363) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 1144026463994478664) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 138004548026476) (lf 8523604055) (lf 8523604055)) (node (lf 1148555359906676926) (lf 118758262702116) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 810733699665920028) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 1130534357749841932) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 8707800026287440527368) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206178758790) (lf 3195253) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583834161) (lf 7084333445201925619756) (lf 7583834161) (lf 7583834161)) (node (lf 16175079633) (lf 15570526312) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 972878684514353172) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87421443301511) (lf 864785697394393132) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515701) (lf 9371954891426951331886) (lf 1515701) (lf 1515701)) (node (lf 123709622509721) (lf 1130533261190987832) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443547861) (lf 129755526299716) (lf 16443547861) (lf 16443547861))) (node (node (lf 303139) (lf 6420169582758764707864) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 9371954907919625748556) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 7674512142180183867400) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3449251) (lf 8560172052492199690288) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 13355901063) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 9371864809538799108124) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 1130531059349127182) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047274569) (lf 82472767504396) (lf 7047274569) (lf 7047274569))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 7527136367765052981292) (lf 1466515) (lf 1466515)) (node (lf 12544308434414017740820) (lf 1130512369127571492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 70926084202601) (lf 7674674279463350894614) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 31337759301653) (lf 13087653934) (lf 31337759301653) (lf 31337759301653)) (node (lf 417835) (lf 7822338320538517733428) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 138001863671876) (lf 1810643) (lf 1810643)) (node (lf 2089207) (lf 15571026024) (lf 2089207) (lf 2089207))) (node (node (lf 810742502000967812) (lf 7084333434206809341976) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 1130484879457419272) (lf 565315) (lf 565315)) (node (lf 876647) (lf 108860778528776) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 8560181064089500958776) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 118760410185796) (lf 1335429)) (node (lf 7046750217) (lf 112160387203096) (lf 7046750217) (lf 7046750217)) (node (lf 1026937276964839618) (lf 1130531058946473992) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8929278100447367282850) (lf 8560036922513145774088) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3490145) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403519221903) (lf 7527055295275178770462) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027415695) (lf 137998642446356) (lf 14027415695) (lf 14027415695)) (node (lf 13429734148749316948012) (lf 8707800028486463782924) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 117110136283283) (lf 711654507528044572) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 117659287601196) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 1130537658029604902) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 135250937036836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972878684850651272) (lf 1597512) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575917) (lf 9371864829330008408128) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 138005085618292) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 8560036937906308562980) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 134154915151988) (lf 4630618117)) (node (lf 3154485291) (lf 6420241642551826022428) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 1130504670935449612) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 7305793433487435923464) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707908) (lf 3260781) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 401455) (lf 10603790366) (lf 401455) (lf 401455)) (node (lf 53331750395977) (lf 12349300792) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 96766955749396) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309060) (lf 864777994370547742) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974287270054) (lf 918829986596061230) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804116164759) (lf 1130534360165761072) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 107764488110136) (lf 16443662547) (lf 16443662547))) (node (node (lf 990878240020267148) (lf 14362001475) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 15033172040) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 138005219115126) (lf 1843423) (lf 1843423)) (node (lf 70927023611969) (lf 7674674288259443916838) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764852231) (lf 3424585) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 9371756723147742019612) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 10403037198) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 1062968268442927112) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288457225) (lf 3342709) (lf 3288457225) (lf 3288457225)) (node (lf 132503030849709) (lf 8264925065921484406828) (lf 132503030849709) (lf 132503030849709)) (node (lf 102158438002440724053245970) (lf 15973179502) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114718443) (lf 8560226080294565445652) (lf 17114718443) (lf 17114718443))) (node (node (lf 118207768879239) (lf 918841537910636588) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 864790089333997620) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368537) (lf 936856485035114564) (lf 14564368537) (lf 14564368537)) (node (lf 1103514964915290292) (lf 114362497499206) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351843) (lf 9371648634557661675544) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 123159530176596) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1585337444088905808) (lf 9076464691784659927048) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3375377) (lf 1044953872617766960) (lf 3375377) (lf 3375377)))) (node (node (node (lf 204809) (lf 3359063) (lf 204809) (lf 204809)) (node (lf 8707709974640019669132) (lf 117658213859356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 137998239793166) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282160193960349040712) (lf 96766418878476) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 131954482479139) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579237) (lf 105564659515436) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 792724804284579878) (lf 119311307530389) (lf 119311307530389)) (node (lf 70926084202545) (lf 8707745990788493377558) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1261038683667218452) (lf 12080930868) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548459) (lf 9371864822732938641460) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130533262130511942) (lf 1827027) (lf 1827027)) (node (lf 17114783959) (lf 16510550134) (lf 17114783959) (lf 17114783959))) (node (node (lf 8412526040113556504708) (lf 9371729699350954491928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 1130493675550572552) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 129751499767816) (lf 942147) (lf 942147)) (node (lf 3490077) (lf 1062968271664152632) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 9076734941847163109446) (lf 1335431)) (node (lf 3825508361) (lf 117657945423896) (lf 3825508361) (lf 3825508361)) (node (lf 8412670172895966150788) (lf 1130538755527983112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 7305703361494888349704) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 3195235) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 7527082316872943042590) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845521) (lf 936833944711200790) (lf 16040845521) (lf 16040845521)) (node (lf 132507057873069) (lf 96766553096206) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190661) (lf 85766739353628) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 9371954890327439704108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 1130504673351368752) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507057856689) (lf 114360350015526) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302683) (lf 1080976068271767619) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 9371909865326282195008) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1062977065811017832) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 8560081973902582349860) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 7527046286976412385308) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 936833944040112140) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 8707745983091911983112) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154370575) (lf 3211631) (lf 3154370575) (lf 3154370575)) (node (lf 7583703087) (lf 112160789856286) (lf 7583703087) (lf 7583703087)) (node (lf 6510223437) (lf 16845930564) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574767) (lf 114359142055956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830836387863) (lf 954849988058832926) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989973884518550) (lf 112161863598126) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798002144061571222) (lf 882806692436803640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 64328208916533) (lf 127555697705016) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10551816850382935736334) (lf 15033983072) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 17046683720) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 7674476113383164837896) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 1044953871946678310) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 105563585773596) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 792718756098211854) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 8707908112678497615880) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435924489) (lf 3252619) (lf 5435924489) (lf 5435924489)) (node (lf 131953275027628) (lf 7084360466799689891884) (lf 131953275027628) (lf 131953275027628)) (node (lf 16309215443) (lf 1269888) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 107762206408726) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 11543273516) (lf 14429642899) (lf 14429642899)) (node (lf 516157) (lf 105565196386356) (lf 516157) (lf 516157)) (node (lf 761939) (lf 1044942876092203076) (lf 761939) (lf 761939)) (node (lf 1684415537856004182) (lf 130855172161606) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 1351717) (lf 6420241640352802766872) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 131955757547606) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764496) (lf 7674521149379438624776) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490065) (lf 1098975074692530224) (lf 3490065) (lf 3490065)))) (node (node (node (lf 83572078723204) (lf 3539287) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026184060967) (lf 139648446742556) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 1130494775867523092) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 114358605185036) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 783709901133471768) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864357) (lf 963864884029227052) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 882796796832153638) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084186193) (lf 8560226081394077073430) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 119307280507029) (lf 954868685058244672) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 117659824472116) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 138001997889606) (lf 1728715) (lf 1728715)) (node (lf 16577798329) (lf 135255500439656) (lf 16577798329) (lf 16577798329))) (node (node (lf 15503581351) (lf 7527136356769936703512) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 1130500272620437512) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9127854088) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 7674737355146901635140) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 118760544403526) (lf 1597579)) (node (lf 7046897713) (lf 9372026936926361485336) (lf 7046897713) (lf 7046897713)) (node (lf 12027736550504451858498) (lf 10403020812) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6778560549) (lf 7231952413996934955016) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3506533) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 9371756724247253647390) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040648847) (lf 137998776664086) (lf 16040648847) (lf 16040648847)) (node (lf 132507057627309) (lf 8707655914397899292686) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525670533) (lf 963856087936163868) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416606359) (lf 98967723868206) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748119) (lf 1130517867491098672) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587504) (lf 11141120038) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10478020865789331144716) (lf 13691805772) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058221) (lf 9372026958916594040896) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1130538761970434152) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 8560118002699601379364) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 7527055294175667142684) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1044920335097200652) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 8560181037701221892104) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 3375473) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477613) (lf 9371909846634584522782) (lf 4362477613) (lf 4362477613)) (node (lf 7583965257) (lf 16846028880) (lf 7583965257) (lf 7583965257)) (node (lf 16175194347) (lf 135249863294996) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256777031044682629126) (lf 1144003926154002462) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3825639449) (lf 8855401021365870575662) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509781) (lf 1130517868027969592) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724904574675183108148) (lf 108864805060676) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999886538786652302) (lf 1144046259834699888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564831) (lf 9371900864724097204300) (lf 1564831) (lf 1564831)) (node (lf 17114587295) (lf 5534689829625983565832) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 1044926381605847078) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511117) (lf 10469572636) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 1130512367651176462) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1071931486695702536) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225023080049508360) (lf 3219847) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1130500274499485732) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 129752439291926) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642887) (lf 878307492130979886) (lf 14429642887) (lf 14429642887)) (node (lf 516147) (lf 1008905279020531764) (lf 516147) (lf 516147)) (node (lf 778315) (lf 1130534361507938372) (lf 778315) (lf 778315)) (node (lf 16577880279) (lf 127557308317776) (lf 16577880279) (lf 16577880279))) (node (node (lf 99517413499013) (lf 7822194189957278826520) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 139654083887216) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709823844560) (lf 91268592222216) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277079) (lf 8560172056890246201400) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10201669766) (lf 3473755) (lf 10201669766) (lf 10201669766)) (node (lf 91277957943850287122169870) (lf 774706002158518302) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 891797948303196180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 130851279847436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465157) (lf 83567716098072) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740181) (lf 7896125292435443646508) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1130517866820010022) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129454063665) (lf 101166076067876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715094446217) (lf 13087801408) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 139650057355316) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 1130533262801600592) (lf 1663131) (lf 1663131)) (node (lf 16443449529) (lf 135255903092846) (lf 16443449529) (lf 16443449529))) (node (node (lf 3825524773) (lf 954846689523990552) (lf 3825524773) (lf 3825524773)) (node (lf 46734412128261) (lf 1130511267736879112) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 972867688592605192) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 972891881875308612) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 1106053) (lf 3424553) (lf 1062968272469459012) (lf 1106053)) (node (lf 7046832167) (lf 7822338305145354944536) (lf 7046832167) (lf 7046832167)) (node (lf 125908377247941) (lf 118757658787848) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 6789149491433807593480) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 94568603549726) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 1044920335634071572) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429734148749317144652) (lf 972878683977482252) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 117108257235091) (lf 10939990040) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 8855392013067104190508) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 1130533259983028262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 129753378816036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878684850667668) (lf 131954482479176) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224227824150015983770) (lf 7822338327135587500096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321693) (lf 138004280311912) (lf 6510321693) (lf 6510321693)) (node (lf 1108019664322756792) (lf 6494001601647080685604) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 872488965) (lf 3506491) (lf 8707908152260916215888) (lf 872488965)) (node (lf 10920940896786848202760) (lf 7526983236581629083676) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 15503909063) (lf 792718755963994124) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 8707691939896383438856) (lf 15638241445) (lf 15638241445))) (node (node (lf 918820095354028164) (lf 3178861) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3288719405) (lf 9371810767442782191646) (lf 3288719405) (lf 3288719405)) (node (lf 1071978771065127054) (lf 11812429872) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1080994218401956012) (lf 7674521155976508391444) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7822230220957885309074) (lf 774708756708950046) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12013854871) (lf 8855301942174068244526) (lf 12013854871) (lf 12013854871)) (node (lf 135804250415255) (lf 1062946279485440048) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913395) (lf 129754184122416) (lf 7986913395) (lf 7986913395))) (node (node (lf 103914386137229) (lf 14228676692) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 1080980466318344264) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1130537662861443182) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 8707908128071660404772) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3260743) (lf 13221798021) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 7527082315773431414812) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7181279307) (lf 1098963530625744908) (lf 7181279307) (lf 7181279307)) (node (lf 7986798663) (lf 9076734907762302648328) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739465) (lf 3228021) (lf 1006739465) (lf 1006739465)) (node (lf 925745) (lf 7527055302971760164908) (lf 925745) (lf 925745)) (node (lf 132506252353741) (lf 16846225512) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 7674737328758622568468) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671562903) (lf 94562832187427) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 131953073193006) (lf 12953526425) (lf 12953526425)) (node (lf 14564384921) (lf 1130534360702631992) (lf 14564384921) (lf 14564384921)) (node (lf 16443547829) (lf 130855037943876) (lf 16443547829) (lf 16443547829))) (node (node (lf 319523) (lf 6641530511643681980440) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 131955086458956) (lf 1581121) (lf 1581121)) (node (lf 1585337444088922204) (lf 972858892499451912) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3482023) (lf 7674737344151785357360) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 8265096193911231774748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 1130533258372415502) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161893) (lf 972859992279531532) (lf 7584161893) (lf 7584161893))) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (node (lf 1990835) (lf 7822284272944942678060) (lf 1990835) (lf 1990835)) (node (lf 12544308438262509764628) (lf 118758262923300) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856913489) (lf 972878684648570902) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759301641) (lf 98960878886964) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558540946620442) (lf 8265060178308352278580) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 1130517868967493702) (lf 1810635) (lf 1810635)) (node (lf 16577781975) (lf 15839461484) (lf 16577781975) (lf 16577781975))) (node (node (lf 1026919682631049378) (lf 783709902878392344) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 10402988040) (lf 581699) (lf 581699)) (node (lf 942183) (lf 114358336749576) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 972891881070002232) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 8707908145663846449220) (lf 1597573)) (node (lf 3825606693) (lf 9371864807339775852568) (lf 3825606693) (lf 3825606693)) (node (lf 954875284410613892) (lf 1130533257969762312) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876069) (lf 8707610875103090622472) (lf 1876069) (lf 1876069))) (node (node (lf 3020136461) (lf 3514795) (lf 3020136461) (lf 3020136461)) (node (lf 96218744414351) (lf 8855220868584682405918) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966988999) (lf 10403102742) (lf 14966988999) (lf 14966988999)) (node (lf 13429720636300764741676) (lf 1062968268711362572) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 86321931657349) (lf 810737553593761820) (lf 86321931657349) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 9371909854331165917228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003799) (lf 1130538757541249062) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192074417) (lf 11006902308) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 237595) (lf 139651063988296) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 8855392024062220468288) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 138005219836022) (lf 15101305045) (lf 15101305045)) (node (lf 2089211) (lf 8707610890496253411364) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 6641602571436743295004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 882790748511567884) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 7583703087) (lf 1144001175227007006) (lf 7583703087) (lf 7583703087)) (node (lf 62127843418185) (lf 16845832248) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574827) (lf 101165002326036) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 86866250981406) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270038) (lf 1080959575597318190) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804116066455) (lf 1130537658700693552) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 108863999754296) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651873428) (lf 14362894422) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 1144037459110920264) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 5460866824533992112136) (lf 17114603743) (lf 17114603743)) (node (lf 70926084087873) (lf 8560118003799113007142) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2617434119) (lf 3457353) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 7527136358968959959068) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 738675560569667598) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 1071975467697684488) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435940873) (lf 3162487) (lf 5435940873) (lf 5435940873)) (node (lf 132504104607919) (lf 8855220876281263800364) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 16846274670) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 118757188960276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429659287) (lf 1080958479508570156) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 7527136372163099492404) (lf 12953526453) (lf 12953526453)) (node (lf 15101272217) (lf 1130517868833275972) (lf 15101272217) (lf 15101272217)) (node (lf 2023543) (lf 14497136710) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 6420178589958019465240) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601584) (lf 131955623329876) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 123710025179345) (lf 82472499068936) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408145) (lf 1062968271127281712) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4899151881) (lf 3408215) (lf 4899151881) (lf 4899151881)) (node (lf 8707709976289488437388) (lf 123155772080156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 10403086356) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145191) (lf 101164465455116) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161207443) (lf 734172511369134104) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579221) (lf 9371810775139363586092) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 1130500274633703462) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926084186217) (lf 7674737329858134196246) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1261038683667218440) (lf 12080144436) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548443) (lf 7896161325630509187124) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 1130534361642156102) (lf 1827019) (lf 1827019)) (node (lf 16577896681) (lf 1769600) (lf 16577896681) (lf 16577896681))) (node (node (lf 1368103) (lf 7084360455804573614104) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 747682759421771784) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 130851011411976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 1098997068683182136) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3522861) (lf 1044953874094161990) (lf 1597575)) (node (lf 7046897701) (lf 9371909843336049639448) (lf 7046897701) (lf 7046897701)) (node (lf 1630279) (lf 137997837139976) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 7674638242969750470664) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3228003) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651750) (lf 7822230222052832739358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730767) (lf 1130517865746268182) (lf 16040730767) (lf 16040730767)) (node (lf 130307900154029) (lf 114358739402766) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235077) (lf 107212853280796) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 131952938975276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 882802294390292528) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507057660081) (lf 14496874534) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269907) (lf 1080976073842098252) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 123158187999296) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 1130533264412213352) (lf 14832803997) (lf 14832803997)) (node (lf 70927023792239) (lf 8707655926492527198244) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 94568469331996) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 1130517865075179532) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 9076680864566774104072) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 3244399) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477613) (lf 9371864810638310735902) (lf 4362477613) (lf 4362477613)) (node (lf 7583965261) (lf 13288824902) (lf 7583965261) (lf 7583965261)) (node (lf 110621361578709332567834670) (lf 14496727060) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 47830836371475) (lf 10940039198) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 9371864819434403758126) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1130511270958104632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1675403390463279188) (lf 129754720993336) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10551960982613777399830) (lf 16107462768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 8265096220299510841420) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 972854494452875272) (lf 14967038111) (lf 14967038111)) (node (lf 3219847) (lf 1062968270456193062) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511141) (lf 9371810766343270563868) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162629) (lf 1130500273023090702) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 1044909888931430408) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436219405) (lf 3277175) (lf 5436219405) (lf 5436219405)) (node (lf 1080969475564880044) (lf 810742495758942252) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134419) (lf 2056320) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 108861718052886) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671546503) (lf 13087637548) (lf 10671546503) (lf 10671546503)) (node (lf 499755) (lf 9371810779537410097204) (lf 499755) (lf 499755)) (node (lf 761931) (lf 1130531062973005892) (lf 761931) (lf 761931)) (node (lf 1684411689229664342) (lf 135253218738246) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 3557138469) (lf 6641602569237720039448) (lf 3557138469) (lf 3557138469)) (node (lf 106115557171377) (lf 139652339056726) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958095064) (lf 972859992011096072) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522833) (lf 7305793459875714990136) (lf 3522833) (lf 3522833)))) (node (node (node (lf 83572078723204) (lf 3359067) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026184060943) (lf 6420241643651337650206) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 1130500273425743892) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960523) (lf 14496661516) (lf 7449960523) (lf 7449960523))) (node (node (lf 29139004497941) (lf 810731500307120152) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864341) (lf 11543314476) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 1130511269750145062) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722499121) (lf 8707908120375079010326) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101715094462601) (lf 963875884313002048) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 123157382692916) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1044949473161969744) (lf 2056403) (lf 2056403)) (node (lf 16577667257) (lf 15570305128) (lf 16577667257) (lf 16577667257))) (node (node (lf 127005338427527) (lf 8855301930079440338968) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412161093) (lf 828747552714588168) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 6125057697579801018376) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 972886384317087812) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335443) (lf 3506479) (lf 1044953874765250640) (lf 1335443)) (node (lf 7046832137) (lf 139648178307096) (lf 7046832137) (lf 7046832137)) (node (lf 12027664485213765386246) (lf 16845471756) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598678076773038304034852) (lf 7305739390291907379208) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 112710479093893) (lf 3178857) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 864777994706092062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159878) (lf 11007123492) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 130307497500845) (lf 972878684111699982) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136348821) (lf 10940022812) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819308711) (lf 864786790799114286) (lf 12819308711) (lf 12819308711)) (node (lf 122610110881991) (lf 118759068229680) (lf 122610110881991) (lf 122610110881991)) (node (lf 8892402629997261095088) (lf 101166881374256) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10478164980977407000588) (lf 1144026463994478659) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058205) (lf 139650862661696) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 138004279591016) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678942) (lf 972885282657959972) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 7822203199355556839452) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 1130531059214909452) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 9076689871766028861448) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480967) (lf 3457393) (lf 10671480967) (lf 10671480967)) (node (lf 62126769446957) (lf 123155906297886) (lf 62126769446957) (lf 62126769446957)) (node (lf 7584096337) (lf 1769499) (lf 7584096337) (lf 7584096337)) (node (lf 132507192090799) (lf 9933160468) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87421443301523) (lf 783720904101576748) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543129) (lf 117659421818926) (lf 4362543129) (lf 4362543129)) (node (lf 14564384981) (lf 138003206307896) (lf 14564384981) (lf 14564384981)) (node (lf 1675403389523623988) (lf 114362363281476) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 999903581552459926) (lf 17046986878) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2089151) (lf 117661435084876) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 972878686393401392) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 130304812916909) (lf 7822338307344378200092) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344237589254090412032012) (lf 118757658837006) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 78074720927756) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023082331226124) (lf 3416479) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1482931) (lf 8855247897879028072492) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509879364) (lf 828752501791981604) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926084202605) (lf 135249997512726) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7895918115861830975622) (lf 11677319203) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516139) (lf 1080962874132201524) (lf 516139) (lf 516139)) (node (lf 680011) (lf 1098986071620747332) (lf 680011) (lf 680011)) (node (lf 2023667) (lf 129756331606096) (lf 2023667) (lf 2023667))) (node (node (lf 125906229502117) (lf 8855211858086892765208) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304816) (lf 698134917183275016) (lf 106115624304816) (lf 106115624304816)) (node (lf 876645) (lf 96766150443016) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 8707746009480191049784) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10201669764) (lf 3490139) (lf 10201669764) (lf 10201669764)) (node (lf 91277957943850287122137102) (lf 7527046288075924013086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 1130512368053829652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 135249326424076) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 107212584845336) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 8265060173910305767468) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 138003206160422) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926083956785) (lf 108862657576996) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 119307280490633) (lf 112155286896707) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056371) (lf 918839882200711232) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 1130534362313244752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 15638143161) (lf 15972958318) (lf 15638143161) (lf 15638143161))) (node (node (lf 2617548809) (lf 1008889885857742872) (lf 2617548809) (lf 2617548809)) (node (lf 55530505150469) (lf 891797947497889800) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 8560226106682844512324) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 1138821) (lf 3457321) (lf 1071975471724216388) (lf 1138821)) (node (lf 3825524745) (lf 7896125281440327368728) (lf 3825524745) (lf 3825524745)) (node (lf 117111747289221) (lf 138003205914632) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 7674593206973476683784) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 9371720695450234617886) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027415751) (lf 1130531059751780372) (lf 14027415751) (lf 14027415751)) (node (lf 13429734148749317144620) (lf 7674728317161321299980) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516339626131) (lf 10201096216) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 116559775957036) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 1071947981182058534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 130852890460196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969822186296669536392) (lf 1335368) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548349) (lf 8855355995265201438784) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 138004548747372) (lf 6241820749) (lf 6241820749)) (node (lf 135255501242552) (lf 6789149506826970382372) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 1062977069904658536) (lf 4630585349)) (node (lf 10920940896786848186376) (lf 86871887822876) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14430036103) (lf 1130500272888872972) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 8781478916191355863048) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3195245) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688749) (lf 918821190503039006) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 11812167728) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1067481769849749676) (lf 972859992816402452) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230218758660702340) (lf 810734798842003486) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577257623) (lf 105564793733166) (lf 16577257623) (lf 16577257623)) (node (lf 135804116164807) (lf 1130533260654116912) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896979) (lf 135251742343216) (lf 7986896979) (lf 7986896979))) (node (node (lf 121508719730837) (lf 1080981571400237142) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592287) (lf 14227767368) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 138004682244206) (lf 8523603999) (lf 8523603999)) (node (lf 70927023743073) (lf 972874287675736102) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307651620) (lf 8264952078723155656732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12175328511995280900106) (lf 137998105575436) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7986798631) (lf 936823497874341896) (lf 7986798631) (lf 7986798631))) (node (node (lf 3288457229) (lf 3277173) (lf 3288457229) (lf 3288457229)) (node (lf 7583834161) (lf 7822203208151649861676) (lf 7583834161) (lf 7583834161)) (node (lf 131956429430988) (lf 15838961772) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203907735727) (lf 8560181044298291658772) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118208171548823) (lf 107213927022636) (lf 118208171548823) (lf 118208171548823)) (node (lf 1581241) (lf 9372026949020989390894) (lf 1581241) (lf 1581241)) (node (lf 15101272277) (lf 138001058365496) (lf 15101272277) (lf 15101272277)) (node (lf 16443416757) (lf 135253084520516) (lf 16443416757) (lf 16443416757))) (node (node (lf 352291) (lf 702645109585575960) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 139651667968076) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12987084341976450695248) (lf 8559955857719852957704) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3514795) (lf 8560181059691454447664) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 8855392004271011168284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 1071941932995690510) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047258185) (lf 90169349013516) (lf 7047258185) (lf 7047258185))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 16308920467) (lf 8265006130714777223212) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530437) (lf 1044925283906158628) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913457) (lf 7674728322658879438870) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759285257) (lf 107214463893556) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 8855355988668131672116) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 138003206422598) (lf 2056413) (lf 2056413)) (node (lf 2023655) (lf 15973679214) (lf 2023655) (lf 2023655))) (node (node (lf 1026915284114751620) (lf 7527055291976643887128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 16845438984) (lf 614467) (lf 614467)) (node (lf 942187) (lf 14496628744) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 8560226100085774745656) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 8560226107782356140102) (lf 1138823)) (node (lf 3288637449) (lf 116558433779736) (lf 3288637449) (lf 3288637449)) (node (lf 1026932878448541828) (lf 1130534357481406472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 747672313524437000) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167620109) (lf 3539297) (lf 5167620109) (lf 5167620109)) (node (lf 131403384938639) (lf 95668115193886) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730823) (lf 16845553686) (lf 16040730823) (lf 16040730823)) (node (lf 13429734148748914294828) (lf 7674521152677973508110) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 99516339658901) (lf 810733699330375708) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 8855446056262632734764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 137999850405926) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507191877809) (lf 96768163708966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253979) (lf 954875276826345539) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 116561118134336) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 14496784512) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 6789194542823244169252) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 7084324429206577840156) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 1130511268005314572) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 972885280778911752) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080497675) (lf 3342701) (lf 2080497675) (lf 2080497675)) (node (lf 4362477615) (lf 7822338308443889827870) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 13153894427) (lf 5436448841) (lf 5436448841)) (node (lf 62129856929839) (lf 107762072190996) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 17044108140563) (lf 918821190502998046) (lf 17044108140563) (lf 17044108140563)) (node (lf 1107986675349635222) (lf 11677532206) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076798002144061571270) (lf 1130538758212337712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056519836713138) (lf 114361557975096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990895282651873420) (lf 15033720928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 16107044936) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 76974940848136) (lf 15101321375) (lf 15101321375)) (node (lf 1729453183866896448) (lf 828753599491670054) (lf 1729453183866896448) (lf 1729453183866896448)))) (node (node (node (lf 4764917767) (lf 3539273) (lf 4764917767) (lf 4764917767)) (node (lf 97318390292645) (lf 8265006121918684200988) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 747682759824424974) (lf 1925323) (lf 1925323)) (node (lf 15638257863) (lf 1108004264716713992) (lf 15638257863) (lf 15638257863))) (node (node (lf 5436219407) (lf 3211639) (lf 5436219407) (lf 5436219407)) (node (lf 132504104607917) (lf 95669054717996) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309199059) (lf 16510050422) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 8707908119275567382548) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671546515) (lf 1080971124496269356) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 7822284277342989189172) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905638552) (lf 118760410406980) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 69826975260759) (lf 127556637229126) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1400995) (lf 7084261376612771282968) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705568816) (lf 139652204838996) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 123709890961617) (lf 7231799291609604079624) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440913) (lf 1098997068146311216) (lf 3440913) (lf 3440913)))) (node (node (node (lf 598025) (lf 3424599) (lf 598025) (lf 598025)) (node (lf 1433647) (lf 9371954881531346681884) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 738675560972320788) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145189) (lf 107761535320076) (lf 16175145189) (lf 16175145189))) (node (node (lf 7748434236364146507923) (lf 702645109250031640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 918828887084433452) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 828753601303609382) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695761) (lf 8560181045397803286550) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261038683667202056) (lf 105564055601216) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 2056381) (lf 116560312827956) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 1130537660177088582) (lf 2056415) (lf 2056415)) (node (lf 16577896633) (lf 129757942218856) (lf 16577896633) (lf 16577896633))) (node (node (lf 10847144907794593103878) (lf 810731500642664472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 1130494775062216712) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 134149546344456) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 118759604879416) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 1062968272603676742) (lf 1204363)) (node (lf 7046733833) (lf 123155503644696) (lf 7046733833) (lf 7046733833)) (node (lf 56630687899719) (lf 1130481581190922252) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693637) (lf 972874285662470152) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093899) (lf 3260771) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781442908838841073806) (lf 8264952079822667284510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13624729743) (lf 138003206029334) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823949) (lf 135249460641806) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136316053) (lf 918820090991370268) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 9372026947921477763116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 1130511270421233712) (lf 119311441748167) (lf 119311441748167)) (node (lf 132506789224625) (lf 127554489745446) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269899) (lf 13690830883) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 9371954901322555981888) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 1130534363923857512) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634616894) (lf 792723702961012772) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 9371720694350722990108) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 118757658820620) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 7674737322161552801800) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480971) (lf 3285391) (lf 10671480971) (lf 10671480971)) (node (lf 401453) (lf 116558836432926) (lf 401453) (lf 401453)) (node (lf 62128917192777) (lf 16845946950) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 127553281785876) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836371463) (lf 10603749406) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362543157) (lf 8855392014166615818286) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 1130512370469748792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1675403390463279156) (lf 135252279214136) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10551960982613777399822) (lf 16107044931) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 8855392030659290234956) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 5460875831733246869512) (lf 2089183) (lf 2089183)) (node (lf 3260675) (lf 118758396919846) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 918820090991411228) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1130504671069667342) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 8781713103371979554824) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436219401) (lf 3449251) (lf 5436219401) (lf 5436219401)) (node (lf 131954281685166) (lf 7527082324569524437036) (lf 131954281685166) (lf 131954281685166)) (node (lf 8929188018558074372242) (lf 747687708499165220) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 14496743446) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171532423) (lf 1144008874291871788) (lf 118208171532423) (lf 118208171532423)) (node (lf 499739) (lf 954862082686779444) (lf 499739) (lf 499739)) (node (lf 1007709) (lf 1062957274601717828) (lf 1007709) (lf 1007709)) (node (lf 1684415537855905878) (lf 13288603718) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 55528894275589) (lf 7084324427007554584600) (lf 55528894275589) (lf 55528894275589)) (node (lf 869299194305118384) (lf 131956428636256) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095056) (lf 8559964864919107715080) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277077) (lf 7674728341350577111096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9195012228) (lf 3391835) (lf 9195012228) (lf 9195012228)) (node (lf 61026049777679) (lf 6641602572536254922782) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 828747553519894548) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 127552744914956) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 864780748853870616) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 1144008871808401452) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 1130512369261789222) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084153425) (lf 91270471270436) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 119307280507017) (lf 12886237248) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056383) (lf 131953475846196) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 1130531063778312272) (lf 1728667) (lf 1728667)) (node (lf 16443580633) (lf 135255768875116) (lf 16443580633) (lf 16443580633))) (node (node (lf 1035923583015338118) (lf 105563317338136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042054213) (lf 1130504670667014152) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876131) (lf 6493992579054663139336) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 8560181070686570725444) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1062968273274765392) (lf 1597587)) (node (lf 7046897673) (lf 6346391615862070296604) (lf 7046897673) (lf 7046897673)) (node (lf 12027736542807803314182) (lf 738675560435449868) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906709733) (lf 7674674271766769500168) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 3211625) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 7527136360068471586846) (lf 1450033) (lf 1450033)) (node (lf 999913480043151502) (lf 16845668388) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1080994218402152652) (lf 972885281181564942) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136283269) (lf 10469531676) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416508055) (lf 7527136368864564609070) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881943) (lf 138003206242352) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919390896) (lf 114361021104176) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10478164998020038606868) (lf 1144026468625399884) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 1080976068271767624) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 1130534364192292972) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443678910) (lf 1044953871812460580) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 7895990175650529263644) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101424440460528091144) (lf 1062934733606715404) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986864231) (lf 972891877848776712) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745222791) (lf 3482023) (lf 11745222791) (lf 11745222791)) (node (lf 7583703085) (lf 131951999451166) (lf 7583703085) (lf 7583703085)) (node (lf 15101206733) (lf 1769627) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735783) (lf 792714906867990548) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893331) (lf 878297596391964716) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 9371909855430677545006) (lf 12953526453) (lf 12953526453)) (node (lf 119311441764505) (lf 1044936279022436408) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443662549) (lf 14497120324) (lf 16443662549) (lf 16443662549))) (node (node (lf 999903581552459918) (lf 17046683715) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 9371909871923351961676) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313297) (lf 7231790284410349322248) (lf 70925010313297) (lf 70925010313297)) (node (lf 3350935) (lf 7305793455477668479024) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3539277) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 8265060165114212745244) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 138003205963790) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9076870068535266164902) (lf 81373255860236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023082331226120) (lf 3359103) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 12544200348022960848916) (lf 882795697320525860) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856946257) (lf 10067378198) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253401) (lf 11678277678) (lf 1253401) (lf 1253401)) (node (lf 516123) (lf 12080185396) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 1130537660042870852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 135253889826896) (lf 17114783975) (lf 17114783975))) (node (node (lf 125905692565637) (lf 94568200896536) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115624272048) (lf 1130480481410842632) (lf 106115624272048) (lf 106115624272048)) (node (lf 942181) (lf 101164197019656) (lf 942181) (lf 942181)) (node (lf 3473689) (lf 7674737348549831868472) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006739467) (lf 3539291) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 7822194193255813709854) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 936833944576983060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722712141) (lf 9396289548) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 83418980840614172431630340) (lf 918823944382414872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 8855355984270085161004) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 1044926383417786406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111225898279995991998988336) (lf 114360215797796) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 119309428007049) (lf 112163272884296) (lf 119309428007049) (lf 119309428007049)) (node (lf 1400987) (lf 954868679756546112) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 1130537660848177232) (lf 1810525) (lf 1810525)) (node (lf 135256306680024) (lf 135256305746036) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7046750245) (lf 1080947480969412632) (lf 7046750245) (lf 7046750245)) (node (lf 97926681079912863791333380) (lf 1130512367248523272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 8707601867903835865096) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 8707800059272789360708) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p36124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x461632790bea3070a1485d4479807e11e4207447788ee11a42be51818c821ada449c7590c1520fe46d88930bd91eee3dd883e919b23644665115908644528bfc3e3004e10028bcc3eb22f145f63e987f0a2f708dc1c24757834a04a23a9c7570bca1d4a8bcc043082145de0bf807aa2eb0f0c2dd90da84b713dc091425184b609441c25171908e45c433551738ada11ea28fc51f0a3615f28b8c881114543fe420889c8a6f0fb487f45358a6a15ac29b516f8a7e45b62668532a2d71ca4316860aa2d318b427a910091230fac44844218c8a143c210516782ee43da198c65900b210a2197c32f06e20cc23ffc6070bf61ffa3edc00502b90c5e45b87da86270c5c1b48312a2cb063c3c5859f075e1e5c82481b4a2c716342d485d2a2c3051c2da8532a2bf04442ca8502a2bb130c8adc5ab0bad45662db86c50f39424e1e09092a2af0e241c58adea2ab00cc039800f014d454e79881671d6945463b184f8a29f453c8a88f0304263cca8a8c217043e3bea8a7cde91bbe08546ec514d9f023c3417b8ebca29736f46f782f71bb145260e5803d03c5451e1d391458b42437a8a1c449093d450675a8f3102c63b5a89fc0e702411aa600b809720b51a9635485f10d49204645f8810902b20d440a513d845609ea0f5c63103d513be277857ca27702040515139816e0082745c0911d1544de1dc8328a26b039c0ae51338ade127a82ac27b0f164152898c0e7024d44be04080c2a25b16c42be512b8102029a835c19320d615f2893c109224d118e1d984628bb715842ed51298b56174c2edc565093906f62dc81bc8bb3176c2b085d8a24f16541e841bf877e06fa0d7c191035d449604080a4a247065c0c880a4a243133c397511f913e447646d88c2a237073c1188020a2330ecc1eb51178026182a88ac649083f0f9420f47fb8ff6231e45b88c6a2270b741c2511182ee4342887c043024544360e686570c15442e076851b09ad442632b805703ed441e1178292a20b014c24f486791ae219a881c6d50186127a880c3eb21ff00e420850fd8c161e3c396857c8ffb070c3fe81d8a1f70e941e443ff87c60ffa20dc3e50835210646c8840a1f343e487d8f1703f23c0a87dc211040a3bda87ccef91e4607fc78750f780aa01d287ac059093d43ce032849e8e571e3c39550f187c6184c21b83fea1df112423e50ed8b56174a395c72b0af943ae87580d5018e3a52875ce5d019e39ca874c0e7024502ae2dd83c30f4502a605480070155439e25980dca1cb0eec82b50dfa1be1712871c78d0b661dac3d050e18b8e437e1e690dd9116223441850db832606f22aac5ad21ad118e11782c90531117e22f855508c543662c085c0a1af1e341db87a28a2b145486ac7c30fe5434e5ca83e197ae1ea45ec412b889e1e442db86cb0f460dcc33d4125824a002409543df839600dc317830503d101f61f0836707bd01ee03e800500f5434602a807a8f6b010c20647b380061ed43d944678106119c05350cf8f1a1d643d0856b0e5d43362e387992197411c441507f859241fa864c8870fbb235c3ee50c787821e92862c6230815430e3128670a18307340fb50bf87da1ffa85ec1cd0cba07da27cc3bd0f3d13b627684f90af942ee0e6865103ed42e61728384a16f1d1c3c250b587da193c21450b385ba0caa858c043024d1e963c687a4a15f0fac20850ad87d6072c0228020a15713342be44758c5211d42054c698b2615f2458c8d911611eee3dd88c88a53121c24685290af9319e6348c670af942a63188045081d429e440883ea14b1c5c16b47ff8a4610a23dfc7bf0ffd1f663df87d8810b065c042427f850609fc1c250a38b1e112425f847ca1431e9c58a50998922123c14c47c98ff2171c3e4888e8fdf42643f7509f8d560a6281cc591207142760608298a1370e7c0d6509991c2220a84bc11b0212008284ac105022a00820d6c595035906fe2dc8193018206fa845c1912115424e3c685b70daa1e8a848c39907b9423e1cb83daa113064484447d781fe20f445b87d69153234c454508d91b620e2435c8e110d521be3e98884901b237440647c38f8621ba845c59721130e640d747fd907e22043fe5087872e41ca81dc597207541062f69041106d1e7e3c6879ea10b20e446d889ea10707545af48bb91761bfa840c22f0529237e0ea8efa9177237c47088ba917b047c20385088f8b1f1445e507f872e0f5a83ec34b208941ee199907986f20a7283bc09d035d41d60e781d1070941ce1178268a0e307fc785506f8f8a1f4406e47e590561f4e46e87e48f8f1f1c3e9506d87162bd2835c0ed037941a61f783f10af9419e2648514a0cb0b1c1e6506385ba417a830c38d14b5417e117839b070941761ce810f07a1416e0d781ab073a049a82cc1170315415e0c9814503792246316841090671f2441947b18f6222442f650558f32239440dc8bf1035205e4708816a0a7039c0105051832606fa827c4cd0a054136414904b91c21fba824c8e70fef22343fb504791c2237a822c39507ad410e1cd8264a0832364448503f879a40f646f88e1105140ee0c880a120730e7c0d750378f8e1faa81ac18d011a0684819c0dd20631f9446e87cc835b064408881ac87a306440d643cf87a20d4c1e7502f831a16141c6819e8b97063c2d083a7036917262e585510b9140b633d837f0af9) (ReplayFast.packedGroup 6 0xa14169526981ce0c0c09352678a4622f2932c30503d1498e02290aea4c3121c28ec51d0a2e15f292fc4f70f6949763118852a3bb011491e488d80864772429c03f1119126642e8852892f125c24c525b8c4a496618181e8a4af186c1ff444b889619ea92ac2dd0659095638b82d8849f09548d785ef03d2079c17c824f063a0e1212ac25505fe078a852c24f07090f4e14483d32149494e0bf8078a4a300dc8b3524f90ce2152926c62f03d1492e16e83b9065949262b08532a48f17bc0f35245828203ba921c03700ae48f2920c62503cd44b6266912ca47f164c8de523d8ca2189486081e920c6079a91dc63103d148e638b8670a46f18c40f3523584ae079a919c03703c548c602c8076a45f16e486d522d821e12161ce859707a111fe23f8565090948ae34d871ca45343bc22492278ac21272470c28f11c14896010814f018513ce1dd832c89d713cc2755223868a0f5a3e0c8110f8148862e28823110942c607390b0a43f0b74186521d8cb6430290dc2370c1548662b585730945485e0778020a42b227c3355213a2e2107a908c2750d6d13f627e8412a41f17e434f520da10a19aa905c3b507b948261da88d4a1e311548785207877a0e12902c7d3205d480e30786ef0cd5480608580eea33700ac8cd44018c3210028ffc03923fb188c20751fb8ada175a8fcc2dd061d47de01c805900f147d636490c0a3e70e641e851f1876a06e28f7c2df01dd47b60198076a3d7015c03b51e985c603ba8f3c597035544261439108a3cb0d2419751e38b5e06ea8f0c89d0cd5477e31491bca3bb13f444851db80b242d28ecc03900ed475e2dd81c099c72204250444d889a0212670cce119c615f283dc3b920f5474e30f87050ce13a4674880c91ccd46de41483caa34f1954214519b88ae43c2394c7890e521e1a8ccc0e711b145ae2b58573093d41de4538684a0b716bc82850358b2206aa816c56b0a0523a614388e18cae430246ec5ab2285236e2dc83c320a123660ae88d7877623562dc9050917f22d435b48bd8cba10a245bd069234d10461f584109137064482d4899872640d244bc193236d22563c8902c911b0fac8e9488b806601ca440c64b233521fe370919890fb0fac8b5442187ca108243dc5931179067e0c6819e8367063c0d941b7831e06da41ac59720ed07660e181d8834306340d041a3831a068a0cdc18d033506760c6819c88070f8c20141b5831e06d20f7c1c503dd1e6e3c5879a8f2f1e2c3cb442387ca108a3ccc78b0f311fe641a87f88fdb20d43f647d5906a1f52412c88d1049209e446888a8fc322343f047bd904e1ef2404c88110111ee644087b8908f2204423485d917e2172426c8bf1099201e45f88068fa322fc3e8484b91ae212a402c8d71009208e46e88228f6f23743db403191ba00c242cc8dd10b12146470885090f322dc4744877916e2352265c8db099508b646d822c90432364410461d913618722f6c8990bd921d644b85ec90c322542f6455f90fe157a42ac8790abd214e43d855e90a321d42af482590fa157a411c8770abd132e43084ca888f2154223482190a2111a404c853088d0d9641283648f83208c1b247b790420d92116c809045900c63e0803080071edc00147b98f72000a3dec7bd000520e60c88838a2c714ec8b147ff80c61ffa198c3ed066107ae0e581eaa213073488451218f1e4482885c3f1221545663c691588f6b0fac3da507f876641fa23ac3eb08e943161f590c4a17f018c85f50c38ca2430a81cc191207103be0ca80ee8e5f1e3c3974239839e08e23cec78d0f391e863c687a08f471e343d141a9832206a20d5c191035506c60c881b083d3072c0f441e5839607920f3c1cb03cd10361f5840c88270fac209467b8f2219ea214c3ed0851135e1f884d683c7072c0f141bb832606ea0e0c193038106e60c981b8881f0fac207440b87d6102a8d0c5b72341467e32c919ea30701748c151d5877a438a055c78d015542a61f590a8a3a711bc20741f7804217f40fb51d1899a14ba8e7c13d0041434602a817500f109b60ba90d084cf099c1b5826ca39b159425151cb8d921c728e4c6db0cd5471e09091c5802e028a8e1c3ed0a420cc28e0c5610aca127a23cc62908f1418e1dc90628fd71fac1b2888d104946fe44285c29007209c401431986320e128dec449090146ee01c9166a18f16cc86351b980ae01e28dbc3bb037146d62b98538a36716e48d8c449093946be0e681f7063209fa354c5970d5146b626e91ab910a219646e8864a3531f941e351a78e5615f407684d689f7097c16c44ef89f613ba200c3e30801469631d841ea34702e40104083810615f28d0c6d5218d4616031918489d713ac2be4499893215f28cfc3ed00c614b421448c391b6230c39a519d8b26140a208c0430822103c27d84a4a19b167c866519b8e1a19c2453c8db114d1296224857c894312842b684a491a7186426d873a916b234c45a51998482185c22d9186a32f188c8bc51958b5a175a8bcc4f722f1207e470881f06c9464e1db83dca3230284091518f8c3e19dc38286a2883b0f9420e518d82fa44528c5c769065d14260b880788a0b14142b18508a22b00d403c48398b2a06aa028c83911b6014488a447987d611e2180c26f0d6d0bee18082fb0709462622484a2a30f19cc34450418ce641020dec1bd225d)) (q (ReplayFast.packedGroup 6 0x302249ecc1b0ad215ec11f803909060db41bf8269055a08f401c893d129e337a49ec039042207e449e845b1aa642ec67942ad8ad215ec0cb8195215a120c11f803706da0dfc13482ad17ba080c61090c10ca2087461d42ad84820ab44a7c45b127b0aac56242ad97f2080c67990c10ca208746a942718a420cb211fc36d06fe09a46c9823f06da0dfc134819506ea065c156823d04e20a540e68955004109c611e827083ef07340fb4271927a25242bd81950ae2065c13881cd004225361f684a6847b08f49cd8c3e847b08f41208ce884e3253413a82711a0d25362bd85710ad215dc627827318cd25260cb819301850ab611f836d06fe09a42bd819506ea15a40cb81931a4a30946948cd91292090c24183eb0042073414a8ceb127a09dc0618c52847f0db41bf82690af606542b48197047e349461282ad19b22524240848307d600840e68ceb0bfe17dc0ff92851a41252666c8243032a065c4a4845b27323452156c36d06fe09a46c9423f86da0dfc1348d03273e0dd411f8293047e15ec0ca8569032e352c120893d055a364c6ab894f00422534385848119f1253e2bd857107da253c385849e9b2706540cb8d92a73f340c1b6837f04d208fc2bd8569092a120467c8d4b984207e41028c1f248230ea67cc195032e09044a48d4b08b242b467c939d83f23bfa9ccc3eb004217dc2074d9383ce072c2fa802092970e9c1e54949832a065c4a4894b0041352e6a5845908aa30b26a5cc3308b6352a6bccd7903f2083c5f64d7999ae080c5f44d579aae08441028cd69aaf339c0fc8cfe9a070db41bf8269047e06540cb8d031af200840e58d569af30db41bf8269047e340c9cc8d5783f233a211fc57b032a15a40cb81cd00420fac2fa8483047e30fc6ab81e719d1355e1f58d570bea195c11e894b08ae35e410892851b2508fe2b4857b07d6120c9ce823f12a94e762fa83eb273a09044a5845b03ce337a9cec1e7183d24f60ca8197127e24f4010539b847e307a9ccc5f503cd4e5e18281e4a72b024c0d053938d221a5c30553918c52189c27f538f8b6a1da40ac8532a71b0dbc0d7538b8b0a4aea9c4c15102ae00829c3c59f0f1606342c28822a70b08d414c538387d60fbc23d5381856e01ac070537f877616d40ac90da972716742cf8b92a6fb16149a9537b877605140dc53798b6a051c0dd53778b6a051c86d5375877605540dc53738b0a4d4c9b8c86f0b894dbe2c2935326db21bc2e3536b8fde17229b4c5c901ba4d9e3ea888ea6cb0adc9b1c06f01c14d86316888d215e4d7e04e81b0a6bb15cc2b68532a6b706dc126c7ef0b890926126835504914cee29f933aa6b3411c82583af263e06dc35580ad094d46d62d891b5094d4d5e3a6812d22c94d562609188a6a70e4c04681a0a6a3167c2d08aa4a69f11242414ffd9ffa3904217900ea69b10ac21c8e1c8a3314642be534b899213829a4c763268f0ef499ec5b70f413e9608783129f1b0e2c151933c9bff37fc7d2820b1f190a6e2d88427094d0a5e14d8373052d4d162d881410a8a14ca9a1c11110714c6e1ce931aa6831d848ac533f8ec2468299ec22b04954ce63639338a6431dac990533b8222140299cc3c10f4540f62c8905c87930f2481e8796a66f0edc992533582024cce26a80eea6630ecc169532f884e450a996c03500ed4cae1d9932986a24c12993c29f25954c961ca834b07b54c8e8cf88bd06554c860a6832ca63f0ebc2d38798a63b1144042531b821e06a298cc62b03cd4c5e07493158e5a135a45dc2a71175427e056909ea6270ecc988c34d07b5435e2db90d6a61f18ac0f2530d8ec61e8240ec7f710394c2e1cc92bea6130e5494953078a9a1762953c58d254d4c161cc83daa6070ecc16683dca60316b42ea52ff889211ea97ec6c722a14bee2d485d6a5f31aac3cc52f783e244da97ac7b90bd94bce34c86930c154bc61d48796a1f70cdc87d52ef8a9a4bb626185d8a4470ec491152eb859e01f2974c33705860f22973c6b30f314b9616e8310a5c715b424052e18c5242ba96fc74d025a0cba96ec59120720f4401d80950202008296dc62d081d174e2d584c30ba54b668238798a5af13440774fa983fa3ea2434c7ed10d14b560878310a5a70e5c958c2c925614b462668530a59f109430552cd859e4b2e1a8807ca593045c18848bb8d6622ea951c5f325454b1e2c8854d258b16ac2ea52c38b22457245dc8bb0f314b062d790e4a57f0ec495ec34707b54aee07a819ea5730de413252b786e6099295ac11d07a14ace2d485410ba94ac61d983dca55f0ecc14c44e989d215f2956c59123e54a9e2d492a6a54b4a9422e52ab8a8e4aa62c685d4a54f14ec2ea52a590ba1fa2951c6010d3d4a861d89045867e411294fc04103c54a76096874d06594a6e31281e4a5331644844529783ca078c2f7800521814a562c881aea5270ec4948c34507b5439e04880b3054a06dc873928f8fa21fd2946c17122694a2e3129289806e079a208c6230821414e02d9052a4f712d493d440189b61002943c63110a5238602e88e0a50b1c2c3385283807a079a940c829079949fe31781e4a4fb188c338527b80a20ffa93cc63124c5496e020925aa4ef16d4828475780761d5a93ad06321810c2e020862f061607a2939c86d0a2149c601f840ca4df18c40228412a4db15f407484d6a4d7) (q (ReplayFast.packedGroup 6 0x82699c5f90d4134a612c93189a4b18bc9324d158efa0c42683c6252471220644084a6986718b46194d0386fe0db40c88197014a02a401e8264883f10bc20f4cf991d2128a679c57b032215a40cb80a9014600fc23d4ce1815a127a616c28500ba23a46164cdf8606140a65cc5a7036d312e32c8428985b15ec2b88cde8e0f15ec2b88707185a312c38a8cb9050a337e644849c999719ac842919a997330b46258713032e064c6588cc319422f9402980c3059631e40ff8c9c9963330c1058ca0989730b4383823d00be15ec2b8849d047a01740298be50e2231da616cc2d0e2a329462580c71835322603290bc98f720ac1e34c3f902220ba616cc2d0e0f30fc38287070e1208f42bd857118f62f948798c7698f715ec2b890f4987f1c24382823d00ba014c61f425b832a064412d4c7798ee33ac10e8cfe98ef080c1058d20985b15ec2b884a2985308646774c1f802600543258c7697f31d842974af9847a329460d80c701a2312c0298be4929317d42fb8020847f18a401c8bf8847b08f4652823f039607346ab423f847e2be401b894918f6329257cc949194a065c0ca80210bea08fc108821b00f23274655834103d1256657c8cb09293330c11ec959047a15ec1bf857106ea187c38886710c96194432782951292129a4acc23d12b230a460f8c89185a35d2644c23f183e329411e8c890c5600dc0f4821b068634e2644cc1f1972329260fcca501aa307a63dc211193930b6470857b0ae230b260fc959185208f42bd857111c2307c61d8c2d985a127a60fcca512b230a4470823f039a15ec0ca8571032e307c01b802107da127a60fc211183d30a663d823f12b207346528195032e32246ba8c2907da008401b8cb984223bfa644c23f12b207342bd81950ae2065c6448037197132266528c7b191132e60108cb587da1272644c0d5183e084461d4c7b8af608fc2b8849d06ea0dec8ed807b069205345ee4c4581ee31b258fcc9d041a32aa518c0350309256611f8ca5047a0dfc1b683750ad232e463d82631912311414a8c291aae187c51891db0ce24d0497d83dd12b20ad45688acb0f56334a4acc57b0ad2256458e8b2319d212ac23e8b1e988b311466f8cb4991331ec6528d57191232946508273199532d624d8cb4988b32941bf836d18f6098c11e857b0ae233842fb8605094631146ab4ce1847e3384674c195032e0fac01c802099c332941bf836d18f6098c11e857b0ae215a423e8d57231e128a66fc41518f632946148d57191308f433b836d06fe31ec131861f1889321630286a698f732e40cb8195215a15ec2b4847d039608fc01b802118f6306c0cb8195039600dc01090ad1962115c215897e98f70fb465a4c79806e364a622c7050d4130b630f86770e0a19742bd856924fa11f434f4bdd8ed20cb211fcc45194a30b411f8bdc98ef187c1bd85770cee182c3bc87730e5d313e382869e987f30fc6528c09040633fa622cc3f1986313c622857b0ae231dc32784a698ef2e8c11e4c4f86da0dfc6278263047a1c44622837521860a544a44c718c3e483c3384c6f996210bc65a4c678af615c42534c53841e086466e4c4f847a187c38886a10bf219c2622c23d0cee1c1c6228c4f0c3e1a82627cc3f1985311661f8cc30c9608f4383836d06fe098c3158670987f329410e8be4986713d42054c2d81ae03446194c298af615c424e4c21808644fa60cc1950326148c0ae4bfd8c522fe6236840e97471c44577c61f0ce12b663ca8ba2946315ec2b8864b0c9e12724a7c5f90d4d24f632886708c8306541ba837b032605740bc832a847b08f465242ad9462023c577423d998e08f465f423f81aa300211ec36d06fe09a411f82ad127a2f9411e8039196215a42bd8039090600d401b824108b6253c637864118fe1bd457f81f918e2195c8fa464188b615a42bd848306da0dec2478aef18f610b46428777062a1df4320494f95b2123c577894f15f332d42168cc295b3253c01b8d5711c243aa4a7c039006e00d43bb819114660db42b4837b0aee0c542838ad701fa2be211ecbdd007200dc01a823d183e084461d894f0eee30da4a7cc19183e30b41b6856906f615dc62283150a0e2b6249ec0d118351b861078ce68c8315a42bd84831602116c6998d5d18f20bd456f42ad847e002c006836d06fe09a42bd857106ea15a42bb8895055a0a54320820f043a086449e837b0aee307c61d8c290c4a194419086e0927b034432046e18c164e5c397464186fe0dd415682950ad215c42bd8577112a08fc005800d06f6190437083f3127a08441068c0917ea194431183210c161de439746e18c822f741568ccb0dc219cc1378bf910fe22944589181129d190611f80391996190449e820d1a6645dc6a7464186fe0dd4156823f006e08f42b4857b0072120c01a86e10ce60a54137802306da09a42b8857717fa307c43f88a51162035435b8eff0c8242646704bfd8dc20db42b4837b0aee08441068bfd08b630ec60c8c290ef245dc6228503062a2b6626d82f715b12ff630b8673032228cc34488a5115a22bc45890a70f7e1adc20181d90c7e03f463b83211911253e1bf837517ba2ff406a9099180124f649e804500722fa249ecbf9006e337a156c2ad127a253c6104c258b424d6a610cbe91af20874860865119cd253e49e82ad1af2083c10890c10ca2) (ReplayFast.packedGroup 6 0x486c1c24acb855e0aec56553e3807a49029f0c03b014d4f7e0d783d1007644aa9eec7e5079d43ae8758e6b1e3e032474953db81a639aa9ecc2e107092ed605981b694cb299461d8bb4a7af4eb418a4cb5870a41d4119860a81ff0fbc65a4001800203fa9ead04d078d42961cd82f921494f4e0698df2a7a30b5479453cf85b23ca29e6c2f907094f2e04391bca79316ec1e187a4a78f0be413551d78b2a475a9e2c76322b14f0e119844aa78316940db53bf874e06da9dec39f014209a29ddc2d71e511b36366844aa7730eec1c253b7825a061291ac03d24694ad61ce92b4a76b0e6c08e80a103614ece08b8504a7630cf41e753af8c164ea40f9832aa75b0de413553ab85fa09aa133c26704d608bc16b53a98eba1d9c30553a781e20b6c18853a58d761b0430544f385ba13ca9d1c08701b14e861ce83d0a73f16c4251539b87360b2c0ee822f04c91b0e04893808d7b1af4361860aa1cf0eac87348bb875a22ea93dc4bb24f543363c590cc99f316ac67c46a9800e1aa285ec62d21794b9e1d692e69aaf11246ab4bf58c6e2fd220fc047083d4c861de9320a68b13549a2533b899a4cea96ac39d25a94aee1c892baa733188c91c44cb87d2132a116c1c70459111e1f3844690130f9c404482187ce208293ec39324f947262d391c8a22f16ac88b4d118b56344263cc5b718f131de2c78c76a4af00bc92b4c1980c63062200c02d08014a3602a928ca56b165495a53978c4a07a2933c06324cd10860278420a72b0ed482d4835832220d29b0c399035907062dc81c089fb18b427e5237808a48da45ec065117907ae02281eaa5bb0ebc825904725b94c661da9376a5bb169c8e481b50e9a04b429952b98b0612c42e3527d8b164e52932c58b23524e528fac5af0a9217528efd0a908f2098a8ebc3d1035e020484b51d3823606c28e4c3af0f2d463e3ae8767272546062d683bd0f41445e22484bf094543d62c784c50ba143ce1c582bb078d42f6205859726c142162c493529877162c61d41c1877e03040e04d938f5635d62cf85c49aaf477c23e4d53873e4b7269fc3bb05ba05141a08d338ec60cb2690c59d0b0a171261cc6c7015530de61c8c370af934760ac88969a23163c25f85d08a2b14540da4cff836e4a3c06f4cf98986128c2b285d099df169409981b499d70afc44c4ce78b421e2c3d385c7219a220c355904b08c602b40db4ce58b8a3376865879699b316ec1e187a099af05141dd832899871b140554cb187364ae41874c798da21d7c3ce4c77889212fc2404c67896a0372630c7610f3930a661484a289df010c27792e098bb1b2c3054c53898246f261dc08f034130a6897805f0939307e1e086c70f3d224e3af889298130f0c8eb46b58ce61ad2602c3bb21b513f602184fc97eb183c8e44bf1a3b616c4311853723fe164c26684a497d3164c224912c95df06540cb8aee8c83018c8cf8640963f018c320c5230c812be600a911695df072c01e80208e0f184c1ff46e188da42a2349ccc70e0e1a4c67786e104c208f463b805d15dd1b863708d21042e3362370c21d0dc12bbe677869315de08740658c6095df1a4c690821719b2098457c46938d2619348e98be904c208f458f8be517e22bbc02e806518cd2fc63b986938d262c7c5f4826117ca08f40308aef183e08f4031857b0ae2016c25346938d260dec1ba865106651a4e5f48261047a0014920861f03d200540e5837b0aee2fc4182869297e30dd41bd832c95df2bbc6148cea95df080c1038d108d271cbc305869315dd098601e826097d32c7c6048bf117d22c7c1068bf50efa3012604cc0919b2314c3be8ce49813084c1078d110efa3472383ccc718121c1c6a78c3b193a07f46504c3b8c3e09643898d3318f11c1e58f8707180930b60228d289813331c3838b1f181232c46024c09998e30243838d29007a2c7c6168c0518763172626c8c70e7530ee0628c36981330246774c2d80ba355a604cb1f19ce3024616800500ba31340628d53187530b658f8ce7181206446ab8c4d018a033461d8d7504be11cc0544c09842e32725f6cbed19fe34fa5f6cbf51b263022383cb1f06da0dec661870719ae18ac694825900820794188877717da30b467c4bed99ba30245f6820917e933e62bd8cc319ae34a4002857119f11c1e6618b1f0e0e1df484247078af615a46948259007a011423e8706a10b15ec2b88ce7185a33e42b8857b21e6339a6a9c191032e354a383c7070d49096e021825a99cf339c85e8c089af31eec4694cd799ae33ba626cc61042e3132677cb1f17c9330e58f8be50e2a335c3158d2904b201040f282d9069a0db41bd83110eee32ac10f8cc299bb421487a4cd79af21df46a78cdd0426081c66b4cdd99de07f466e4d79993a085c6614d3f9a7e085c66e4cff843e35e2673d18119fe07f467351818416085c66b50f59a7e082c67750bd97da07fc5f45085843e081c67f4d93842a087c5f44d799812084c6734d5d829a06126a7c7131a9d355e0cb8193050a030a6a9c25f01450986315826103cd353e3288aee963f355c6a98ca10ca22c7c63cc71315dd2c7e6a98ca100ae353c652823d18f22c7a6a9cd4f195608040fd8d529aaf353c6558cc3042a086c6a9cc9d1a9632926a7c07b02fe32fa63cc26118f1352e01b8d28929306540cb89489a7306540cb86030c0a)))) (q (q (ReplayFast.packedGroup 6 0x52be32b86d6a95b023c0ce54ab8ada52a604a8084a94f04cc6e654a5a272225aa51c66d0f0d5286260871e85c3134c3ad874105c14fbe97993ef0c1550fe1d785a7287e4c7aa4fc567274152762a28534a93710b471b5049875e4122a4cc2dd0651525e2dc9495a1b6016c82854938736046404d81a8a92301cc4458035035106f60c981bd0371523e89c81b8a91b344c5fb821b1815522e2b08565094d344e5f98d13043e348aa44c449094d521e6898ced040e2fcaa42c5b109394ed62ca93b4a9071f443ef54819a8e367410f8c14a8ff014c03b8007018551f635590d698bb16dc63c8c5d0f4551a61d59468a8f751ec10982071ded51ee6ed81fb1bb151e617e8384a8ef0514a3b8cd6a8b316e486d945920a151de196865b218201740dc54758736076c08c830ca8e70b743b1832aa8e315140c4546f8d561e8aa18d431172a0d34a188b95073651b61d883daa8d701844745049845e0a4c84080ad0d56412465c54698d662ed4824d049263d49ee30d802f24f550c61e29430a8cf1d8c66c54658b464b9a581c2cb045e2c0a9cdc69927352c0e1df8b02a8bf1da40ac832ca8b704b486d5457895e037aa2ac32b0d7244328f0c7b123c1514e0508597237919ee16e942720c61e3c33d5431868608a450b833d00d601ec6ef49fd80d601bc4fe542f867a285aa15c2df061d4f2e03d8df2a5ab20443fa509d825a06d2581c6c921391e4e1b882df22724142347c6ab28891a2e26093ca8bbb46a40cd427d8d1e1774345422984fa0ea44d789b3045206441ce810f0f262c441c582bb28b60d3c16e92d5061a1d143a081d316062d041dc93af0f2217e490d4b03845650bc40582448f270b041a78229021e50841ce8191136626bc13e83a905ba50ac96a8abd0e8219ec5a08bb501661fd43e893e7178206a404380dd095e2eaa33dc2dd20c60ee43c893ae861315140a38184845309f43c9943116220aec11490d3279d08a65818a6d28622c4404682bb071a09f41d4822928aa1f8c3f490470fa20ee416e834f136626bc33d83090e8a1d0435e93af0f2208dc1c285770ad215c42bd86930cfa225233dcb110cf60dac5d5944f00de4d945e080d9095202b4364935509420a742d888bc8cf72c441a793f3061e19bc315867a84532c0ca188b1105760d3c536838d04fa0ea43c594570fc61fa482387d1102208a41b583b905ba29b4588808d069e26cc4d794530e8a1d0435e93af1756513c5e086910895514e588834f0626074c91b82490cfa19ec9208bab007a513c9b28bc1095211fa33dc7890f0215143a68bab17a24d942d184a90f361aac38c422987720b7404689b3135e517c188830d04521d143a081d30d7a4ebc12487910cfa514c2bd867aa8af2c441a78c3b210a2f045e587470a961414189887b080a079a581ca6d28622c4404682bb069e0e3413e83a9168208ac16e942f0fc6202c5819085048a515c5e5542fa096205c5da942f1579518e3a38117062551868428bcaa8bf02340c6945f048a074c186831305b61d1c40f8bcb0fc64212a2fc18d1016204c40f903705b642141888747179550c613e879328be50c48699434a8630b2c1609430a8bf0e6c1a78a6d071a26cc4d7827d07521e4c5a082af05ba509ca158abd0b4e2ed405987f120961f4c414945518760f34188830d1782434c3a3869b179616240d08087175649e4037847f095233fa9d6c39b275a0c32990c06f175509f65ec9093069e0b745ec8b41077a4c843b182af074a2f44196832b028a07b455e80b327821fd440d827d28bb1aac8a8545b810e02440d885971781516609e9138a8af1d1ca1d545581e2045c0cf85891795514e186838503a608a41225451846e4fbaa27c4af26c91a1e45386869f1b30fc7c6544da80230ea581c0f1022e067c0cd8589011a2c0aa25c08f206509ae1b9826aa8371b14a0d54498b6e4d52a23c38d187551160569354a88716dc3628c28a883014c02d8182a87f41240da529da3924a740da54378b721b24a1b543d8fa60aeca1c543b83a60c4aa1cc82b079950de0609354a7db07449f6509fa63e427c65c5431995250c2a1accd319aa418aa19c12d06594b8e2b092e2a7e31b549f85431994a418aa17c3bb19ae05140f68279015a06e2a16c57f20b950ae0c983bb028a0cb49d494298f2208cc1c25427873607743a2830ea84b16c49aa4bb58b4e2ed28e7c143239d508e0298076a7cf02849f35415810e5052a10c1dd0e8a0c4a837d06f0fe9507e168871ea83b04f496b5139817a44e2a0dc5b70f45506629f84cd22bd505e1d581b6a82b0e7408793e6a34702fc8d15413832a0b7c82f40b5817602d29afc11926bd4f0605983ab2781504640887e8a81f076c892540da25e0014895540b8e4a35e2a04c39b0d320774135540780c24302a02c5bb21c9500e0838119004150063f283cca7ff05140e053fda09a0f329fdd04d036d4fe60358deaa32300ec8c84f7d9efa3dd436d8f78a7ef0de41b5837f24354fd61bc836b061d02d605a8020929b0fbc4a642e185c21cba6bccd7908014fce18783110082079a3f0c7e11061433e1708741219d4fc61e093c9045e03040e083270539431e3b090c6a7df113c33d53ed85be00829f5c7450f014fa682581b6a7cf165c0d853e5820e0082679c5690af633cc24053e187a24f840d7521ba0ea) (ReplayFast.packedGroup 6 0x51361c6944caa9b1c8c24a871a9187230c44f554b8a8a55263b48786aa8f0d1c1ec5545824a03dc756554380660292aa0c2e3065954fe29e916caa6354c4414416b826605aaa9dd04b208e08a498f80ad2a75471e046818d238d54f6096874d0d5641eaa9dc6ab0539471e07d91c6aa73193c305546d895219f4a0f51c7811a0e4c0c693530336155c3e0c2f105da1f041224757807647143ab40fb871e03ea40fc2ef04891ef6a3687e685d739b4756803b238d03ee3f187e9103e20441b182eb048903ce07980fb0f7954de3988780aa6b07c4149552d864a0a4a990c22f20e64486132803d272d427617288e58e7e4482374c1b316ea2c440ea82c50dd2239412446e9875e169c162880b101e204c8259047100a1f1c0da812d2642038437b86e9044607b4a9648e583662dd458881d5058a1b7437986ed11ca4c841d785a701c254d43e581ed20964274a9648e591ca1f4499080e0aa6b03841119533900a1f3aa98d04b045154be8259047253a0de484f552d865e462c3a68bd10b461e6aa95d04b278154a63b4814d23163224a4e516f829a16c48b755278d3648faa92c6210e95528636494a0aa471d0c3c454fb8722162407e819e9d032dd4a7d8b111c0a075474091491f1d427e1d7909eaa4300d4090551f8fa6067a91dc045247554761669118aa3700240088072aa331d0c305551784d20994a8ac03d249952dea5b8f32aa2700f401d830c8e7b03346ee473981ee36f22efc73d0bbe1ce2a88c38b048d543e0028122aa1b0c44020830eaa17003c00280a6a983006c00680a2a923169c1d781b4997300cc8f54229875e32e20d9c1b3037e08a2a18c06d01bd02ee1df80ba97bb164c24185730a0d02eea4880bb00aa06e2114c3430366424c0d983b905ba53045ca8229142e2af41d3943116222f74414833d21e52f765ec85a7172a0e9c8258cef036a2f745e854c1869a06cc1d994c097bb04b45ee55098d4a3de2a83c6c926a9541660a86ed1819383e1048e0eaa070a1c8a855018b7603040e086d52342467ca4454ff846a025c22654fd8fba1fcaa7dc2b71621078608c81e1062552f633694bca9f308d498e54f7839e073414a5385a3464e12a7ac44f225953ce186943b03cd53c631586a0a997532c3cc54ef85ba1d143a093aea2f71e448bd54ed8d9e1b4c30554eb82aa053c0105385852e4e140f88020a9d3164c82753d98f1e4f62587c2b7058a2c3a0d9c343036542ae2c990aaa9cf37a46ed81ff1bb153967348e77041636ba7c6cf8d29a54d7e2cb839d26bd538e3e99352a9c313542be54d387160f32a68c1ed065153263f9946d8fba05aa9f2d2b5073a06442cb922d106a1aa49f293a0a59f128c250844f259d517e1dd945e823b1d1c2ca811ca50750ec941830ca8c302b43559424a53b169c1d7904b208e4a72986c3bd261950ee186862f062150be3a68538836706cca188acb287608a4a1782d11e3950ee0d98b948f2716e43c94ae785ba4ee2565cacb15ce2c8a08ec11d209d06ce0d9839d28d9489694780d895cf0abc1528ae69d5702a473c4ca7a822092a0d9c1b314d929960f6832a83672994a18818d29c60f141c68acb16820e945888e0504563aac40b81b305aa329c40f82db28760d9ca699461299106ce532943116223814a718acb168208ac755881720960e941c6922517b2518413c81ed19862af40d983bd29c14896a188b1104563aac82589b3135e06343c58bb5103e2af416d85b928760d9c1b79051292a436c05680b729a24d4c93e819b0afe2f04078844909820c4c8359225215a00f4877523f898248faa71ce0b1729538609694989d570e4c3f1880b03363aac122543b87260c3c18881d301e250eaa6ec06b02dd531e0858310a8ab08ac122504f8a7a413aa1dd4c503353aae078943a9c170e5495f4a6594da382ca1894dd14ca515416a8b41298e3c74a308e9316220234735913b007600cc7558ddd02ce285aa2aca6513661d143a082dd22a21d8c1de9454a9bf44bc002913aa8c302b405988db15792996705943116222d04152946114ca0b54a69d0d31e5151865ec808d072653443a39460a9a30eb411582a50fc61fa440b87d1102209e406c81fd048929965ec80ad1c1653745a080b3157a16e4828836706e2225c3a38a650396002c874830c94cb1d1c056943116222d040598abd0b7241441d18377112e064c152808d0726534c53294d10fa620ac1e68b94a9a716e426094d307da450aa68c7470152166483494d11cf609dc3ca8e69064e39f2a6ec2291729536e22a9256a9b30eb4359827aa9af0ed482854d58b2611eaa69c5b926aa53463a287412749533e2dc9354a8df16e4872459b8756412c40b81b704f6166ca374a658726421453254cd876e506aa65d03711cd5326a3981ed04f1531e15982a5161d5316a0882449c170ec4a604e05962202345364df59c0a37d410a8e0aa98715d42b38500a9830e541ed54bf8456204412244e190ca1382a5ec65b0f0152e63f283ca9f53131c7b04f93899214562d285149f0b1624a5c41438286225a6fbcdf71f263ea470c4df79bee082c10b8f84914322a445054bb8b120e34a5cc0f7033d52de0ff8f10a96b014c02b8292a56f052497b4e03a56e0f626fbcdf703fe380a937c0f72695104e209926f007e098aa59c00d003e048aa58c3b507b5)) (q (ReplayFast.packedGroup 6 0x15e425145318b6214c2ac3c56b2b0d582e0318428ab97003c00280a2ab7319743054e6b8b421f8c3e9904b110a06dc06785c69cbb39acadc8db901a239729cfc03f081d3a569cf84288e7b1cf4ae58db901ae3a527e3ce1b085a38727e1cfc3085e3f1a7f1cfdb085e3f8a9f7c74527dd4f5e9eb840ca7df077431950158c1608cc9f74e13a02a384aaf3c59f21c138661c690e09c2738bcaf38e489c233864708842d1c2558262f78428ac0f15cc2b28502ac0b0e4c0cf5603837e0b42aced59d11cd337666e85c6a5b34b64441560186e20d9c1875375a6ea4302affcd1d117957f60378a00abf7172486e83ceabf3005c00480a6abef116c73955f581d2048aa07c39b04ca503c1344df79bee37f46918bf3041633b2a46c3a92199344ea468d12abe70fb4af8c56f0af2127288cc3952231531e2c28a5a8f270e6ca63830f0626074408f8792a98f0e6c05e80b70396076c89c93ed298d57be25984b914ad0b7e26882deabdb01b40b655eb88763fea573c19315cd5236a468219043a3502af4d40307a157961c681a0a02b5794801842f2029579e2168e38abcb10d421d8ff4970b160c2c08b84ab230b04ac855e39f7a385c1098f90a7b718ac353447988f24f6a791cddd1e46082c78755c38972570a922c67d0d2528e626a9244945f28e451782af145528e615d82a51471578632e9392abbf42a420587b50c5a0c4aaeec6210c4a0c3aad8d5b10819576e31190aeabb316045c755d7a09a534aaeac5850b06160452e53d7808a4f5aae9c393056a4992672c59f19c956c61ce8119007e06a29edd5b127b557461ce93ed06220c3c0e59402ab9f165c23d4c05864e301250fc08f143d4806207800b0c150b7e16f9200990b17dc642524585be49124a7c5ef129d573601c840eab4b0c0cad255cb8e7a032c0678de4ab9316142c18a60a96f52dc77d55c79e42083478044f1800e001406144e989e213a2ae2c4b316f9570e2598ba0ab8316dc9e483c3233e436a65ac39b196956fe2c2858114d156f63e9927cab7712ac55546298c52102aadcc0cb018e36baadbcd0304794f361c6838b14693a4e74993cd1ce603146f253cd819203346d7520780b23eb601b80769f371fbc0da4e939d2a39740698db88e7b3a4c39e8f1e849b168412681b49f1702440468a249f0f00dca114dfd85fe4f326fcc78d05ba481a6facdfd1f0e37e40ff82171be93e1e6fe821f041237d26fccdf904163e1a6fecdfd1f1607ec1098df49f173eb40fe8e229bfb3e6c7c582071bf956d60898103227156cead995b503fe085c70455b59bf6082c7c455b39f3e39240fe8fb2a7af0e6c01f804327ad2a26acb8a88ab6356c473980d11bc956c606a80d71b5d4f6e78f93db1bb956be21485fb09ad56b602d805d293156ae0fd8ef8ab53023c51755a78b062acaacdc2c12b35569685483050a09568e2c18b88ab433c5479882091ec5567e25c8ba0ab3b209c2e34a8994f20a94544559b85560adc56154538d361304a29559980b6014c0c3559785760abc53a55958b420e9cac9c5c70fde06daac8c2b714f1563e1d58c24ab1b0e94a698a84ab17160c2c08bb8ab130aec1e7535b8b420e9c9ad55878ae6129aac2c8270b91560e03684b9087d3a762ce85109d0b3a7471080c51d09560600880050251546639f95189e673bec94d8f32aaff48dc987914908fd55f60ea82b91f2d55ee1a3807caaf305240f8832eaaef452494f81a8aae304440d8533b8b2a4ceaaacc595035d551e04d810d035154ce66c839929620f0c2dd832321b539ae7358ddd018a3a4aa97c03700e5516e00b801101854f9e84982d685d74d241755331a1260b4a95ec1bf05a9474e056937a9c0b165c08695708f8316e4a2d41a38066060207dc18d01f61f040d149fd873e4f9a175c2eb17b1089e0ea82c500d60cec11342eb83662dd470282eb13fa0d2479c83371729471e2ca839f0136474a4fece0500f627f46f94f79872e0ed495e4e81876a48ba702c2eb21a52f760598cfe976b0eb45da42eb85d62c3e1cb92be87c316d48b642eb85d62c3c1f083c5279d203e1dc952e900b49fc987914903d64a7c5ee43e187c20bae17595588f8f075478646f7a6620f6a175c2eb0f8e2e5458881b303aa1bdc043908b1ef11f1e1758b1103aa06cc70286f79cfe452478642eb85d64c2c86942279d0209244078813100a1f1c11386f727013a0637686f3044e54cc9c04cd78762551a175c1b305d62dd2374ce6d22923bea175ce8117ae06cc5ca8e05068e4afc03e836905d6335c3748abc99af335c142937a85d729b450b80f506760baa740c1b316ea2c3c169878b036629b45888b95168208ac1d691c7068e3a02abac0ad2ac555ce2d892dcaae302740d5556f82b20702ab6c4d30af955ae3ad876525e5050e89c8143004143f632c90fcaad312bc070556784560e3c3db55658732482a9dec69b2779558e263939eaa7b02b4a9e55618ed214f43c14a658fe21fd43db881b05b6299413c4f798d4a3de45e08b110d062f5aaafc33927ba4aeaaaec17721b5556e24a88daaab306cc5ba54d18c561a7a3d2c3bd0b6e555436587a486c70d8c16d94d104f1200e40188aeaaaf1d84a9f55558b6e182c44986d10f49554e01d8120aaa31b2438d51cd8ac24732aa7c0170012029284fd04b208e427a633c2b318cd) (q (ReplayFast.packedGroup 6 0x1dc45188b9521262e743d38fa3205636446c781fb05e63edc5a9805724e928c6b1781d919620f2428a86230cde18943b6877117123a0c263962d14622e3c5a983f51f3a0bcc8044e838eae0f242568bd719620a7c30f86250ee23cca658c7730ee23cc25ebc7570ee61dc45eb82c51f792f5e3ab82c503b2145430f86250ee61db43b88f912bc63f347e781fb05e63e9c5a98057196247b457582431d0507663ab877105863c540ec8bd70ec63e3c58c4bd783b21d5c16187730ee23ef40ec87730eae0b0c3b8876317ae3e3e3d48fd09d9b12ecb2a41d98ee219bc3ab83c903b23e3c2ec82ea83b31dc43b986250cde187c31185150eae0f2416c81d91f2a0b5c7d28fef1f4607ec766803523d63eda766c6230eda1dc4805902b09b63b327d2c7570ee61dc43d48fa51e6128c603d86250ee61db4189817114613e968498bd69f2b3e543d48fa50f761d8c5eb4fa58f524f9c8cf8bd71c4e01c40c48a1c97af0cdc5eb8b7a9c4f123c7134f99a8f61fee77d8f1103fa377a3ddcfe11fb210bc71041d98ee21db43b9860d0c4a19bc31185150eae3c543dd82d705d658b40ec87a921262f3a0ecc6230c4a18347d1900b20563fbc01782f303b11eee2de87ad1fde131c19b84531f46402c815802f0f7507662ef87fb03b13e56b1c8e509f1f12dc3d690228f77100c3dd85de9e2b1dc433785150eae0b0c11d82d91e4138261218dea879314545c187710eda1dcc312875707920cdc70487a91fdd0f261e487a91c131d8c5d943c996be0b0c3a687690ec60b745d48e091766509c2d1833d075241b41e44e0986260b745008ba9176603c4a138fa51f8a168c9e68a5b174e4bc42c4951f11c5380ea00902e97af0b74a134a318ee61db431296010ee228c2457d59d25e11efe3d58bda8eaf1dc43b687730cde187c311851517321d5c312860d0f7e0cdc5bb83132c020b74a1388af02e228c65189498915f2e6458a82b505b2578a3dfcb990eae2ebc7ec8f990f7e388421796511fc11efe7f58fed1fb22e645d782c11f7a0b643df8bc5095e0fd47f28bcd2c5a131a3dfc23b005e114c13e88ad115e429c3df840303b2136426d82e91d8640ecac0475794320cf479845158cde18943b9876d0ee21d5c5d7806f0a2a01ec50c8e21067658dc5bb45158cde1db43ab8baf0ee21894311876907621d8c5e9932917b6168c5388515179a14147e2962d01e22ddc175839109721614b18819e8a2b1d5c3b6866f0ee21dcc31283b1265229c43b18bdb0ed22f4c2d18baf0e9a13247018bd725224b045188369157e0ca41d7812d0a29380e2c484b90b8622143e9937d29f62c545bb839723f128c61938a3103111d5e33087710c9a1db43b985f10c4a19bc30f86230eae0b140378e031e62382403d87631bf5382616292cb2c5a3824b1b8dfb2c920b4c1d993052b0206141938f1503f63c02713ce291c4a1b747134e0783f6381a704c3b725964a441cb93309c0738247014f339dfe407c8118fc903f61b747d89109204138263378773211d380e3b887730c4a19bc30f86230cc21db43ab82eb1c063ccc25d963516f61da41d88bd52652167453985850b8622143e994fb2c3e2f3c07885049bf737ec7288e4b2bc607ec36e8e091c9a0a1c36b4f3380de01ec6f34e038cde0bac3b887730f4e3fbc3b886250cde0bac3d38fa303f61dc43b687730c4a188c30f86610cde1d5c03782eb0f4e01f425d866f1ec237cc78d934f098d1d5e1628f331c06590457a8b5f03aa55f47ca8f8f0d060cec5d08a010eae1d8cb2bcbab0f4e2ecab21c5a10f4e171c86591c89e6758dc5af8f3300f62804035833b1bbd3cce7998b0f15e93cceb1b8b5f0476075416983b32652296c0468f332c86399a799d63716be075411d8189064e51ec79956559dfe38fc1098fe4aca7090c56b5651a33e0622b27ce0703f6387a4ffc06b00de27fab26c5730aca13fab25d4b100fa0e5c169564980f6591e1cb9292ac8b12e42598b9eab0356049965643ab9647b2b20c3952c020f62b1fd423094d33762cf8cdcac7b164c27f47fd8ffa100ab1dc76911794d3e3b491db0c46187c8c191091972522c9a74a31946247aab1ccfa304263fbaa87c0112a1d1d5e2c792cb05a658b4b1a85d507664afc2b693290906572c3ab91ed0315380e1cb8e02ac6f0e54b0083daac6b5804992562d8b1a58b2b19c19d2c6321bc2e1508f80fa0edc8479330ac5f1dc468851738b1e45cc2e8562d89fe15ac2ea562b8b0216749a59629a356170ab13c59103614f1e1cd8379278d589695d917d19dd54c6a9883ceac470af4a6952c985ba0d04964479f87821e7ab10c1d51dfd587e1c8819eac3b017485d4e959d2a12827e1c3ad19c93efe7e1843b086a3efaa39c34328e552b62c594ac8d53064435454f9873252c2a0ec10528391b3611b86cca3eb16348fa538b87224e2aa28c0b929f11b3e3679450a93f0dfc349867d06da09a2673c3af19cd4d662d39358a4cb0e4c932532380c64c8a6fec1910606527c6fe52d98b3e4b642e2561b8bea180c35355e187da0734af04e499c5e10dc7245619861e2234186561787260682a31c54508513f161a794629473040c51c4abb8b3e16842ce8aba9c2b3f0470a842f1f89585627b94d4ac2713d4188558f8166563ab08c3a719dd583e0309134a82f02cca0b560d8ade) (ReplayFast.packedGroup 6 0x1b8c5d849858be233123ecc5f100021e443c7878d03961f644d3860b15f226144dd8d9d0f2a26324ddc001186e1dec2f889bb1a2631347f2821f1a8526ee0068076930b072c3c787910c1600340f48af90be200041b7837d198a30dc4ff8985062226ec626cc0d1fca344a4c2c001186e0ba41818985000231324ffc001186e0d0c4ff4c4d99921b9c7f28c751a2e502c6964c378db626124ffc5f100ce344c4f2cfe5199126ee0be8078934f17c431588eb19921b6c66248eb80022eba465c20b1a151f66322874d0be210541f280010ade15d46c28d510a5e184c3ec862b0c5e361c6c586db0ce61c94335889f113a20fc42081c5084233f43c2831f192d1f6630980010f2215e43c7856f0ace1e342ba81cb0c161f646c382611fca1a7c61b8d1f08a600ac37388c1a41a0ffa3ecc6db0ce623ac4dd89a70e9e47822f8c5f10c4a00040e587d911821c5c68385fd0f1a0ddc1b788cb00d628043c8878f06ee0df41a493ae91970b5c94889ff11961acc468c06b1405232e03589e491831894440800107020ddc46083c921860a5459780670f1a232c5d882c500d6521c1a48a0291970aac69787951195230633688c09197343c1018d309183189400087910f1e072c4c5860a8fb318944408ccc8be317c431284150af215bc4408f87094d17c62f88c130ee2301a2f8c62500021e3460a8bb3110200963ca8c0e800317c4000923b24f21f648cb8cc08003009400088bf996e2f9c2178cb29103192c94248538af2159c23e826108f51f661b7856706fa15d43a38d150a0517c62f88cc48cc73f845ff842d17f517c60008025196e10d45f34025800200dc7d68025272e48ec2f88d691ace01ec02b8cf702fe082469b45f18002009491d8037272e3eb402b85f1085a33122f8cd5519ea359c8bb82091a690a4e2f890a8804b01ec7d680530ade005400087910af21e3c0e580250cc635a431282930c15198e7d6800100ae33dc1048d3702fe198a012cfad00ae00942168853066a08241b7837d19fa33d40be87d890a70dbc1be866302fe05f469a87d9a2d20c42331c0010ace15d46b38d3d24f20f7c66f4025804a33147d68053000215e42b78625110100967d680530ade00042bc8025198a0a4e32584a6804b0ddc1c08fad00a6015c14980150f221e3c0e5860b0c4a0774691907d2b35000600092071fd500069f392f10396198c6aa8631247642a49438d010dc230b42f88d95000218540128d988dc34bc40e58631250e199e68082031a4517c62bc8567185a17c424040018cc64bc49f38d55039618c49438d0124f242a491d8001004a199c6cc4025860a0092333c5750e6246741818025840e3502000c66325e24f9c6aa863110a630f40128fc90caa365c3708d950ce6072c9438d01038a15bc1f685670f2215e41c190fd1b3649e426c863524760ba47ec84f5190e3664392873b1182232c3d887d900da0002331d3e7087a199c334821d0cc6087c10588ab1a9a354468b8d3519ea3f943ba877b191222f46ac8d611abe09bc143850b0e4a356c3aa8673117e2342455c3ed0f2215e41c1856f0ace072c02292370c6248ec7e490a924f208ec94390fd05d2195422984d91fda33c46868d091a4a461c68588ab0e4a3132a8ac6730db61a22a78cd591fca345a7f5d3e725e2302c5fd923b24f23fac308874718213fae9f38bfb1f92195460781cb0c624a1c5f7927909b242a4229923b05d248dc11d92f1181654542f485eb1fd6300c3728c0709ea304439d88c511521a24a784febaa2a17ac9f38bfb039618c49438bef24f2136491d82e925e2302c7f588ab118e082439d8bf7060a3042a8ac1cb27ce2fec318928717de3f2432a8c0f0ade0fb42b387910af20e0c87e8c1325e2302c0e2927909b23f2431a923b05d2301c27a8c110e4a1cec46087b10ce653c66068205185a2fca7f5cfc90caa303c8548453246e08ec31892f118160e041b786e110a609a46068feb230d50065f7820517e54f9e998843b269d4f8e69d820919f54d3e9038be6a6633314978c1cb0c4a40aa138c271117943c601390f0a50f1e443c783ed2b7149d60158706a4d349e427b9612a3f301049345179885a1002847c04507020dbc8474da18c1e18446d086e11afd423e9438bfd04d140ae3c8878f07da54e2810c03d04ae44aa7f2c7151fc940261f690fc9fdf116c1ff4fed99f633d43708d049fcb1e447f24feb8f221b6436d8c0d1fcb0964a784fe1886a10ec6a44fd98c6245e27e7c7650a5d359e6b3842d1aa13f360b891309f931e443c781cb07d618c43054fbd9ad235542178c0a9f6f184c3088d5e9f63015c7d64fa58b9e14727d1c7ab25e13e761a6951c9f2b0e640d44423809e143c2114f8f86064522799d4e7042e082c77b4f1586f254b2766c58f22b93a0e1cb82cf07b9389e1d282b1079a0d5413d4dfb8d6643326c7c3a70b4243821e4c3c90c9a19c2658c3b70f4131a62d783b521b52f5e2248c688ffb186c3fe4a31807a095c0f385ef280d1eee18295148eaf015401a850886f70dec1ba83288be3095c91b451584ae4f8a0ecc3c90eae1454311861f0c4a1dcc3b881d9146217c476687bb233e389c038818913ed17c65188bd7053e0f243ab861f0cde18943b9864d0ee21d8c2f8806f1bf528c6337851517ae0b6416b81d919621d5c312876d0c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x44758d95188248d4810862f18ca107c02548478046214c20a85790ade1bec6ca8c4113fe310a37ac9850d6a008c42988c10df6211c6ca88cb1a461bd45e248cb8df6365430b8001186e34044519021146230f2423c8c10046214c0008b9f130a23044238c370046214c37d84150af215bc3778d05041630347c3849e908f008c4c28415108e232c61748c1930a008c429898d118209844758c3d185630bc60b4c43804610542bc856f093e30be4708bb9007a30bc676821d28462fba617c03d04160814a118bf29773309c1028c22918326344c2802310a610542bc856f0e4623045dc8c2b185e4084611820b1f0e2f7a617c38106ee314460b820904ae315c8a48dfd015130ae20a85790ade33825dcc4150af215bc61e89ff807a095c895849e931b1b644c286b50046105400085790ade27fc460898d1b2a340430b8a3180a21be24c6c6b5000226324ffc6b50db203244c2802310a6000431588eb131a348c4ff8c6311c234024ffc6b50046214c2b38575040608046058d4107be26ec6cc8507190e136c5dc498d8c76184c66548cb81aa32a237dc79129a11ad60118853082a1e4437d8d550c4a232c35a8d5891971bec6aa80231a9a10543c885790ade1e3446586d90dbe1bd46ad8d170c961b5c145849e9197232c4c2c415004657c2465c8cb0cfa1bec6aa862500463534429879107021e3c1b781cb0c96182c00681e7130a30bc13484590e1a26524c2c6fb1aaa18940e5878f0f22192c305800d03d2079c4708cf515f2008c42983810ace48d468b820317f654bc82e940e9197008c451c415108f15e489946fb8046353442980010c76232c62c804b108e228c37d8d1711d6480c6ac48eb8f2218ac12c86a68df7000410d821d0df634d45fd83df1f6e19aa465c023082a3e1c5fd820b19ea2384af8404b80964692460c8e1093d210e32595f090834434af847d984ae455239ac10f01511c160118cba8df300ac7f746b58d3e1c14af845f1860a530c3a54023930a008c656821f04122f9c7d88ca2804b196c3ec40238046009466844218dda36aa012c7750049107e7db863b22e1009601185f11b0a363431d80250ede362c6a88d850c2600046c8841f19061004846889f0cd61bb437c8d871fca347a20fcd85000226ec3158d87008f1bb45d740259b0a0094603820b064233f2012cd510002159c2ba803707be13fc6c58047004a320a023c6d90c26210a012c30302f6546c0934023804a008c0238cb30ef61b6432285f10002108492881790d6a184c39a84d923f2230460888cb113a210420f48cb8db2230e000866a883f191420f48c18c261b6432284db0cd62274420841f17c51cd635a85f10db21084928877b0c8a1cd2421d20d08011cd6000831f0e6a232c60847358c261c94461866a8d6b17c436c842102f249443bd8d991816186439286b5107a231c39a84d909b647e464346b58c320004200917f190e13648fc4421998a000432286130cd622744208421191d011e01186d90c8a17c40008d851aa2184c0238c9722e21082023c0230db217c46c28025008e301c105831f19f9009666089851086008c36c86450be200043098025118219ac44f889d211a21044588421192249445fb8d13004e082c7f2870f0e0e33c46a18d4508b61ad4615826f1461230636c86450002087c335889d108210844608be6804b184c36c8645000223ac10f866b113a210421088c11a261c3c0128c1491d7184c36c86450002351c3ca866b1a8a227438788411a2610849288c909183494464748438be2355469a821f04122fec7d88cf48fb3081c6804047806e354430986450002159c2ba83df09fe362c335889f113a423442091790842320c64b83031f99008e4c280230fb219140008791008e36246ad86131086367c130862b1fca1a7c6218d2b08a600ac37c88c09087184c32280010dda19ac44e884108423264928841f181d011e3228001092a011c4218847211a228c475898d0df219ac3078c4c931b12540238843211a23ac42388a30c8a00044c68c470cd6082410586ed134e27fc69348eb80021e44130862b1fca1a7c47584530df2309c93a8d16808f000421091a5008e012c62f8be124a23122626cc651ab2012c3099212988f00043c8898d188e345c62a804b234a210c423908d114619ac3768d2704c218ac34f8c2708a649d2623c0011fca30dc6288d0500961bb49094c378f221e3414394ae93ff3f946c391771a85269e6068fe517e52636309860f29e1008e3ec86450be200046ce8d911b4e358c309898d1b46008c69886f10cd622744208495234a012c6354023931a368c3c8878d004617bc36b82871a1e08241058d4722ee3052011c001004648d4623845b0e0e20dc42084211936269c4ff946b1a1d27fe104820b1a8e434460a49a78f221e3c0068037221a30541058d0e8047008c01581e704ae311a4c6c2611fca311c69880c7092a31aa3ecc9850fb21b9c36d86e31a623f946d147d98be21f642f789850c8a1d34000878d131a3edc3c0866b113e42344dd89a71b52358c8bc8c8a9377010492c498d882a17c43ec85ef130a26343a686ab0cbe1914000879106161dec4dd8d631916184c016866b113e2274846884107fe10842298c9b0d3e01846d1845b188e47b4a4049bb8f1a269e3ca8bda931b00043c68d910f2a) (ReplayFast.packedGroup 6 0x467220fc9bb0a050c86033838107060ddc689821d1bed0c0625495f08483019c33e84a9004648ec31883810af20e0c1b7837706fa072c85492790526585427a831104824bc494380d71bed090625495f100463f2432b864b0097107c6624023809612a43438301191201942f1868725e2008c025824101ae348a120c1cb0d0e0c04943860d04824bc40118067009600043778cb321e2423444f821d1a260c8469786390cd50c06011868725e20c04333841f8416328a180c3010d0e4bc4011804b0952214c06680d318c6408461e430180460c041058cf48603012c1208023000243c4846889f0416087c67892030c7234343ba8cfc84e7082c68242418d0e4bc4011804b0952214c2bc824111d636541058d051912197403288e9050a3a52120c2410d0e4bc401181cb1a46349c105862b250e33b2120c68725e20fb4011804b0952214c3c781cb043a080c6ca8d010df61ad432e92f28047012c2548853004600040e582410c4a4bc46a482731ad61154af887910f1e192c4bf860a84e7008c9788d490c4a012c254885300021e443c7878d0396098420f8c311ada115c6b9897f0c16193456c8d708483008c65b8241060209ca2f2c20517dd0c062f28cc907da012c25488530f221e3c0e5862b11d64a1c30586550601179602584a910a6072c2f28d590c5623ac9438d17040a33d22f2c0010c6e012c37286130cd6227c846919b0952214c0e58cc904c218ac4759287177109ce12083ed009612a442980010f220e043c78377039636546aa82610c5623ac61e92870c16348c22b8d010caa365c14a82731655090690382408bc723a4142960c860334241028d2a84830c041f6804b00021e443c781cb1816303c5fd860f0dde195422a860b0c5e30441208bdf0bc6480c44f911d20ee179c2f28bef040a2fcc12b914905d21cda2f2c06511d223845f980cf17c1178e605863d0c722fbc609806511d20c84689424188aa1bbc307919b10764234454889f0cd6178c31e868917de090403288e917e50c060258001240e302c5fd863706022fcc36f8bdf0bca466a36fc04b0d5612a442990212c190c06025920717f6115436f86ab0cfa0c022f2d08d0bc917c65fa88a12a29179644f9202860312a44298001053e1c745cf404b8046012c18085e50be21bc46b445f18c4a4bc45ff88810dd635b22f2c3010096179401180010f221e3c2b3857503961b9c6a48d6907c6185c312870524b617c463e85071ade100426d88370e6a269430547358c6a192c32686511ada35c467b86730e4a07143d84705804634dc3828d0704323462382cd370ca2081c67b46e7a5e23314180c3010dce012a284c0550a111b9e0118cb7091e3332180c04b0dce1a1c180934f043e32b2180c6870e0a18dc2f286db0ce6183c0008735113e227484688b1195217c4180884717f6304437c840117be1f645f1430186023222423c5f1211a17943078001041633d468586f90802308c63987d984ae3e3a2f8c78f0c5e0c2c2f847358bca183c4614705a40e1bae01b86ab0af215bcb1f46e78d0e08749a74687804632da2f2c02300021a1c6a48d6b0c563f9468c86eb1ad21c145ff803703d20ba439a8d6d0dce086c69b83df060635bc2f28c7c8e6b098461886eb1ad23f9468c80c718b623841028cf68e0b1bac6b48fe50deb087468c46eb9fca346431587110dd62ffc10190c319ed1bae68c800107020ddc01b91eb110233dc6b6829504e62cb43758d728d0f072c97886871b2a18ac7f292871a46340410186f1a40e302a343c9e507020ddc3438ca9040a328a343d0991911012e01181cb10a635949788d77009635ec31588eb250e077e68d820519f5012e025823b1a9a008c6b292f11aee184c00088a303be34ec0118d6525e21bd46bb41df804635949788d770e0a35fc025823b1a9a184c00081df19f601941908d810e4a18e43438d7d11d2346c378866b113a23343aa850b234d1a1e309868683bf008c6b287051afe012c6a6873503be211c3ec48a39afa1a1e33986db17ea1a1c44f4847a5e235dc1058c0300b205ec03947d98e6a077c9788d770c7a184c1f68001070215e41be857503963204200908d113e19ac5fa86f11afa082c68d8c030936095c02c808521a2485a39ad2f11aee18f40e2861307c60fb400087910af21e3c1c1856f0ace072c87e89bb0c16360464086550e4a10048208d7c8e0b008c6b292f11aee1e3c0e5862f06164a1c9f185f18ef617c2025c8530002012c61a86b51af6353422d8ba08deb086c10f82091a36300c8848cfa8d6b1e449ed404b804635949788d771a9a0004130803d229235ec0f382e90c5e35fc0258303190217943768d828097008c6b292f11aee214c02545e58c2610046bc908d0bca4852025c03d03ce45241b7837d1a7650ec10f821b1806346c39a87d880471c1435a802310a6105400087910af21e3c2b7878d0396261402586250c962be4305800d248207a420f86f50dae127c470828b0182211c6938d05040608046068d43069e01ca423c3770f1a11544cf899512621bcc82446f587020dbc38682690dea11544bf46f58e1a00342b38d27114623846828203181a222c82e9124883f1e44627404b8d6a1bd422a8457009636541308c3c8097012c4c286b50dea115c621404b930a1ad437a845508ae211c36c802310a6)) (q (ReplayFast.packedGroup 6 0x2562475c3ed07d623aa331c6631f792fce2fe86030dae06fc4d984a90d56115c2e48883208e24e498f89c097c300041c0836f059209925efc3ef07d6165c050847c97bb0fb41f785b90182127a308c2c90c212ee698f893887af0e641eb4b9f82ce3a9a596c2c701bd23062c288c096575844826894a935b05744d681331d1d27fe2c2838d1b1d2466b1894fa863b0c7432e441f876e4ca218ec54b063a24543c685bd0b6e107c4ff8b2d098e22c448c89ad0b3a2cac2e149198b0a160448c4b2d8b6e0fb400a83ef0036440c24e4b2b9106412c59593c112712cae3b191a112c527fe46d80ab092a27fc48a841f0b6e0f0caae89a713152b6625e9644934f0fb41f589a71ffa10b4518c4351c5927fe3b88cd893cb0fb41f58f4b1e7a10bc6f249a787da0fac7f981c9201d24562db8914863b151418e499f8fde58424c6c2b529a5245699c83ed002a0fbc00d8914930b43741e5493fa6fa2552498d5bd1109245636284a71986030a475cc6f17c923461e190e29133161444c48cd83fa3bfa465c2b7055624fa461c583133523062e1886f27151fbe3f785c2916306442cb906891570eacb1248a387562f72450d04b282d227691680a72635214e3a3854b2765211e334870290870e941e3484180e205ba41dc3f51d5d1f5e3eb8fe31c451ff68be94fa8f630e543d847d985ba0ef469947d79f8e10d421d8fd48f7710bc6f447b185ba0cfc18847358556258a382c4ab13151bee16e833f07620ca237cc3b526211bd643785c88de30eb496c46ef99aa334c83446eb877a51ca373c4b30b8d1b962cf8fa28dc303dcb1946df8d0639e235ac015001a448c11e4689892a1762343c2c9210d199e03b8df48cbf1d2c3c4465d8842262a32dc21103f23eca32cc015001a01e2329c3b524ed18e61a591188c230ecc883460d8b5e17c62c885d48bcf125480345e58ac20f42210c00d002a01dc21045e3a356137a211c6450845177e01787fc89eb17d42fe867088ab11544dc4457937226cc22ac7a713810c762d9831c88430fb41f58f3f1e9a10bc6f3441f897a26e2201c58f270503fe2d580fe880316ac2be43f1832224521efc3ed1eae0f7c00a800d085e01dc6f943df87d63d220e4c43b2935071e0e381c90f6d0c861ca8f9c84fb09f47b04293874e0a4a18ec3ed07e22fe218cc08f25490c163f3886709bd0c061d483ca85270cf41e5427d99a617342e78cd520d109ce26d840284c30c7418c424189b6100417a87d683bf0e6498141178b5e175206bcfbf1c2101461cc91d6808f185c37c40258a961412011c42b00a2536a000c023247600043a392788003008c00080250c6226ec2b385750a06498a012c02324f2008c91d836f06fa0c4408b80011f9201ec023802501ae42dc03d821f00463f2432d820917dd035e1b7837d0622045c03d802517ee42dc32d820b19e1011e011923b06de0df4188811700f600047e48d3d180e19441038cfc804b35046058025216d0006011923b06de0df4934800101ae32ea000c1df00463f24023879107d61e3c318910d24760c1431a82e9008a00045fe927909b209046cf8da71b4a183c376866b223e177a120c0232152114c0228bfd03be3f24023865b0c6a48dc11d800104823ddc210860f2a2a228433542418002008c91d83050f220fac3c78631008e44347e4865b008a2ff47d882412152114c93c81df246e08ec3c682611b52368c30885f084c31e542a588d084831e3460a8c13181e1e545d941df80463f2402386511989011e06b80231f9248dc023908f03be115c6bb41df81ae008c91b8047211e077a023c023053e30b43be8cc50bc642a4229804722ee008c7e48635246e08ec00089a72a0a183c33588a104f9011e011923b060a1dd43be8cc5185a0cd406b8fc907e6011c32f8da1041634146848d0f0dba22aa023c0230efa331461682730efa33142f1870f000209040238d0e84831df41058cc481af008c91d836f06fa035c130824122d213dc8bb83108483008c7e482410cb212a422a4241852609841208661004642dc91d429384c2035c01186310ace15d41ef841e84c3008c318910101ad090606b9331004648ec022927904c212a42bc856f0526045c120429386de0df43a3831084c312a401192792152035c9988631008a15e42b7857507be26ec8ce817f0483441403c40d78482008c06b826105260c0497886e1185a3652180c0231f9235ac6b48c2d0ca234641018cf68527098401180d704820a4c6b58c2d0de90a4e25480230526008c91d8261039618c494386610641098601180d7048218c40e58c0d17fe30b4978860c81af179c20a84a90f22008c1f5878f0c6221040118fc90602035c20a84a91086302a06bc24101ae034c6938261184d0c06330802324760c84a0042418952008c7e486310af215bc0e582410bce13d41808c0b17e6183424e86570bc918365f98c0b250e1792180c023246e19f41c0836f0bce09a42548301240e008c7e4923b008a0fac2bc856f06fa15d40e5849f0da6014c04080c300e642b4ada91cf01dd0c06903830089eb008c2548fc908af4bc442144558ca657c2120c24100ce19f425480231f92115c2f386e109ea11522f3c4a90bc70a4c01144f58c960c0222bc24100ce19f4254866108ab008c31885790ace15d485492790526120468987bb1376) (q (ReplayFast.packedGroup 6 0xb748319413032e527ca8980212b5a54d236bc4252369197632681d90ce119660ea824889eb3b446ef81611d590ad615a82c315fd08f60068aef04790fc600487da863b3c8c18e8de904063c5a18ec21d040a376a148c3372b11035e44180ad27d1003614889b3001a0c7406b43ef81e240ba1f6c34124950f7e14f8335101d09f616083ce81af035c4c541c38a1e3d32017c1c30c3600bc97a40ff87124ba206bc291136623ac4e087ab07bd006e16e929c802b219c42d400d803603fc00689b3269220ea006c015001a035c2b3856f00ea1c2206bc65d01ae0fb42d588cb20d2064432c86fd0dae13d44c183f1188a23f207fc3ef1366197413e83ef1366035c07f48c3858e1c0a44ec4bd058e57ea1f7c01b12f60fbc1d4889d12aa0aeca698831104e26542e4489d8582256c4908909276220c44138d930b92227446149678b0a364c86e830092c712f42e4495b91d64d244e083a90b3e0e342c282c121bd25669028884928f0e244a3494d853e0a624a3c339079524fe1a1929c92734d6c8a3827525b123ae00d897a81ff12a407f48cb8b9e176a180c38d060122fe2b3856f0bad115e3d38dfa8037006c22b48b1875e4dac67746f78f4e1bda44ec4a917bd007e1d8801e8e6b0cfc85947058b3e4b9a37bc3ad1bf51bbe78c8f7b04ee3a5a303c3b51d05006e00d8603859e0e5c66b44558b3e1b9a0fbd3670b85079e078819e8037006c0f381f709520a444d98909124225542c29353011a10863f487d127010fbe9a489c085170e4c7c2401f867e495200dc1f7051613040f384550516003400d80a7003e0a441cc80d707da00541f7898b0842153c2d884a72606030a00fc399003e003437c81271f290a2e303829103ce1154145860311611a9e1a681268c0f0a4426381f68c0716c42a7865c88ab11542ca839900364f822fac3af19dd11ce03582b719fd115622a845781ae435c23989b888ab13040fb428f80ee51ea0f3c1f706a20a3c96587170bea00340f380150d4d0a3e22a934903ee12a414889b308ae27042cf828e88ab07dc00685f503ce4d249b086070c061d2c22a83511f023c341ef8f3905e6259a22ac351052226cc00a800d08aa4b2c38b86a780ee453a301c00d003622721f5c6f700f90a3e490858526da24fa0fbc6a703ee180c2fa83ef07d60a3c06b83ed0bb51a9e35381f701ae0fb400683eb0036028c91446a7931610840fb83ef07d6165c1cc95cf0d4e005445f46a7852226cc25c842107da0fac4d387130efa3854a8e88ca8bfb0e6491141f7852226cc38283ed002a00341f581f72c3640447ff80770bfa10bc72145fd92fe251c006801b014e3a2a0fbc1f7002a00344c58077134d07de33e80d703ee1c7c2fe41f78bfa00342fa81e71dfe005400f801b059a07dc03b898b084201bc3be964e88e70a4422b428b8cba15bc2b3878d05221cd414588eb08ae1bba145c36f06ee0f7435387350ace0fbc1f5828b1272120c23994c09273180c2fa87150d4111ce2b3908908e63322145c3ef07d61a9c2b3867d090653041b78015051622fe8c683d085170fac1f6828a8d4f22fc39a829107da00341f586a711d6508c14548eb86de0ddc38b83dc8d4f180c2fa86a70f1a115c2fe8da2917f15bc06b894c8e6b035caf9470b87022562148c0d70cba0fb41f782910b9e489a331c431087a38aa148c65d0cc6173414886590e13262c36bc3ed07d622fc47590688cc7035c07f44f58cba007c006854d0a8e048a145c6631315035e06b89b309ea16ac4c580d713661b5c2c8819120d2175c14583ed002a00341f5870b00ea198a37ec5470cb91b5e06b89b30dae163c8ae828a8daf13d406b89b30cba151ca5983eb1242266c48489a50dae262a27ac0d713660a462a6865c81af2794461828b01ae1cd44ad8bb90b3e1bf206bc28b0d9226b44ad859f13ca0a2c06b92cb06a20b3ca7c896313362554873893881af279400d800d014a0a2c5dc80d7002a0fac27a80c321d61c2414849ad89ea2ee406b83ed003e00541f7801b121224e45fa80c312c6127c05985b113592fd6364828a89eb0ed45dc80d713ca0a2c741800d0036029c30185f50d4e13d237ec6fd0b8d2fce1a2907e97bb1eaca464bb993ca1c16382899a922b4f54b084735922a20ea37ec28b0d56220c82386fc8e1f1bd49c540d78516262c387870b07da005400683eb00ee1b2439a80d693cb0a2c260899513160054006807713c926e61ef898a932b12e44c5495b851624544e0483b93821eac4bd46fd8f320ea41d686c912b51b5e07b883a8d6b0e9cb1145fd93722554341899a89eb0fac148c2911335124e1d283cc88070e5c164919285174d2414542919e7a57dc7ae428f8d4211ea145c9b909ea17f430186d709262f742fa83ed07de1ad42d5858f0806127c33e8291051e0a2c34990690d4226545dc86fd12712ee600083ed07d6346466d8d1724f633b237ec6fd209227024cac00119f64e7468d46b58bfa180c36b849317ba1aac4d989c1097a1e9c2e48883208e2ee227ac4930cba1ad427a8015001a153403a898b134e12bc25d899492b3000413246b59366230c22b85fd0c061b5c2498bdd0d5624e44e083af25b1124e32e849317e612fc2e785fd0bea0fb41f5898b0d6a41a44ac86710cc5256600a800d0a9a01d235ac5fd0bea0fb41f586b52472) (ReplayFast.packedGroup 6 0x3af435089bc8c0b18143fd801d0bfe002c09088f111f22682302c5410c0a23c247cc2d11d6923c648285ff8016004c03b85ff039a072c46645ffa5de17fc2fb867091db17fc2fb81cd0016004c0e580770ce2233679994e71e2e07f478148038bfe17dc0e681cb1e1a3c6c0ff81f91eea48e479447fb8b564aaa350c7a91369190e1d383a9127518160af896b0c0a25dc49a89a9071218561d396110a13412c41484fb85820f1a1eac58d0a8e1742168c0f701f22432147c14d231509563db8c7a839f16ccaab4177801600740e881cb061e0c343a3812280e707340e88769065501a60518e6c804701cc0118069066a0d1c4a182c11a36347c49281cf11e201ac4ab4069839a002c00981cb003201a405180a70b2e05dc65694b70ff63464147825523b213ec97f41778016006405180a7039a004c0e5947b02ee222c4a1922d066e2502147c19107a905de1d893048047008c03981cd001607440e58019056e01a405180a70322165c0bd817707620e648f9832920ea1424a3d8cac82f7345468c4177839a074416891370016073400981cb051e073400981cb0ff6222c0bb8f3080d307340e58e671cd207ec736402380e617fc2fb81cd0016004c0e58069183a399c7348c1b056e346c0ff81fd1a460b6473b8daf2462476491c87131ce239bc73980231cf101a60058019068e029c22986a10026072c15b8d1b05b205ec03488cd1bb101a60e581cd1dee1b64034820b1e061c4c38687791e0a3c1c78486150c8619cc0f788030d0905ee0058019014605ec1ce81d512d523361a4888a82f7002c00c80a3068e029c2cb81910bfe17dc0e680130c1207440e583d1056e346c16883b915fe327c65181fd17ce05ec44546a1868e09bc15282d11a351816482896b067225da039cd1700e50f561d8839920e901ce4a882b71a36254430285f7039a072c0398efb296e090c79a87130d4101ce0e681cb00e60d1416c83d51a4a034c46687170e2a3ccc7b782431e0523360e681cb119a3c4a1eac00b002601da039c0910016004c03988f907620f54476806b17ce2f9483a48ed810e23b484588fe91f3002c009807305b23494037806b11f134960e681cb29ce37643898e089a470ec41ea907492af07340e5800b002601cca7382d90e1a37cc8a887731bda255c3ca8df0839f0a7c0e681cf06820d144a082d105b2250c1dc83a707120f1c414904b0d920a7405682292126255a68fc3bb0692064c005801300e623c40358be720ea0f54b014d1b839a3c3c0e58ef90016004c0fe80771bb934660e681cb1df63c440fc8f1c9a2f002c00981cb039a0a3a68ac1cd039656ac78748ed91da02344784d138122023c51b4d0f80b6018c8e04d0d9a1a374c77181671d4934366868dc302ca3b02686c16302c2387a685c00f000a0292684c85321523f12682c2dd06820c42680d2ab0e9533f62c580f710760fd43f487e710ba219c22e855d09bd33ee1d382af27fa505a67bc3bf20b533d625c85c899e3160c2598d8e99db04cc1264ce18d561282643c3bf190d337e1fa843e99b71b542314ccda6ce037a665c4a922b533262d584bf0bad32ce1cc8591252a32cc1e84cc58b723306828949513c932de2ce8c58996b13540a885329887005c0088c42996731a4639939499631684a0b4ca7811a329c9be4ca9871a0234a1e961699371eac4a34c818f56320264cc22f012a02e498e4c97869e0612610c5ad1961140e2818c2109fd32460b787e10795322e096904b0b951e762d9879c990f16bc82d800d21b5320ea6481b499030ea46724c7d8b224c02368c1331f251b2e36886cb0c1531d63b4814d293931ce040803b001931be8288c6b86ce06ba632c5f906860b742fd85ef1359318e15d93dd26a5317e3b191808cef19dc32a860a819b3d7c74b80cd1be1317606c90310341316e23f81eb1dfd31662c085c498af169c62b447d88fa0eec82d4c57875e412c82382290f3202b4355911698ab0df41b78001061a1d2a628c5a923a1313e9558547205931362d08f9b0b8531263d6824c801b00348294051801a0142623c00d2401311600695e898870034ae84c41801a32d261ec00d202930de00693ec8f2700343c94c35801a56d2618c00d280530be0069518985b0034a754143801a050a615c00d239d309e006955498470034ab547a5801a1e9260bc00d29493056006938498270034a774c11801a53b2607c00d27c92ffe00692ce97fb00349d24bf9801a31725fbc00d291d2fd6006945897bf00348d14bb9801a44e205ac00d01692bfe006921a95df00349fb467b801a19ea4f2c00d23ad224e0068892938300348c749b9801a354a4d9c00d25e526b600693ae8d7b003435e49a7801a4ea24d2c00d2711266e0069094932b00349c9498b801a425a4c1c00d2235182e006860a8043003401044fb8e2613ea4bfc5b318c125ee1a190b292b713dc0b990b092ab00e42064921a43a0cb2484cb6915be1a0c5bb45758ade15d418f8533117923f60008c9e88fb00342c885ab016e11f41bb836f21b620d482983d088fb003425f84490b2206442d5857d08fa027489c84ef81d241ac1b383d088fb16440c8848108fa13bc81a48eb874e0e342c281a10fa639aca1c48cb86722caa42dc4cd0a7613fa41dc0f703391f6e24084ef21dd1c2616384bd21c11bf600683b9045e)))) (q (q (ReplayFast.packedGroup 6 0xb47b9852322ee3cdc13882e3004200dc10a8f0a80f300b47b98209009b3cdc8bb8f6a805b032478c802d1e16357c0fd8f36805b3dac3be80cd1be23dac9288edd00f23aec07280451e8e00b40268f3702c609046ad4079819a37c47b5817d00f501367b580cd1be203447858037009a3d5402c864f28c601e2026c0c91e321df479b80cd1be2034478592511dba0134945823b006e18940228f47085619247af888128463dec37781ef1002229c1008f270a2a352c73e8f831eee116c30b86dd230d03463be8f37019207ec78c40cd9aca34b4064c0c91be203340bf8f0a819b03246f88ccf019a3c9c06880cb1cfa3a5c01e805d1a5503360648df12306080a064c0cd1d7619446678d251e1632e473e82051d2e08640648f5e843301147a38ba31eee116c1218219018e3c9a10cc0451e8e01ec91c83490c423cdc7bf82f109b6177a102ccb91cfa01147a38ccf1a4a3c2c30d8651019a3aec8c188e11e4e3dec06a8f5f17463ddc22d887f115a3dac853877704e63dfa0bfc2131ac903366af817f040a03340bf8df11e6e194410982191e16341c793420582fe37c479b961d199e334410982191e163c9c0209241272e0a0c17e905e82ff00d48f540538c46010c207404580a63dcc0228f37043e08246f883d31e31019631d80651ea901167b582051e4e333c10d8f1902fe37c431b8f0b008a18c4127923500ba39f40628e968c6f086c78c8f6b02fe37c402982171ee505fe01c817f2371086e7b580531ee6082c8bb8df080cb18f431b8f191ef60194474420f84363462102c2051e16014c1088f72840b083c6f88fb100a63dcc1028f18841f014c10e8f72819f2fa445e4053841e3c9c0298e97019e3d7c92e80c71cf90f4e01c91ea819f014c1078f27019e3a5a107c0530c46333c6688f6b07a6083c6f88bf119c5083e0298f6b041e0f4e3be8f3707a637c49cc86511a5b081c78c43d38c4644042a5807a841f019c06642039d2e14540628e7c80a7083c002805300ba37c478c8d631e16080c1e94d19a4a63cda107cccf041e3c2c6968f19008a35846f88d6907a73c9c92093970a2a39f466782071e6e034c68c83d31ebd35a61078f0b1ac237c46678d2d04063c626b3c7470f05083e6b18f1923063c9c10791d91be135966af8f369ac735840fe8df09ac3014c8ec4d5f8efa3daa6adc7771efd354e3ae82e5065935462678bd69a9b0764a914d49859641ca635c1bb037215846354d47881e42bc235846509ce15f209cc0e502c604e26a2c7ab13ed350e9c58d4190de348269ec38d21bd34ee3b4916e9a6f152c8a883490ec61ae435f8c2f0f0534d676181611c4130561dc8c1498270d0c6094d238546348a62ac78f18a9232e1c488ca9077162441d46f9872a1be2139c02d04e5072621b81c89a670dc478a4d1b91c2346a697c5a121cd34b600091dc9a57000491e4d278f4e1c12147c349051d314629d8c50996b16d465a4c438012310a39ac3b10e69216e2c6885a8fb30d0c3ec4aef86e62bba692c00124851c2e1b7870a97d71a549e1436380022faa07dc39301f50d6e1ad8362935b0ee44d64c15a9ee3052609c3b918252ffe2d88bfe9a470e947c64d1f8c524f5a622c39d1889346e32b9374987b2ff461e4c27877a309a68cc0012149345e048944e8cf70d0c33d424f8002093a68ad2b52b6133261a4954a95df0e045774cad85ca1cba64fc5b12a0d31ee08889fc983b0e9c4c64c1b876e438a5f7c191137b33545f449b5845e4ef2168c2a505a126a67e2923710a526164c285c493430b8c09f913684eb08a413a931e92d710a42504969a34e450a4afd0711e31255e1c683a70b4227fc1e680c927f5254604782d092870e347014941855e0b4248ec3a9123924d61c88c3a923b1eacaf34905896a512ca2348a189ce442a344c4bd08ad190e1c48cf085a332c4059906e82ef0d24a944073871a162c0cf40198d12190c00c83c505a205dc1b380728d130f141a182d08c8700641e281cd05a20d3c1474509862a1dec18640698a9a1a2200ccc5f003201a419e890480d3006448e81cb078a0b447e2854d066a0e340e681d1135226f44d085a307521624960893500d214241b38329025a3e4a284c3a9078a0b441c681d103960c34078819f0fc6412c82381b723921e6c05687a90d5633e44da4019923a00649608643078a0b441c689a9137a24d42d18509025a072c7e289a10b120d3c0e681d1293244dc1b3895f061a03c40cf88a10fc5142628481b480d3168c0e681d103961d34197832b025a0d9c0da830d0fe203c4a8f4019878a0b441a183c505a205dc1cd8951123a0f1416881770736002c00c808d00d124ee0ff8bee924b0a8c1e3490d882a04b428948ff8b3e1e6247cc7ab137923c6046819a841b1e5413d41f99f1208147cf417b839a002c00988f103f23c3c0bd81fd06a201e46ee41f9839a002c00981f9041a083c6ed8f1106a201e2478c1cb039a002c0098ef71df2080c6ec92cb00f11a8692283848c0b163c6644467881e1402168c2d10bee002c2ff92ed0a8e42bc00e81270c121d2c0098075130e119c036890488cf072c6f08dbd229637bc26d896885a30b442d58591256606442ff800b003a182495585d7024e226c26b83d106de0e7c233857c85a318142d792ab0bfe519c00e800b024223c44d082d112ee) (q (ReplayFast.packedGroup 6 0x644005444f81a216c42ca81910a7a1334297800b884e3354896844f08a2002a350c3e707d2208a344c4bf11b919eea5c819a8cef017c85a44ef8b5e0e0486d400d8b7211242cb826d09de0ddc1b790db001a0f42277c19109de15f2333c58308a919361c5891c8c9312fc8a1463d83662d6a090c0210242049c04a95588c7740ec2634637873e06ba313c37120f1186e2d584bf2361185e3d3860b897a4dba304c6090c16271c07e89fa8c1703d407c8a588c13290c4f780f716ad00de32681d92471002e00580368bff002c66245f7801634da2f2c00b18e5177e00586768ba7002c365457b8016321a2bcc00b18c915d60058cc088fb002c23e4569801632ca28ac00b0df90036005800c80a3002c02844ff801640aa23cc00b1889116e0058c3c8823002c61a4409801630c21e9c00b185d0e8600590088703002c61641438016050a1bfc00b18550c960058c2685ff002c61142fd80161e9217dc00b182d0be60058c12852b002c608428d8016303a144c00b17f90a0e0058bf88503002c5fb427f80162fd2138c00b17bd09b60058bb8816b002c05a4261801619ea12bc00b13c9093e00588928487002c4e04241801626ca11cc00b135908de00586bc843b002c4d3421b801633a210cc00b13490846005899a841f002c4ca42098016262a102c00b1371080e005860a8043002c0104201835206ac1b3817b8ac2436a009c33d2ba5002e009817b001507ee1c4891c83df0eb482a41d19bfe07447dc81fd1ca5074610b81ff1c19073611594d883970dd42b887a282470754a624079866e574a02bc3ad0d11008e3629448803b411c82585a700f206d2009c00b11da0b3c011400b801626bc009934900ae200c7b04019873637e2009c4b9130d002e0058019258623b2005c5ff039a048c49488f70016004c00e854100ea25bc4ba815d00da529a091c1230b2216bc0e585d6839b4bb447641238bfe23b448888f70016004c00e92ed00ea25bc2a3806d02461ce44b941cb898623b20d3c12d285d05fe0468e7e82eb442c2be40cd8b5e13142eb4079a5be4722032c4cd0a7614ca02bc8f912ed013606884cd0a7a16c4364805700f2541c066804d0e2e19bc38984a309424734367857b00ca30bcb2684112c0d01960e586090016073462392311f321de427f404d8b6214f40268057034e45b4136817f00c900de617803680cb0b2c3bf874724fe2332026c5b100f2541c02b82cb0a7a1b243ad806502ea013438c40658b6201e4a8380570596069c29e876f0eb605fc06887150d9e019430581d10c661024466807700b209b496841d1808256940f140658396004c0058064834f1b2402b807902fe14f42d89507059603440e8875b1a9a1e243a3927f03de1c543678af9034e30ba0f7c719190a2ffa0e8c53d0f0d069e005866682ff14f42d8817d064e0c7c3c3417d8a7a1da48b640cd8d9216c41bb857907025834253829d0e2e1da42ba878680f3015c16582cd050a02fc140828900f20334005807719462f9c0fe88fc819b14f42fb800b03a2072c26680cd00ee05f45f48385081e3e643bc850509fe069c17d83a082fb327465081fd17c905d66428718819b002c0e5806480f3015c14280d1019a1cfc61780790d9e1c4c4668cc900f5033602b853d019a1b3c38980d38ed21dfa066c0b9017e00dc066849100ae0a24140828505960b3429e80d1099a16c43b4916d02a6008402080d30086047c27f83a10ace15a41c2831b05ca1e14337860a81a714f4266919d0152034a020d23700821412069c78304da233433787130c160b840ba8eff1cce034c6ec417582ea07f473480d31e2505d66f28daf1bd6452c22c9652819b14f426685b10ed214ba032c0771199015e36480d10b62015c03282970a7a1da41dc916d05320c7c699836b06fe0e0406640d1899a14f42d884251f9d01963b480bf0172015c032899b0a7a1b2426685b122da14bc24880d102ea1c8438f877908f21412068c18b240e571c79840cd846e239457f8c2f0cde1e12032c057099a14f42d8876922da14bc21280cd063e01943c88c2f2ac10196066828d0b6214f43b4916d064a0c7c266852f092210941dc80bf0172015c032807d02fa472c06886a082fb2394337817d0c160e1492286ce82fb19bc61e8d67074103468e58785216e189c39f8c3d0741033629e84cd0ed201ec2d8852f084a015c1dc86c9052a0de411b8c2f0e5e2bbc337831c819316342e940798e861d1c61e927e80cb133429e85b10322165401b898b225a125c280844f0a5e3f3c43e40578d9200740058c14809b13348e6939117fd01165e38c3b14e500de2ca898b209d00b60e58021046a260c92390c0804f01147a3802d1ee6009c216843b1eaa37c47b580371e4e015c903895e806f00b47b980451e8e009c21d8df1085a3d5402c80371ed5011e2f290da804f01147a3802d1ee6184c6678cd1009a37c4013821d043e082c10b8f271e6e3c64785806500f23ddc064866b113e4234383804708a639f401e82572a16093a064ccd1199e00b47b9821d1e4e087c79b820b1e32085c78580791eee1bb47c140798c56096469481e5000e001417f82f9235e09fc2fc823904c1019601680651ee501360168f7300f23c2c10a804c80f301e47d88f18806f084410780371e15015e65c8c8928a20a0c45e8057039a) (ReplayFast.packedGroup 6 0x1441cc811b007624cc0d783b502f50146096813300a247c449b4051825a17840288e8112651786096801100be01742f086fb024d17861f183e51e7613dc7a64513847e0f941f4859d0a2621c442683e30aeb560c4c4453789a209b2288d2b512d90826104883889b30e641da85fe895b0e641da8574847f00544d84181802a26c411f81810a22136428584ac8a2316042d1878b09b2142c2f583e307d217842f483e712522444434886309be137407c816124421e9c3ca8737118a22a43428511002a0f942a78537202e38e401c92e08a6f14dc7268e4b234e0014970453780b2582429b4511802a0f8c1f2854f200e3fd47178059234d12b600a854f1979060611f84b3030112661da817b23e506062c085a307c60f9c0c08495810e117442c91be830306042c085a307c60fa41f285c311062214447886b12522194419851306be0d5c26f816312f21eac1e541818b02168c0c085c30b02168c1f183e907ca220c442886b10ca144c26f84dd025a03c407c873104021ec44874181830224da11fc181137e519c49b4181802a0fa41f3818f0b4a04cc3bc88730f861fe40da836110aa16044d84015892a0604256823f0faa12644918591253247cc04380f112260f8c1f483e70029126611f8c21076e126428887752609144624a891e8933125463e891e892b12644d58181092a26fc2d287d50b1208fc1f183e907ca30843a6851110da21943c2890709be4cdc07e896c892b24dc0c089bf047e4e542aa884f092a12b41f28f4a830308fc3ea83e307d223d43fd818d0b1224a443181810ede137c26e812d01e203f43988c690f62249a0c0c8f50b461e2c3ea87fb0b12063435087f112521f8c11f83af19de060447d94fb261225920c0c7fb075e23d42d1878b0faa16240c686a10fe233bc494886310920664256823f07c60fa41f2843f0ede244426f8067025a1d3407888ef06a206023fdc6050ff623d4256823f07c60f9c4cc891f253215a4043893708ba063c49488568ff723d42d1823f0faa15fc2c385ab0c0a175448b8569125e0ebc3fd854d1201240e985891e91eb12644d544ad895a15fc66544ad931212a48ad8903095923be11f87d511de03f400f88f4895b163c4cc84ad137e08fca6689b6920716442c7895f0952126448185a3095e2642481c78b047e1f5424c83e307d20f9c42a886709be240c0968c6912de246c4859307026623ba4b7c7d507d20f8c1f3878b10aa219c26e873109be03c411f80f701fa4c1c3d888f492071f5424c876f12364c1c07b890292bf0634257891692530fa41f3878b0b462142489c605133924461f483e5125123b62e6859123e606443c68555091213aa449c59122b51fee09981b50fe61f0c3bc47d58ff6268a3b7c78b0b4621a200ac58708ba005426f44998a8208fc2d485f10ede306c488845307c60f9c24c9395263202b495388931226023c22e885f0faa1fb406d94ad11da241a489c3e307ca244c4af88ee8933114c1f183e907ce224c48f89bf126e0634047878b0b4e1262488c5a90baa163c4cc48ed80da244c07b8980847f08fc4bc4893923e162c4cc486987d20f94434488180da3242427c8db09365702032c5a900c9212e224912d099a065c0ca86d30296109c96846d3842200842038500847f08fc3698975109615342a38901131e2204961891690973b34369c9750da625dc2a088ec8da725cc16385ab12ee08fc369897d120212ec03688930a8e2444425898f109e021c44087d5122e2cb42c880ad18dd224e11f890112de25f2369c9771a2212fc40088928c9316ac0e080c1222e192436990bf1a21261e1e1827e92ef15344bac23f1a2226624b9c23f0c0a264a2bdc7b524e2589a18cc39f207202541e8809b0af508fe18c92ed047e26da4b7c3e307ca257e0368de71e7e47dc7a6492d8d9233e218ccc5f063226fa449c547112524a6350927292230f8c1f2806d087d23b648389ab11da24da47ec40d08160014b0448f9a49e137a18cc3190a8e15042a6878b08a60f8c1f483e507ce23f447c8989120e268c44989ab12a601b42c385a3207210fc9388849195e214247ec4a9095e24b447d89811002220448948f981220aec4838989109701b41f183e501c210fc42587ce863315342a0890711da26aa11fc4530632114c47c8989095a1ea42d5898911fa241c03683e307ca3d847ab8f491be6123c11f91ff1ef923f62c883e3207a3d242ea896d215230cc2a487b5229923e662f89be91ef153463e48ed8b4a1de486a961091bb04040a148ad871a0ce48d492ba8633266418c891e914f20a4832489f858e5132449c91f134622044834319896a0c62440c3e307d20c162c480f7060a52ea43fc0f101f24e844b6487d85ba517a434c6a110da144a401c8691f0920062d785910bad0c661f183e7288e162c18c4499893211723d2c2af289908860ea82208f0b16943bc88730ff2063c350836119dd1de61f483e50266144a3b7c4a90bb11cfe2da92d089cb01ac19d816e89c7138c2a984e48cb70b741a1943b043a49520fcc65b03f11ce61558b268e5f01ac0b6948301c11c562e49367270109561d4878b04560e2c12a47079fe239541038fba807b08bc1b482e304ca352401e80208dfb567c5e04275a096411c13a46ef811e505c05982b320dd1b2e33386bd90de24d2005c0d10b2a))) (q (ReplayFast.packedGroup 6 0x1fec849829688e702b466d429794261fec55c8297076611cc164882517a911ce3fd8ab9052e11cc4254857a08e47243a6904b292204b419781f1253a0b8c184447387320a5c2d08bd317aa2c2c25e87a7075e11cc05688570f961f4482590471112524498f91c92572316409686ab0e9a2ef45e4883529fe449c83d81f10041215e9c086c3010e422c5de484b909629ac5e98bd50b0a12f4673484b8b42185e5358bd317aa185c58542979426077c96982cd14d62f54585937d0fc61fa48258807045202b495086c9052e2dcc0f6833b00d60adc11047fb8ff6212a429c3b726211feea668a131572214c3fd829f059e218c59f8b0d196202cc697806b0fea215c5df4863859e0a7c55c8853167a2c2c5da80b31a5e01ac3fa8bbd10af1f449d1908a90ab12e45d447fb8ff6214e5098853059e2ae414f8a6b167a2c2c2c280b300d602341c98c5c90a7284c55c8a6b167a2f542c28bb50fe21f4c427d2bb25422dca425ca1315722cf45e985a1097a212605983ab00d60aac67f4825845e1fb455c8bd3213e12f444185c88ff70e6466b47f995722cf4a348bd28fdb1e9c5e947d5a55a16440c8878d0b5a1554610919518fa122447693170af91f0e00f960f0e6913be2c8929507a200ec27747a1873a4a542c893a1023213be1dd84ef0102416a01ec241007905eea49905d2636043c2b1809506fe05ec1b880ef02850a0e2db87a10eb20a0a3e0c34f28411ec682392f9222d1e961d482b1207e4b9a3c2c54721e91de604b837e8edf0ac439fc3a521c11cde33b87188e17130c369d1590d8a1d6463c824108b619bc38c404183c649fc02046a1845e0ee4831904927b21c2c0f982408d0b220c95c45e185920d3488c43e98fe2238c8e4949107cf1d34096801e8193151c064406980d202aa1b2c3652791005600a868486cb126c604423f8c5a102a00ac23f002a16141f483e706ca1e2c0c6859f24410d969a48365137d157e3a387b086cb08fc35089a30bc200541f483e7270e1e9c2af89b70fe21fb41b2835126fa254c303907f126e32c44b043658abe1fb400a818d07ce0fa411f85850f16167c4128907271625b41ca834d0e8e0c844b083ad25d6254c1c9822b033e4e9c1b246a1847e1a143d389b70bc200542af87ed29f625b41908961069a0e541f483e7270e1fc4a588bb5126d1a169a489be8abf005411f8585031a0fa41f3878b0b3e157a2f0c5e112f117ae3c0866f195a080a2f1c3d30f0219bc84e82028bc308fc9a485e08aff152c1a788531f8a1d1c3188783049e342435c8beb246d14fe3b2875b0405144e266957284af1da400f41a58a7e06920dcc3a50f4906962c9884a8237381404b830906fe06e2028c1a5023601442f2825700be1cfa1f1c6c905d50d86b1183e510510d7e2138309812e0274010400b889e002c9ab8530810702040c1944100660082028c5b5099a16540c881bb20a231bc10c83770105003605b800c802b014400a89aa83030aec86f401592060c2400a823f0b3e1e2c48f8979120e1eac1f189990b060d7c1b08181126e25b419a887c87c71eac2cf83e317de268a1f1c59710fe0f8a184c23f002a15fc3d38309123e01444d5851312f226dc98c91f32596077c49b8597059e25844cc8d2f12a5144e1848979123e04440788051002a08fc4d5859f0f164c644d18937031e144a2bfc309002a08fc48f8051135615fc08681010bc624dc0a382fa8bc715fc08880f10b3e1e2c0c78513134515fe2cf878b07d20f9c4bc931923e624dc2bf8597031e266441188850dcd0c2600a823f0f56167c3c5891f00a226ac2f185eb134616041af8181126e0cd418445eb8a7e3db22f1c7ab0b3e03c408889a307c70f8c1f485810bc6316224ad49304d9005602889bf002a26ac60d8978802b00544d889ab0ec24d044db87ad050a220c447904b102e20cc24a893727921aac8d089611c4e17a60568d1c892b005434289b082a313540a8810723dd0a1e35f897e850b1eb44b14051923e0144142801507c60fa44cc89b1096616742c1828701e204444d1962909bd0a1e00a89b10b06167425983e307ce0a1c2e1888510b211740488953073e06a2143c0151362160c2ce84b307c60f9c24a428580a217a42f58c7b26c208fc2ce897912a60e2c14283bd12f2424c4b08cfb0f5a506c4db42858b3a31ec4a9936112f20aec1c583a70b2e26fc2f08cfb079a258441488310a960d241dc880f104e007494e85c9050a0a1c0f882e3095253fc90c86d28bd317ac49b8111035a38142f445eb8bd651bc49b45eb847e268c2c0818f0b3a17ac3a689110f161d8c4df45eb831e17ac3c59347137d1a1665891a112c117ae2c0859d07d20f9c41188850b8612e44c445e9a6860da404b941d06fe00841b3854b037351040dc4575877e02d40dc451387c60fa41f3858111f114461a483e585b2203a028c051120d0d7e1f483e7031e4882028c5130266014448583bb0f8106061f483e70b8a0d7c441835906ae2142028c23f0a26060409980510bd204b41f2857512650f96099812d07ca24dc8ba85e087cb04cc49b83e50a2117a6096892b0aeb0eec91745378a6e2f5a1f2c3e307ca519c4df83a9128e20bc42685748bc31eac4df436187120ce41afc3e907ce26141af8361244101461cc8133025a01441e88595093224ca028c12d0266) (q (ReplayFast.packedGroup 6 0xe7c10283d1001e2372494d2ef0339247e1a8907f0732043c98d82dd2505045608a8184923715d42b5810123d1243e1e1827f035b0e7caa3411b8a9606b4088934306d2507408d48fb87620d140a4835a91eb0c2484540ef812a158c0a1837f01dd231e16692ca918b0e5c3dcc3512a3918e616486388bdb1ee42f647cf8bf61e8e2f7874b29791de62dc8e050b2e003444b877918dd196e1cd819305ba05141dd937b2852104432d4587a2fa4df210fc21f1c1d128e1a8964a852f0b045c8419d8412181414b8b910582284c14b8b91033a2ef410487cf167a424c5ea87a917a603242518bc91752240c53544a3833a0a5c5c88209177a284c3d18ab9074e1f3c59e909317aa1ea45e985a70b561b2406484c317922ea42c383f500da12bc47a8cff161602b404884a31202110c3e6885908b91f3e3d18ab914262ef410480b318be2f545da87f50fa2247c5d447a394260a5c5c88bbd0f461f3c535838d288e1f4c415909317aa0ea442747cf8f460efc10485af14260a5c5c88bbd005e200467b90db16161e8425480ad025a02445b980dd06721f3c3ee95ed17511e8e509829717222ef459e83a50f4629ac1c694470fa620ac427c33d078d1e8e14b8b91033a08243d18bd50f524b0c5e947a3900216bc1e1955b0f450a5e14b82ab167a4b4c47d4297977a284c10482971572213c59e88c514d6023c2c592d316164d4c48787e8918b2ef450982092532077c969950b17a6222c58586a50d064fe2427c0b3109e2f545da87f50fa216ac49b85912532175c04384a911f1213e1db87d5125229aa14bcbbd041215a4535858b011e4e540568a131ef22c2c1c98296833b06745c882c1033a2e444278ab9074e284c5de8209118a424c5ea88c716160244a69882f121f1f4449948c794260ee4117806b067a09f4414882f213e54ec40382cb03da2f4c11286691751231655c8b3d0166317c5ea833d2a61213e1048bbd033a2e443e381b914d61644427915d17a5213e0dc8a6b12362314585419d977a284c4878ab912562f540ce829f0dbe231c535858b109e23ee15b8b0a909f0ecc117909f0fc6213a463c3b3053e424236fc2ab167906765de890f12562f54509820912a60ecc47d8a6b011e06744638bd2833b2ef41048a13121e2ae44958bd512a623ec535858b011e1b6425a819d1616118e05486a50dbd067647c80ad076608bc1648463213e1aac3e587e3287e03840b0819c91f72ef40ef8bd325a62c2c34188fa92a72ae459e87f9176a1fd43e892c3126f29ac047893392022ea2495cab904120edc3ea8a6b1266424c1db8b3d056624aa499c929125f424c59e4929811e02cc4948c671257506c5e949298166166e3e587cd0b361f4c1aa8c3a921f284c1048569121e29aa463ce83116b02a473f48618d6e22d4430473b8e76231c43a49278f1e42e218cc0ef004100be2c88318802b005401740f3802a03ca001c0150005218600a88608bdb00542f6483f802a20fa43ac01510e91ee600a87b88f6700543d9492384620e0248fc06d28ad246e1cf84ee922f1a6ca504913a38a0572488c4e717ad243e2d786f92556049475e80f501ee2db2485c5471a21241e3a087450511240e04784af19f92406036956891f74b4ca8440db84524a3c06d48f9a0de08a247ac39f0af601ec71648efa03e18a47fd4793a4e21ed481a420984122f422ffc39f0bfd108616589b484434fc4a808afa841308843c98a1308422e441048bd311db0b1c3d688732761114622894a8918b1a0c0488d2291530b1ca6988739062209c14242099722284c43f8209167a21c4a1b8b03177a2c2c2c182bb0c9908261d487ab0b3e0abc2dc88731616534c4148831208e209c3cc866718b21aac5de8bc926aa02f405b800d013a0822439c7ab055e514c5de8667111e20cc9d84793884208840c98a13172229ac2c2838d10e62f4c25e82c70f5a2474aaf8bd516e6236c056889916161e4c1308b3c8f2712f41638585071a24745ea88db015a22645858a130f5a557c5b983a51c0603dc5e4874706861e4a439c87310ff330c5ea4873871a16144398b3d10e20b0448e48738b0a0e34157885590aa2472210c42117a1115e8458835224e025c1c08574851b525c14644218442519c1108bd508422f4c22b87c7837e2cf2321cb7307322c2cabb87c688af12f41d684570b0a16042dc8a6b095a2f22210ca130442190c16684212aca29aa210c87116061082438c4b3286e2ef2210cb0b011a0c845b984212715190e110887116e62cf450983b51d0616e45859051054a0e3c32148718df20882434c2cf2089190e056834729f2190c2c28a6a8c870ed47418b0b29f229ac046829780d63172110cbd1052e21a48498ab9052e2e444348bd50f5608845e98cd319aa12f416389ff1e5229ac16c906320762dcc3218bbc84432e443d5822116160b2c4388387071a0e245358b7303221a82438c22f074e0ee484f82c1250108865c887ab074e168450982bb29a620a4415882f1062412c82387d3100e209ca4882290dca4c7c9be8c59025a02b43a686ab14d62f2483d92b503da2dcc035833d044121b625486d290d34d243fd48638966170a425d45d04f52096475895701ab031c06a95948ff72aec55c8b91167a2f543d58cfb19621fe41c6838b209629ac585888328a6199c5de429797a2) (ReplayFast.packedGroup 6 0x3e427248fb825a22ec0c885bd29260b8447d91b5084e01d4487806d1be5243e1308b1c91f740ec4f188fb236a3264213856508f123ee4f186d72ac64e6c22d48ef969e27b45a691b5082a2d2c471c3f52b05236e2d080b319f656541c484b316d122ee2a28f6c8fc3109ca4e445591321f849bf8ac1207622ec95a89d115660ea42c18455111e20cc4a38a98917740ec4e88ab3207622a481d8a99156e345455583f51e9122a642f83a90b3e1f061c487c091334dfc551487f928e20c441385c910e312cc5e347c18672261217dc5b502a2125417d87c106e652544c1485f8b02160c55747e1a0761f843cf8aa315662b04259858315320ea42cf83890582438229ac4270a6921562b183d090971b1c86341418282008240fc3f511dd205656087fb8f4e2afa3fcc141020206123f0d493021e28e498d80950042052c2a28c968f9328743d38a1880a30e7c2ca853d0c6e01441e8415784da055c10c898308a11f062288218892b054424a479f835a050a040c545035a4de40a3949d196a458402f85630042020431b4143a6ee0dc49bc8147016e050c46e93328e5b167c69384b72196436236fc5a10f9232c2326c011000a049a321ccb10166489230bd0c909c9177611b871e89470ce407a85dc88c70e2419c80f9078e1f84420445f802210a21dfd2d517690dfe0478940852f093c3cf424b901a0e241d2822b103e559a102c09b0041000e18b8002833b0e2c25e858301221a0c10292b90ab6118442f8833102a0672102c38b110a223c4068833033b06741ae9622833b0244341824a82f71cb407684d6827b0d0c925411b80d60cec0b64069833a01a408d813d16160a9459e82bf118e2f4a09ec19d023601a436f83970f720b145e9411b852e01a2023c3bf045e0e7c0d680470aea02d41bf94ab20a1011e09e8101008d01a60348929023501a608d860502f629ac0348b0b17a602342318bbc82f706740bd81ef87324a4a0bdcb9100d22c2c0ce811b17a605ec5ea83a90f52588c414882b105e21643e887c5175212ec0f781bf1572315c5de86830122230c22f843b01c107be96087f882f7067447b811b80d206745e8811b02f607bc4638b0b14d64df43f1904b167a32c4a378ab883df046c0ce839902f61ee408d819d02f62f440348b0b167a53345ea878b075a07bc55c818f1a5e02cc6588bbd0fe21fd491685972116206c5b991f32ace040447d830883df0ed4994417b97a201a40bd8bd50b3e185c08d819d00d22c2c5e88bd302f62f543f681ef167a247c32141ef8b3e12f4359822b1a4e22ec0f788e30d0602cc3e98bbd15724df43bc8a6a82f72f445e9811b00d2067484984bd16162cf40bd8899125505ee05680b311b62ae208dcbd100d22c2c0ce8b9102f608145ea87ab0752534c41588310fa6209c9be866714d62ef42518bd10f560ea4a6988292096046c55c8229015a167c82387990d5620c44138667177a130425095070b9604b441587d326fa29ac2fbc3b9069200746a988572bc24b8a08dc7ab0752534c41888270cce2ef441587d326fa29ac43883bf0c9a160408d8bc889471de43fd4205a5fa01a45858b3d04560e946618ab9016632c43fa881b109505ee0348b0b17222f440ce8bd30f5a05ec5ea83a9115105ee5e88b9117a62c2c49787ad074a588c414882b105e412c3e987d119624df455c8a6b0ef2236c5de80ad0122319a034c19d2c8e05ec0ce92ef172205ec0ce8bd300d2424c5ea83a90f520814535838d113e0f345de8829037e315c55c42058f520ea481e903920762dcc0438bbd071212d41e6882f0fa24d8c5d4406997a62e440bd819d167a01a41028bd50f521fe2102cb3d033a05ec5c88bd300d22ae405988f714d6153448284a280d30e94034820514d62f543d4854d113e128e6888bbc80d301a446d4221872206820bdc22102f60b3c965819c88e712cc4a8417b84422f445c8817b045e0b2c5818ab908e62f543d584a30cce2ef42108a6b12ae23aa251c7ab11060ee484f4473a12605ee5e88b910442067459e817b15721fec65887f10fa611cc535902f01e2128c5b994fb0bee2f22251c78d0f820ef498682dd22a2433c2b886bf188111ce5e88b91167a05ec55c847320762ef2239ccb12096220c2d0858310c505ee5e8817b177a40ec5358585071a11cc42a8bd488e7330c110417b97a208842c184b302f629ac1c6891d10fd05ee5e8819d035a05ec4c38bd482f712cc2c1891d071205ec5b9422184420e5c9588bd117a612f459e84731572168405983ab19fe01bc5d44473833a128c110c47317a22f4c25e8b910f5a243c4998453047640ec5358585071a24741108bd4921f2f44487847292672ae44ff903b14d5243e5e98b910f5a12f459e83a5207629ac1c687c7879a18e6ac2883088e72f445e984bd033a2ef42c187c7121e2ae44998b3d0c72339c5b98bd5126e29ac04789350fd21f4423980dc926f2f444878ab9033a2ef43e38bd30b0612f44998b3d19ce107c5ea49338b42160c25e86f70dde2f54495c41f14d5243e0df819d177a2f442c18bd3097a2cf437b940517a91f1e5e8858317a612f45c887ad0f8e2ae467885a12b2a0e2495c80b316e6220c4478b3d10660f3c19a83b921260b7494e8bd48f8f1f1c3d68583097a1bdc0dc8bd5121e29aa01bc783006e1e22102c591035a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ce06a873d071a16cc34d84c108361f4c457441b8b0a0e6caf2902f010e03c48de847f24f24eb49e38315083622422d9c38d11b6221444787d31066511c2d983cc91b70e343b588af905622a616083cc8ed716143e994472b861daa43fc2c71239215616382af168921162e484bd17991dae2e3859f178d1c163828a708e7b1cf406a80750ea61daa3ddc2dd0ed20ee41a194328ed733543ab8a4119a6418a3abc883209632c4513475390fa0352382ca730e0a290239ec0750d1f172431dc4b914b5124e15784928b331aaca65453f899a14f49c745398b0a2092292c58514a50f8629e83e10a7a1d94499451f880e027c23f451396f62f3ca7d8a7288ef167c457446b8892130424e413b8dea53ea06ac13b0b620354266846b0b261a6c2608c5325fe3354669847688d7035409d853d099a01d49c7863a81ab04ec03a937f01aa13047b095bf097214945c140d5a6fe04ec9a080d5173a22ec4778aa281ab22ec2de807526fe04ec06a859f0b3257546698cd5268216c423584a90b8e3db46408883110a1d3482587d30a26498429c857326b2147c51340d5a68218241658f291176575456083a701aa287473595e510fe292a20ec4c10d3616c48c48beb0e3202f4337853f083911ae0928f6108d63af231dc04d0a7a4d0431d93512b9213342d8868f0e7a220c96e8aa28e7b24a42e3468f954a2e2c594864589661b7a31dd5c9009a4d04304863b071a1914365882515162a9c15784b91239191654c88db163518ee5249341009a1824ae4863b11b6290231dca251442288c25582af03f51826ae48a73104a2ad40dc8a908b670abc59945259556209452d441d8d36051c2a2934512ea107404f8c528a3712e45d34513825a146c2899491144e2a8c28fc9d1288e22a454945139582144c5ce449ba096411c238c2290d1e4c7a235c4b90c1104ee09d844d8b7a33546698be9130104ee45d813a8847108c226842d0f7511367a7843b1bc5108e79d8f41086a378220ec26d0899106e235803927a63d8218bc19529c1013e285841b083a19140278524827701d409285b10a163db40e787690892009c75e860909723d842e4849b11063b7c07284711eae013c2118845062e21dc09d93590ea511c6669844919aa147424884711d3239fc06293ca8937334c66a85230a3e3d5c2358f49085e4f2a226c44d0132008218cc4b9097a2eba0e7c5bd130104861cf8021040a04340d8410992fa27f203ac319073e01d42ca91c7039e04240888141012a06c2084c1cf0a7a1d842d984cd0a5e018c2ca811d238e0e7c1b2810902410d961cf83d084331684ac94075863201d42a293410b7a40ec24d407586324d042de807504320d944fe849b898e2b647ac4365a68216cc3c685bd01ce1d5c1b28063040a18ec749849b18c118ee0c884c70b2e14a21b2d3410ec216cc297896f01421794263916a84330c6403a933f26820e7c2de852306ca27f426381a904320f44687912f23810d9603a8319268216f41b280a113010d960738523267e4d042de88d1207618dc26391c109e21dac093407586324cfc9a087610b660e7c2de863b130e06a404d885506ca109c897807505ae1cf242ac8550a71261e18c93410f1a16cc2de863b12fa260656c8fa892fb06442cb80a108921f6a128c78d04a20f0416b476b86861daa0abc157050125e616382af15191dae1de876b073e0644a498df924aa08c40ad81530041149601385251dbd2386470896c92ef12f42598b8690fb0d0c43e497392e64cea4bac563249125ce96d941892df158c31b437986f24eaa4b6c2dd06651a5634e869504051136226802092cb0ea464d421f843e1c1a4b0cccd0b91257e1cf90bd1a3d255e000947892a70dcc0ee940905ae098a4a8cffd039228c47f94219812a086234cc69905fe14cc26982410e9619b43bf49378b924d9c0704933899a0f4c29f892b880a58f2226c9830899086604d821884fb0cf413e48fb8aca0212298d5870a61052e0a683ec8283052c0a0443f897a2d9a102c09504090c6621f831888ab160c5e3443f8ed2113a18cc45511760c645ce88fb074e168481d81910b7a562c21f88832096172c65881b7025a02b449584b31a2a3ea436bc2e1125e1d9436086d6925f090422d866f27dd24ae1308b3491f740ec26a8513874e1684ac58a1d0b6210fc4418889111e412c42688330b96251c0968b7116d62d843b488e3082a14e221fcc590b8e12cc5dd431988aa0c64005c53d099a002a18cc51308aa0ebc45d85a120760644ac5843f29263db4126935b0b8a339496c812d015a02cc444874d0d56213418c91b5082a23ec1308b3291f7098459c88e3165d0c661d792d90d5633943a6935b016602b4126812d236a27a421385171932102461b8318887f40ecac583af0b4209349ad85c519ca4b6409680ad1112223c3a686ab109a20cc8da8415087e326c5b483af19362dbc4718b5e887f562c2d085c5111221349ad89f11416283c5008389096633c41fa80cb087d13561cf856309aa18dc1e8809b024d144e22a903b11f6568c29e89290b42171c289888291f722ec22a903b170a35d4441904b208e32c4114949123924c7c056874d0d5623ec477492989725712477cb851aea220c823931f0d5647243a6904b292204b411480ad110e1f74444884d11de27dc48fcb8f121f) (ReplayFast.packedGroup 6 0x28123f7c0f712851efe15189dc8dc3160c370479f85524ec23cec3a50546534a370c0930dc11dae48085830f9a1f4442c888908c2156c2e1476592022eca3adc7d10d851d5e0ff8b188e532e1c3d38b8a8e231c4459282bf15851c4615982a515d11c1e828837311f631ba34cc2e10e8a080a349c2c7055e0aec566403d845e00f2172c69305ca527a18ec69906391bc635986f08d3b1e44a7a423da152477c132403d83e200f411e838485cb19f4681403d85ca07cc01e461183e2184234cd52f21f11a562c28a408cbf2f1c49a8b7a834b16c40d241ff961e013a0fcc1f91f223e9c0ff8fca8c57448413446259dfe189470f81fd1f5518961098e068c2716f4b2b8bae843f1c1c10f8e2904163eba226c44d179918260b28dbc8bd3454c6f345d38bde483a2d9c5f309ab17ec33844959d6a3da426d8f3e88cf1d0c233446d8b06282a228c7290cbd11363d38bce84c70e5c13144139d9238fc0b08ef087c301ac6f24375a25e016c29a4263845e0b2483f8263137609a4315826285cf1caca9241b9899a13520adc1f102b6462a042c021040a021208cc5831665036e118845081a712f42598b3080a30e44529404f8372013c02884c128a604642cf8b8314a612e403780d3171e055c06d8b5281a713040268b270e72034c4518aa282af161448c40db85ce01ec6f240d3832632ec5f4404f86ea01440699351009e2e242c184b30372036c1738157173a35145518a53011e1b845c7804d10922c9a0abd35103222a8c2e188832096098433d40db86ea014406993511712160c2598b5301b6055c52940db80a22d4c08c80db07c201441ba8b530232036c2a280d315460e7c9a88b890b0612cc0dc8b8f0826326416586c9089a4c845c1867d0e22207a226c5450b621c6c34c81ad0281104e59387ef1769036e0698051009e2a8c1cf837526a22e2425981b91a8a104c5c78595009a06bc59380870166036c20ec06d1705104e2c184b306fd0f868e3897281a701445c484b310fa034a173c34f0a8a1822069c05101a604642cf95c914a62d4c5c48157ac6224d208cc05106ea2e72069c37500a206e4027811901a624a41f040d3a38e034c226875b11ca0b9c1b8815681a714f4337874301a50f86ac5879f173a2e3c5a9859f1a8a0dfe07c86170b85035e3ee84e480a306e40288375009e1eac2609453176629cc25c806f0b0a0b041bf887d01ad0dfe56085a111463c7c1658b4881af2dec19b945314e60e34a1b8b49074a22b41e38a1d105610740a387d30d760f84289405186ea013c3d581b900a22b0406b8b7b074e2f1c2598413023a0134539837f1691104e1cd85a1178e160c2598c4d0b8604b4441904b036e32c40568b490dae08bc9cd82cb0825035e02787ab06ea014456081b90f562f1c2c184b3074e16843d5846d169208bc16586c907720a6406b85c288db0e24231c337039f0e9c0e74051809e0dd43d581b900a20bee43e8b7a82330bec08e82e10736026c08c81b108da118c2128495291511b636084638b6624ba028c7ab16062d241578bc709660e240288a73008a023c3f487d10bd20372028c7ab0ed22c0c5a483a5055e020450e846300a22f3a231c46317650dd69a081b8839f0abc0e74295852a09463d687be8373013c12881b9052a1e3446890e306ea40ec5f495bf0eae11b2128c1b904a2013c29e8295267e1d84871897f06e20d9c1b988e50ba61d0c3bf861f0c4a0b5c132425184a206e45c28977009e0a54236d09308d90a5614a8b9c88db2c9c22dcaa306f332c42d087ee84a306e40278251052b1e9c5cc425191a22e720e7d3d5196106e602787ab0f5a47545ed40d589662e2a027c04f00eb14f47b6404f80ea06e406a82e12736116c02741b980ea4cfc06a82e103720e6c0df8cd51eda15140e787570b923d84441807b17322e746f982510efa1ddc79c82071e36430c3289601061e0c4c34a941306f1094622485b105c2094414a8beb1efa080c236842508464d6454e42518736077434e93ef08de099a03ac07504a20354170845b03ba19bc7b6854500f6184a128c0d500ea013e0278f6c80eb073c0dc80d500ea09443ab95bf173a2e6437b8b2684a30b84871897f06ea09423abc4bd0ea712e45c047498d5655d233dccb1164d19ae16589168c6b1c8438f866d04810c4618b827082970b743b483b90686052c92a83112a1a43a21bcd19106f1184e6f98f0d042e3dd2027c6d905c214f42d9892f0c6a19b42128f491eea3d5c309842d0cd643fc027425186e60dc41cd8c790ba61a540ee895304a2410a22dc5b108b60a24212846a8c131cf4170867b0c111cf63a2866f0f1119ee3b2845a8c131e0c3c387450cda116a2d9c40b0c5a347a297c7491255106e266852f00c645b218accd519a62fa20dcc3150836013418a80d50e8e106c29e82e1099a06e4b1e8405089b034422d41b9883601d43a995c9089a209455981b9151d11369a086090b3e572422695ef0b8d11363ab8a408837113418ac315286a035218ac7530e7a1614412838d01aa22bc18a841b09262a441d485b28837035439e88af10561f4c33d869b01aa1cf4260841a8cf720c4413882b0ed60c56170838d07361d84871879d050e0dc41b983a30d72080c0ee87452812509c18a8087066a03c433d48af8e7a1614412875312f24eea23fc3f308fd)) (q (ReplayFast.packedGroup 6 0x11845ed417d83fe168458b834702b61da41d985830b8e22243e881ff058a01ac07080871a2651440c88399089e2c241bf8ae105c20b74204917b287608e2098c2930006160c2d085c711121f4436185830b42171c441904b045202bc823931f239218fc3a686ab015a52440978131025a16f43c58889109a209c0c781ff0a1605f435681a72ac6105422188510e4e1d5446788770996238c4a2813d10ea1ecc1fc8ad50d021ccc0eb86650c3905f6441904b292204b42d08583027a16c456e817d06fe2c12230c683057e118406e86ff08861d22149c29311d60a4c0ff88890fa212cc3618a848527160c2d086e70dc207fc00188831112223c82587d11066077c1498b19131330745ce42938ed212cca48812d027a0a4c4c3c6c315d5260e1dc911291d756ec2e446e18dc207fc3d1c0a90f451b862c185a10dce000c0ff876b1106223c41988eb09661b82475cd13173a23ac53946e183fe0ebc37093cd10e3252c1ef83cc8dc307fc02686e08ed70b34abd4765895612c45544293a2ae0a4a01ec00100791d6e55187ab15811cbe513927d15090c0619e83008a2b0d0c28a404980922952256ca730f4e29c203ad2bb24fa2b7a001c003183601d42568b328b7f2d243d38b44895b01d45a4800300ea12b41cc81ff159e0244259859f13d2160c66b829f12022cba256c4b303fe2b3c4f48a4124fa1d6c3f4407580ea1cbc2df8551000611b4ae484ad1092569a397c00318361cba3abc68314e11cbe3b58bc70ed62874001876b130621c43ab82a501221d9456083b50b6a53e486d8335025a1cba3b2c76b14e61dac0ff81991a2626043f487d1130e0a943b2498783fe1dac58c49838ed621c41bc4981a4fa2c623fdc97917651dae0ff876b00061fec58047eb831a1fac9a947fb8ed20d1c3fd937f15651fee1d8822b054a0eb43c5818f176a02cc3fa8a6510360e3c13c8b6903da1cd23b5c07500061dac0ff87a714322c5469787fb09661e9c58a82d32aca1b0c53895bd0f9925e62558c4c92df007c092490183ee2402498c9df2c6249f2481c903160d1f3e25988c10b8624c456f476b80061dac1d88769068e4afc1b4839506560cb43e794068ed7000c2d8853d07621da41a392bf0f0e106c1b490bb0655194e0ea824480eb01d43298b32895b16d4256465380ea000c3b5800312de16c4ae48653095b12b4ac5496f80ea282c4b780750006306c5e38057178925be03a8003299a2f1c2cf800312de16c403a85bd0b8a22243e8897929ae55945d086fd015a0a7ca18497980ea563c559496f83fe01d45808a6103fe05fe054817e92673164437828a8ed7306c5e34653ab4e002eac5800b2b9101d625980750ca624cc04889e9168a0afc341876b165d24ce32981ff159d194e03a80031266194c60d87568ca7024415285830dbe17249b480ad0ca622243e8896e926707fc2c1859f0dee1b7c55f85b5162a160c2e388890fa20a94048893280eb000c03a8c1b169207fc03a866711121f4456786c313d11e8e4b38e7e80eb000c4bc80750f4525f69a982a5012227244808a5a8f470ed41a3815910fa34746a9918b017a1e8c86049798b9222243e881ff0b061b7c542896f854a02444e889011555259e0488a1e92bf0cb41b483da92b316c4a9f470f93d21c3c58d46578cae501a381c70312af1a0c4ef49538d062a124a1ca0307ea28420d3d047209616c49ac9491034e47222b9c59f0b8e220c82585b126b2590ca4881a78ae6069a499c0dd125f02b4a6b492b811e02445154003ab86000a48bc38b160123ce19e88f291f7058c4ac48f3879620c44138d93156a16844c248dd8f5a2f12042c983010922763d6889c8f4b1ea43d24711821a2372349c6930e210c1e1838956839b0a9c0e6478f8f1e3542066c58f019923be3d5896691cb0a5486940518712014246dc1ff00d1214e1ca88528af30ee42bc42738c3209ca457c58d189d22661c98ca68f3f0e9c6244515873614522d2c5a5133d1b5e2c285c28bdb20a43cf44778956280222dc4b107f712ac5d74275874a0ea459a41398b4222142e2404f89562e0a001c003009e04e43d587ad16924d045a24139964e013e001937f009e1eac8ea8bc7158203962c18378811703e4420404fa6fe568c22d4049a4fa2bb2001d37f0a16475413a83fb0232000c4f48a8f0b420e9c2e3888f1066251c5a48b1b1666047408c84770e9a2f7435583a70b42171c441904b036a5654096888f1066222442680ad1672013c567838b129605948da8899165d000e08c8003151e16841d385c711062214447904b0fa620cc0da85ed1481000e4f58003139900a616193b080070e9c2d089e711e6270c2c185c72b2a220c442888f20961f4c41981b5205e579418080e5009204e4014808b00050fee5938275a3aa4dfc13a85832b4e5724ac5800b178d09d61fd82750dae167c4574899882a337a36bc3fb04ea47549bf8ac10b4222ba2f6c38d205e058c4a543fba3aa4dfc1fd85850b062e1454f8b8b001629321fdc6df11310fe61fd83f90bd909d68ea937f11b611b41d289d10b4256542e380ad1106223c8258833036a1e740968a1d13be1bdc13a8a1903f627fc4f889c9023a257c36b48dba6fe27cc4e785830dbd23463ec8b1a915f171c412c88f10661e7a370cb89173a294c5c78aeb0b3e1b8240fc5830b02) (q (ReplayFast.packedGroup 6 0x1cbca9983bd0b3a53e419a85830966170c03588870fba05ba397c66528ce1994027807500060ef42ce84b30e5e1e9c53988c10df22dea397c075009e19942598003077a167453887550df21cba3aac075009e29c400183bd0b3a160c1cb84b30b86023c444806b0fa2038414f8cd68e93424c5934665a692199232bd1510dd6195c3ec472f8b06170c44287d3118249f456e4665809e1992382c133075e313235fc0f50f7919960018abb00ea199425985830b8622243e886c30525199625980750b7a239440a8003077a04cc2c18c4d07560ebc9698b48877b1fb45ea404fa78a013a098c2dd077a1d8c8a88343183e1ae435f85e30a9e04c2150c2a1297d07de1509454809f01d40018705009e4c2c5c98461096619920d0c3af1739013e382807500061cbc0fb8b9314a611842c18093072606843e98885009d07de00180690b3a1be42c18749146a12cc0fb47498b061f3a397c70500ea000c397846114a62e443ad927d0fc6412c2fa8b9c8e5f000c3978d130152382c0348abb0e92398c0998a290eaa2a6a3a4c3f1068e44fc7368e5f02ce43dc6d7472f9576160c03488631106221482587d30bea1cba382c0030e92180c5c985830e0a1d5c5a984b30ae715cc2e147578b0612cc2ff837f171d15ce44387dd0059013e02785c2860f0e6c0c983bb06860b74972950d061e50a4a138307043a15ca3aac4b311811d2600180750b0616f410486030eb62e7409983af12f22e0a399c79d151d01d69a480748e5316742e241dd832600641a181dd27e91c9e1d289468e0b160c25985c3110e1f7444287d3005a1c121d1c3a3283508c69c58a7083bb1e341cd8ae704620ef416e8193285207740ed824f07024f244708c088e1f04bc551470596a64e2c52946ff846a260a37bc339113901d603a84b3056a1722373c38b07122b8232fc59d104a17122b9c92309e50ad6447883304f901d603a8b9d00ea0ad433388890fa212cc4c342b58ae601d415a441d80ae2e6215ac0030b060ad41dd8667110e1f741cf85b921b65254096814f040a06a4078841d02d117fe1dd85fe8ae7000c03a8b930ae6160c2e288870fba197c016c3bb06860b74a13839b032650a410e9255029e055409690b300d605a407892e5061a1d1c62a81db005a2b9a32fcb530d96294a2b9c583056b0ad4034407580ea15ca2e0c13302d915ce98580030ae629cc0348d21110a1f4c4c045738966160c46d859d0b8622243e886030ae629cc2f0808f00d6038416282ab168d15ce44287d30cbe29ca24cc3b510d101d69858074856f02dc1c0416f856e05ba22dc01f0e6a0fc4030913529e50ade0b680f1025a126203ac4b308b602a403a85730d4a0adc51a457388b61dac52085830b3e171444487d1110a1f4c4be8a3480eb160c2cf85c5110a1f4c0478075295a4dbc41d80f10abe2c1a22dc57308b60e5c95885730b3e160c2e08883208e1c142cf85830b8222143e9808f295a1b2c41d80f10dce157c5e686f716711b9e387805716ed15ce1678397241615ca358c00300d115ce2c1800300d207843d1800300d2180c2c181e10b062afc25886f725a62a3a28ad2b5171d132e398934a8707153c7b642b5954607861d78cec82631e1c196832b0cda501a097c3ab19d9000e09880031415002e13083830a29000e09880030996000c99f81e103fe04bc005813105b20ad479441e1800655bc09781e10262000c2b98153178e0ea4ac581ff0d6223ca0f0c04d0005056e25b85c882a71da41dc8191073a0d0c2bc82dd05c204f40ad917b0406054c17c943b03c2008418786e1846a0c1a358c38b07122b5a2b9c131000615cc35886e10f564cfc53146e18ae604c435881ff1466000c37081bf14491b862d08c1d105220c43b4904b104e172c62c812d12b22972358c1310ae6000c35887ab267e2f1a358c1310ae6000c0be81bf0b0a07fc53e8ca907524cfc55a4573801607fc054813100062934571808d0ae6002c098800323aa1ca45c58769004e1e543648e7a8ae729342c293530fa606fc09c8a9e89974cfc09783f78f562f1a0bec38d0b0a16841d385c5130a23ec126412f82622e24005c1311416000c0df817d026204bc340800a825f306c0988bc6801704c4559813102fa2f1400584bd075e063c2cf878b0a1616f4b2190cd043215cc2e386ab0d621ab40568415110a2224ab1884d08860934411812f0e4e1d5446784cb132e2e8441f83f72b051a063d38bc48a5b14b4291877e88c3118458c419d8576067215bc0910eae39e2098c003037e0adc09889d087a703441e9461d9a8a27e215bc003212604c450e82b702621f2415b813102fa351223bc9df24fa272215bc4b302620adc0ff85bd098e1a9450c89571eb9113e15d838b19e10ade098817d03fe160c23b85a10b8e27dc4478833183a277a098c003212604c40ff8a851582167c04884b30b060adc4808aaa8263000c849844f0262187425985a10ccb160c0fbc1f70d8518760ff8b1903fe11863d58aea889f05f40ff8131052612cc36187cd0fa649f498584ac8527428458c417d8ed6000a098c131267e000a098c29302621d940988ac10b06167c2e388890fa21b0c0ff8a8482630a4c56c85a1052607fc2c185c7111e20cc098817d13122c5c0148aec82fb000c2c185a10b8e22243e287d1110a21642de817d0122) (ReplayFast.packedGroup 6 0x1f5e539937d16311f5625c8b2e829f51bc0a747cf8f562dea3dfc74725911c2e9e695bf21bd1b9682e856121c90d5e2ce8068829f053c1ab89e913e21b94385846d0f7d1c2e38587bf80ae006450e470b8b0a16044e493b5141d1b964ef87ad10e61e722efc59f0f4a127e1c589de88871d1ca74435791da053a15acbb31062209c67a414f856a28640a787ab198628720a7c5bd13e227a41d282af198628743c5859f07760d0c16e887d0412127c507858109920bec67290df13921d341ab838b21660cb491089df029e0184221947504da021224fd2b50e8e272418385851952277a15ac3c50b7a0ad438582b50b7a2ddc5a2887d074a0abc104859d05f629c495a8bcd104a316217dc5851a790ad6a3382b50f560bec5bd83fb28ce1eac1e285bd0412177c44287d3093e2f3ca5d8a73111e20cc3df8b488bbf519c3d58b49055e0fec1e285df0dca1efea2983bd88c20cf41de46e596920e94539838d109d177e2ce94670f560f1441587d3093e2f3c2c085de837706ec0b4449fa56a1d1c539830726fa118215ac2b51636209424f42b587f616f443e8209056a20941d2834328ce0eec67a8729196e17242a98bb3095216e422486e510521e74a6392b528a62c1a372c59d208e21ac3cc86e50d561d3424e890d24a91ef667a859f18b22e923d1c831104e1d9667a8bae856b0ad43b1ccf5165d177e2e184b917650d7e260826d06be4d548a186970bbd127e67a8b5e86bf165c2da844904da314c1af849e8eab01b425c89368e470e9c48a471ba09a5842385d46711c91c0e987929b0e351bbe77f930f18b51afe09f95408d4f152c1a481868d431f5c5d546359c9238fa105ce4b204e082c7da462b80c60572314ca8103aa2a5a073c0e7221d15ee171810525ad155e1a4857a82ab05544b4424b8fa6585c0cd8557049516b640e913c8b3708ac3ce8c3f2a2115ee0a6947084930e341244113866e3c72081c103022600820edc1db004115a62a092ec8a3314643df89f48a330ac415389d6864719b4120862a85fb1d8c17e40ff81fe0c8c3018518876f16bc9554323942e03fc28c832313ee0edc5054555866e2712201c39b0d410ede16584c301920edc5078a0107ea0b042cd4323941627dc50b80ff0a3227a4201855513a20abc1d481930986032440089c9011e0e34a2387d310560f1c19a856907760e6c18382dd28521d143a08907040618d4336871904be0c8a2aac9e90b4e0abc50084af00de228a201c57b0b5a130c20185550bb2511c2a087e32a5601a2201c39f0da6100a2d6c70b13d5166e2578fc08af7287466189d08ad30cdc4f845558e16272a28cca1701fe282c4ef8091098603245078a0100f60fd4257806f1b6649c47164403898603242bd8a03128601ec257806f1c590ede31490c50e450c8e5078a012bbe12bc1fa8e86849353ec19b91a881f702b467040938b16024c07d9264844b1944325908081ff285c07f8225143a286450583230d4a277c4ab80910806274412483b713d1100e2b48eaa876f0ecc19185ab076e4a6495693052bf200ec95586a6876f286419189df1416024425a89c90b164d4c3f487d126ca2802191c225143a286450592d313d209244e88569272a1be44e480ad13e2023c63390311269092615984b50b4e02cc37788f91392021c94c42259432282c12489c9011e089405486a512ae39e2112ca0b0492272461083b7072e100c4f4822513a231a419183da849330842d685550f1a06442c887d50be246542448518844b02cc159808f0b36319a07fc0ff18be285a07fca1d0dfa1afc50c8a0b13ee285c16380ff13a213bc1cf875481ff0b1c25a83a901fe277c4ab80912c4620ac417880d0fa21f1412480e1042e1c0a07fd46913d20ee416383a9032208bc07f8829105e411ca9d88070f8a4c7c3b286db03da09844f883372bfa08923b2c8c30cd2280207fc0ff04c227c23aac6a512ae4af479246bf8d7e1bf650e8a190f5227da35fca0b143a28644fb89c90752227a26cc8dd17110c9609986bf257508ce1198a4501f22972119c0f501ee2d8a0eed4cd00e900661a182dd0326077400c8233284e1d0419243fba69201d20b7c58503c101d60278bc7009e0fecac5807502de2e2426c92b516d113663d5804f0b7a259441888270dfa17220b7c3fb009e01d4ac5816f09b22aca0b7c003009e2ef42fa904b10524ad45b4896502dd0fee1fd804f178d0fee3aa87ab07f51d5e3f987dd02351d561fd804f00062ef415a872887f701d4027816fa6162e2203ac075009e29845e3833d11dd01d603a804f02de013c5308b6904a34e2c07a80d781ae1f9a0b7c6f9171101d6ae48075009e382c5c44075809e2acc03a804f14c22f1c1d7962516d101d60018bbd009f01d4027816f04a2519c0018075009e05bc3d68bd30b062afc1fd85a48e5f0ce41c483c682df4d240b743bd87160e94492416f896601d402787ab00062f540b78ac1077a06fc5a443bd809e01d41e280030f562f540b78ac1077a11841c585830b3a170c447883311121f44442880d074a0a8c11583c701220384332c21304890ef63d58bd50b0616742e18b0316920e943d5833d111e20cc44387dd055e0f1c1c4802d16f505be3d5858302dd06ee09681ba82df0e9c09987fa809f01d4027816f0b7a2394a33866482df199402780750006)))) (q (q (ReplayFast.packedGroup 6 0x12cc59985970892510c0d844f3874e313409688d089970e9c1eb914488ff0ffc59c8acf0b020f662d08b27168a0e9c1c5870883bb16142c08a3c80372c6c4f483d90032006c23f8a8f10a62d242658b3d026617d43f887f30fa61f740ee834d09e6290403e937d059e2b3a279c34d072a4d7c16e860329e603c403581688997095c5a494910fe21f4c1d781ff159e1f549be8a41023a0f5c6264257825a095a23fc8530b7d006e00c83d910a62a3c1a68b490036220c3b1401b8762006a1ecc3d908fe126643a8b2688ff10fc1ffc877164d0f664f4801907b20ffc1fd903b151e16841fd92b507ae171421f847f111e20cc1d3898d159d11fe1eb8b29075e078459092d928c2309221fc5bd0263475409843d980320f641ffca8f164e05f452043d987f640ec41241e78726079a1ebc58116710d7e49086fa82a312f459b414f90de4df200cc019029e1be458d414f8032053c59340578b0a054200cc057029e00645a98353876a0d44a58836928ed0b6e259843e80af519c02b428194924dcc56f41bda26219340de405780320a0416d8353063a015c25c85c91106411c5bb8d2716f50d4e81d88ce85b70a0400c82db063b2ddc3d38b7a85b700640a78b530502233c00689f10b72015c25c806d056e24bc4b042b785660a9456e4057a98e2d8402b8b5c801b16e41cc8835001a535a146c3b507ad0a060a7801916a6181c0a7801916a60d1c00c88cf098255fc0aa807b0c4a09ee25c8b5e82ab16e46448d1b08d500ae4428cb68033006469f802a82a312f467540198056214c0158019078616eca4a8cc305aa33641418c0503b20c72015c02b02aa00ac0a7827b173a196c14a81510b3e161402b8ae90ea64dba13dc14f173a00ac0a781510b3e0a0432d846126fa1f4c442827a8503053c01581510cb6053c57583ad0b3e4df42cc822b26de0a94a36889882a305440aac3b5264905463728a5280571be40a7802b051a18740a7802b051a294c03a829502a213042dc935f05b6241c1dd834318860a04136815482a34d7c0a88294851b0a3415b89f685b74d7c00694ce856f0a3416d8a5307f64d7c18683ad1f864b643a686ab07760d0c4bd84f3056e0d4a186c5810a290b6e1468b9c82a30b840a885b506bd0a361a6828d13920b6c1da83d7072a16e4a6b9495016e10247ca9021243d0a361da83fb051a21f418683ad07f60d341da83d9208a16f42dc83ff2b7e4b6467286ab0e9a533c23580bd216a153c3c343d98376220c8238d2714e10d4e2dc95ff29110c361fd83b5051a29ca16dc3b5051906ee2e48089897a29c2016c28b163100ae0a7802b005a000c034859d00ea1f242c288591a8a282c24c84b3126100b6044802d03764df43e988850df2167c13dc58503a5082625c85c283a7170c25c8b82837706ec4758d44837716f410484c10a1606ec34d849906a601ac5c185bd097201ec2a78e3e805b1f2414a834d076a0e541ec829f005a236c149847f04f500b614a8395076a0d341ec829f0f4e0eb43c58585005a0e4c115937d011a1fac3f487e705b62044433824503a60c3c18687310e8e03c49a58bcc805b1f242cf8585052600b43ee88870b8611fe25c861287ff130422485b90326164c360874706a646cc34b86910e260e843c04089943a16f4044820990fa08221acc06d0972038213dd37d0fd21f4404680e100da184a044c4530b0a142c2ce80890db209ec0dd839304564df404682a511321fa43f387d30cfa20444338885048a170c25c835306b21be45c7435981ee132426f92570f5e21e441e4353898216e40c986c1299e1cdc8d9427b811212645ce41bb8df21182044c59d0b0a0224149937d0fa622142e180c5897a2f6a044c59d0b0a2f6c25e85728057053c015807501121ef42cf937311d9022603a8003141a27e450a84b3076a16749b789e110d201d45068003142a16742c284b30b8e22243e8808f0b72286c4978c66805711fc33b85b908a6132c470806911c62f6c50e82b3097a348444387dd11121f1444288650fa6220c40b859d0b0a06345e784c901ee20ec7c2962b09be00ac044835506a60d6491083ff04f602b406281ba87ff18643578821114a20dc346884707fd238633b806911c6239458c44cb91c223cc1d6859f0b0a01a496c85c50d66221450c8865179a2c5407b84cb060d23ce47083ad0b0a4b643598b1511cb1d1c18347bd8b0a1d5602b8a188cef064c4de86768deb12f437a937c8cef07fc0cc86770e3b2f6c3eb84bd0de919de0ff858500ae2c542c2937d00ae1f4c44287bc88ff053c3aa88e500d223cc26085b90b0a064c50e8b19173a348434d82cf110a1f4c4328677179e132407b883b09be021c23f467789821b049aa846b0cee1c72479c069075a13042dc85851a424b6444387dd0d564d5423580bd11e642d491582cf005a27da479c6f915d523b64fb88eb8932277a472c06911c716749b9475591c607fc58c8a1d17660a94046875491c707fc26088e113be2bd403684b900f6391a470c59f26e5237625c936e919f2da402789f091870e6c3df48778f5a2d1232ac6552c150b7e16f810b01da4672360c6c108921e3c144820f080a535243ac7ab1691218e3d68a1890b30fec50e484f937a2f52412c2d50d263ca2411c5851491207625e84b314111fee019913a8fdb16143d583a91951) (ReplayFast.packedGroup 6 0x42c16f8507246e13dc1894609aa3e22122f6d17b05f116960b186088a330e4c2c2819e894b0ba40df812e887f16041bc43efa53a28721dec585139104be705812e854f2e7c6ea41d3944e2adc1458a8482d71e342db84a4825f16f4153812f02d6074c3d581311439074e0b5812f026e074c1de83ef074a287495a89c90b0a0e3449c43ef887e0a9a1deca0f0b02563a0e9c12f003227420b5c9f7025f0a9c08e8137003204bc0b583a50f56146495a8747077a0e6c0e98cef0fe21f4c1a1865725ca0fbc53943bd803204dc08e82a7025e05ac1d281d319de412c414843f077914663d583a50b7a074c67787f10fa61464adf85a5095217b43698a7329762f3a2f6c131005914661d281d30f560fec24280f10b7a127c279c5810561127e0988bce856333bc3f987dd0fe2219424f41d38b7a04c43ad416b954605ac95a81d282d72a8c1d582b1171e33bc3f987dd0fe221943688a530e9a576407b816a85630fec81d8aa3056204ba24fc6d1061b1d340b5c50b0b7a05ac9a583350e62153c3c142b1875633bc3fa881b171e2bac368874d075602cc32d879522b22e72097c12f074a0ac4677904b0bd90ac609782b1256a166432f42b1825e0fec28a8729110a223c3e98833056240ec55b94bb144d0ac6279812f954604bc1868524854f047409b8019054e127c35789f70a3228641d2859d0562177e17d89c88a3327dc35792b513a2286450785810f3e1bc409686a8893f127c32b8294893f146424f85df025e05f4b08904b14e2220c2e484b7298d177e2ce8abf074a0ac417d8a268a33127c292870e893f40ec1fd42a7823a167409b8019093e0a9c28c86af13ee0e949e683cd1052412c4e881b5143204b42ef86a98fb22872153c49f054e1a669a48294854f0a9c2c285990a4a28d415783ab2bae5842153c12f054d127e34c849f26924ad414a86a8893f127c357c86313ed127e28c8699075627dc24f92b5141d127e2ce8581093e437a354c3ab19de412c4418829025e32dcaec879d160d1a6634c82a7256a145234ccabf0f5a2a8a153c2a70e52223c419958d15451a5e24d88828d031a0491684ac8d031a045e3402d979e00b4539425784ae06d2346c449098216c42358c29084a19de1078c528cdb172462c851a8cb70a9489e461d902a2afc560872d156d080e336870d0e26112c101452f957e2a1437a8a26823b382c08e45218e3e1c8423fc66d041d11e60788442823b0474034428787f6281a08ec11d08fe04dc00c80030a8a0a1c23c852f0a4211e430e86458b06191230ec0030a8a0a1c0ff8a892b1a20c441386671581148623c80030a8a0a1c290852f8eb607fc69784608a4311e42c18645154511e60018545050e2e241fb8b891566168446d891719f50476034861d08fe04dc23c811d05c214bc3d593410b6213042668a73179e0e3432d80ad284a450c14483430cde4fac290873c8cb70eac2d081b70fe21f4c7c28177143914be08e81d38a4a074a266c4490b620b84266853d0b260344297820f04060a2444a41d38a6a2e0a08ec11d03a61eac9a0862597662f3c2c0853483a704742d095d9282e412c44181d28a6b12e41bc45278686552223cc47f026e187423c853511b6149a2ddc9df02fa28d2293c52707561684154870a8a6b11e409b861d0b420e742cb88db035e021c67d8941097241b223cc47f026e187423c85252b1d149e26082e1137a03440ff862488f304dc1d58191073a04742cb95d90b6213042248cd50afa0c5c23c834f0a8a043c29a81b10a4e16ea23cc5b10b2e30943548479015a4cba30ec47f0032187455c93410eb5187600c8ab908fe0b8430e88db098226f40688625841e33ca30ec47f003204dc551934111b613cc28a8831104e364c56045bb861256648a1428785c21d84143897f0d721a64101866f0efd16662c28a2688ff11fc2dd859917a516ee3d68b910b33475414a447f80d204dc23f8b99055e16622dac581179911fe09b85b508fd14d651c839d0b2e4d7c08781b1012e0c240a085348b6b0ac42ccc1ff27a115ce4e887ef144d14562c08ab689e71e74542447f826e0064551847f2b460f9a20dc7610f1a16c41708747099a14f40688be910f6106c2978d390405137657589f7171e24cc529447f803204dc55181ff05aa1a4c65289bd2bb20f9e25e86de87b333540d242a7854e0ac41518a82854f2a841538a78826f2c6c00dc01b003204dc1ec847f259a13742c28b49151e16fc1f344dd96922a3c2df84dd14824d8459c44dd8b020f9e1d7824d07ce339223fca8f08fe2b3c2c293530fa622142d084cb8faa170a23fca4107ff0e541a7810f26523e541b8928287b3214c09bc01b07b20e6c3df83d9003204dc0ee8a8f07fe2c9c520853910ea21b427943ff951e2c9c52083ff0a7104de1ec88db0b3a0e6c00d8019021e27f44ae8a8f164e2ce41eb8b33031e0e9c26484b30b8631344418885025a04d409b904b208e219446881b71a0a2d2443a80af0e621e2c8e492d909ba214431f874f0cea0fe21ecc01b069e0f647e2854b0e8e4164945878887b3006454785a108fe07741ec84cb164e2b3c59c8a41074e21d484287e309e6412c25981b70d8a16dca228b3289972c9c29c8a4087b30ffc0ee83d9159d11fe00c8a8f00360e74087847f164e2b3c1eb838b0576132c43a84f30952)) (q (ReplayFast.packedGroup 6 0xba40979093026200a401683fb05d204bc190831282630ba40979093005a21640168131256a12941fd89d106860b74174812f07724a743f18477141504c6174812f212600b41fd8a1d005a0fec40f82e9025e00b400184a515760fec2e28883208e27441d7824d027a472208fd2d919ca3094a9e824c821708dc16e83430af208e41078aef0895028e1a182df0ed21e0a016c02905d204bc190802d0b7a042c18983c10d8e25fc8679339183e1d7c10786cd049e19bc38c848d00f6047c2a792b50145047e7a68de71ec610d4500410b80520ba4097810b256a028c01684a505d204bc08592b5077a04c4085844301e20ba40978029109600b425292b513a2287408f83150fc5042e2de810b070504c61ab85c51106274418a8a1c821700b401482e9025e0c84252884b02a627444fb810b1439047e4ef85191391042e08585a10b8a220c1d793cd0e160f7c4c2410b8b02283a083c65b171d00b60148107094a0ba409785bd064200b495a848501e204c43ad815302161eac1d38bcf09e601a2085c2e9025e16f42528321256a121407881310eb6054c5c78b912bb20684158402d80520ba40978107021600b426680a302961eac1d3806919de1fc43e987d681471d1c2c983c10d8e4ce460f81cb219e15ac2b6875f041e1b34127866f080a141c2418633023e1b84051414b80520ba40978321020e1494085802d099a052a0bec4b9029d052e5c886b9173a12e4382402d821600a408382e9025e052c0be87ab00d258443f887d3212600b20bec2e9025e00a4083810b029616f4190817d026204ccadf85a10cbe11845c780f705161f8c3f3886b0fba219c186906682fb0ba409783211721052e190884b08c2052c3d5802d0fc6412c3dd85ca82970c84425865f05c256fc2d08b8f05161f4c44285c309520d0c2bc82df0ed2083c0a5878106d619bc10185dc8217129401482e9025e0c84083875b0b320f0436390c72672307c86783570ad615843af820f0d9a0a5c33787450e3212a4246807b0b8622143e981d3080a141c21180f1153a40bc511410783ce041c0be802905d204bc2de810b043e4ad424282350b02127a11ac17d043e0e9c9ad824d015a04b4a7f840905ba0d0c97b421fa5fa29ca085c10703ce0ba4097810b256a087c2c08b0702a60e2c5e4833d1655087e174812f03ce041c0858485074e32049ad824d0e9a02b409694ff043e1022085c3a7279a0ee416e8343253a0cf48db4107821600a42de810702622e72083c1e7021608d495a95d9020d08d6085852503ce0ebc174812f19ca093409ec74d025a04f2083c485020e4d7c1d782e9025e09346128ce5025a02b43a694ff0042087e1dc81f112d9079e01484a50b7a079c0988ac083cf12940f392b50a2a167c252810b15462a141d48181871606020f3c1e7094a2b041749093025d079e08584a51546289c2cc859f0b8a223c4198300821700a41748321025d00a6252802902160fec35786b10b3a11b450c89d113be27dc505838b057a0e9c25890e0821700a41fd8a1905d204bc01483fb0216424c3e4410b8052129435880610b3a0ba409783b307f6282c0f3868480c30fec4e8402985d204bc030810b00520e741749313025d01860308029090a041c9af839d03221294174812f07720b741a1917b05f21aa411a802103e24bdc4bd928d043a076410f41e7869a0b749a483ee80c30184014416f99ea2e9a030c2e902a604ba014c2e9025e00a4030810ba1260a52030c395262500a60148a19005205bc0308a7102fa2e62030c4a5157d00a6014816f094a27444fb89c913be0af425e89fe805300a40f3816f04ae01845298a6b0dbe28d2030c4a502de0d5c0be84dd173a1d1c1a186eb0fb20184085815c84af0ebc22d825714a61b7c53542578b0a05f40f08b90805305bc0f384a51572289c5518d21111e20cc01441e783ce168412b83e90b7605f435a8a731052322c3ec43e982de137420d8b9c84af079c0b782e9025e095c5298a350d6a20a418ac3b905ba24fa12bc1e70b4205bc0be831509b9079e174812f03ce4cfc37241e782de12945518a85057a0ea42b98315156d05be0f38a1903ce12944298257157e2f4c538816f17b5095e0f3885317b612940f38abf075e16845388b1504ae1fc43e9828b0a3211e45e641e790a6079c4ef84a513a227242d0937283cf079c37883e916320ebc22dcb0b146a161467643e98de20fa422d8a7317aa161439488850fa61c3c2af445b94e62f546a0802c87d31bc40f3834d094a1c341f4855f08b61f4c078874d0a3245940998a6a8e1f03c428c470d875e56fc67680688de3079c3788b190b420ba409783b3069a0e5416e870d253a4fcc44187470deb316458346f183ce1c742d082e9025e0ecc1a6839505ba1c341f4929d27e61f4c441874718b24df453441e7894a1bd45428abb0b322ae451387290de222142af87d303cd1c363b482dd069a0e543a295dd029614f485b46f5894a1b94542859f094a1bc422180f1097a16642e38885144e1f4cb0246f18b32171444287d303a51b962528ac08dbf584482686b488b70b741ca845a8da326f403443118b62112418846b997061eac5d9414f829e1b5a354c2dd13060004187465f94e61eac529465b8f562f3a189cd4514390b7e2bc87450e820be4577820f046e112a085c59309a2) (q (ReplayFast.packedGroup 6 0x51bc024801d0046033c06accf51705033e9a8888320962e745519417208e4c7c355904b292204b411480ad075e2c9c260849b0bee1282012c6750d6e202445c4023803a2e644b1802328de00749a88883173a007482594170a222c9a011d46f15460076011801b019e455c00e80250091008e00e83a70b42033c00d8883111e412c41981b7015a008c8ab83cd21261a4a00ec01d07fd033e00e801b22ae0ffc1d38adf019e20a415840cf803a03ec06a80cf07fd03ee00e804928de03ec0ad8597032205ac09d415b834a29fc65b8069268229ec0ad8a82834b220c8258a850b420e9c0db80ad0036455c0f3870900462c5207dd46f003a035407d85a10de904ee1d385a10036455c0f38709162903ee53f8a870b02364a06ac01d28de220c8258a8519620e9c44788331106006c8ab8b1910e22b3a00ec0d50716012460e8831104e0074012c19101f604442db878f05fa10143a1802481f7168467d80fb00d24cfc1eb84ca81f732dc8498b38803b00740348049032226f400e806901aa16841d38c1d1052412c0db80ad208e0e2c67d80fb0b62327c2388b4881f703542d08c1d1062209c07d85b504122eba07dc0d510e6307200ec0d5183a20a44188827003a033e1d380490322172425484b917660d24067401d81aa30744188827196e20a482585a1074e172c096838b19f601242cb8b39179e0ee41a4801d10ae354c1f281f30ced033e66a85a12096411c00e81b711fe033c07d40d5889201242cb946f01aa04ec2609093288645646298d570d22093a09dd46f027603542e4909307dd0356a3781a501a905ae0b593412126008ca2d931522b1069625c8aaa827712f455f41298752261206ac2bb071651bc56083a90f8d015e30e8a8e8093069411c858500924d4c5754049827602b40d28239025251bc551804900ae16843f1904b074606da024c58501aa01249a9830081ab16843f187d32096221411480d50b8d04a602b8239034a04eca37844909822a8c094859307b20c842db86c508d6017c1ae94df018648fc6ab81970d220e848ac435d8d8a16dc235805f18964682190d46f0276069411c8aa30b0a02b457594e30fe208a45ce4129803602b41ae8b9d212613c4a2d94df16a604a473f8ebd01fa0c821aec01b04521fc43e983c116a5015e0d28b990472069409d80ad00ae2baa190c08d15c908e652981a5834a14e4a378a85034a161411c94e3105508e60d2813b015a0e342c2808d26a6263415d8c6318ba1fa41ae88110cc904fe09f857a834b04ec056801b07ba16841d381b7209620a460e8a2d071222a209dd46f003604ec0d2858504720f9c53c8ae315a61684259832087cf51bc09d81a504722a8c2d0892926dd08e609d8aeb28de04ec11c802326a24dcc0d24239834a161409d946f003608e453c8ad315d216841c884bd07ce171c5618883110a412c3e9819f29f603c4572909328de29e457694910a960d249db4239834a04ec11c85a10c162e6211cc13b07d90696529813ba8de108c29c813b029622d209dc4230a7251bc00d813b0046069454395910a720e342c2891d097229ea0d2c5390b0a318c3f68337153504ee29c946f003608e45418a77040212f4543878d0886167403481a5027629fa221c5391506080454384bd071a16143b7909314e908e629c858526a61f4c4428238884728d41ee8c1d083720c4413868e830f0d240a48186881351bc55943ffa8de2a121f7d46f111e20cc39943eda8de2a8a1f4c5850b424dc4a7d43df80362b7a1eed46f144d0f2ea37801b15310f06a7d8b8e87070cdc4a54357869255e41dc86bf00410d3e2a581110b2a457c2808743273d0c8635e85c6862b152c7b6430f858207ea186d43700310c0600d8ae30d962b4a100c4bd0b0a0e3443f41058aea04140c24083801204340418200834743940a283490602158408681a303550c06872814512350bee15782fa85c3167c2c283a90fda2b1c1578e1909722bc215ec86f04410ac619b83ca852f2afc2588ab2851700fc97140a3837e006200dc01b05160ba405180190052569c916859880370ba4051811d003600641458297056216742e2888f10661e7455142b180520ffc17480a3023a167414b828b00324dcc513429785160ba4051801915090a2e0148297285a0a2a14bc029051626a4adf428b85d2028cac7801a850b50b4adf42578b0e4f0211cc285157d028e01489a9014508de000921e846b32dc55b40a3814600a410fc10f073a064416e83b90bda3412101c3a7071616842e29147130a0f7c44141e78b022c1a0e9c38b0395028e0e980a30b4256fc2e28883209600a40f39093146e0ebc67294910e9a04b41f641e783a6028c2d095bf0b8a220c014834f0a72424c16e81e707724a7457641e785ba0ecc94e8b1883a7074c05185a12b7e17144478833183a4dcc44287d3110600a41a78a5307660b7494e87d683a70f0405185a12b7e17144478833183a4dcc529839507ba540c37540a3837e289c0df802903a602349b9859d00d2151473a80a9014614ba0e9c1bf1509072e15d914683430c3c00081028297259c7c58a7c82070b7495b81030263065c37f404980922e2a016c581196e13248d6402980520ba4097802d02620984005857105964c3414a413d80f63732098c02905d24b4c097402d80520ba4a1a812e8053) (ReplayFast.packedGroup 6 0x1a21adcb1917660a94046835885fb0e441ad89de857b180c15e84c105d20a8cabf863b1dfd0af60a48353057a2cbc25c838713d10af60a483530c060af43f387dd0fd220441b982fd13bd0dce1c8835b854a08ac0468652864b07543744289811a048a0a4c149051201a446d835b14820ba456789e903aa03d4260957f06490d6e174835b1392289c15185a100d60cec42484a92afe3c0477d91771bb10d6e15e87e30fce412c3ee8cb113a20bf607a84e4857b16149a9938b13bd0a261448a8f14824d242c282bd075e58944f442bd8b0a0bf44f542898512272451381330eae4f02144c2bd0c060a2215ec25113a1035e06b938a8513161412b88ab13bd05260a4826982ee01a20a4c149148205242c2826905122ce43ea838a84d316141cb82cf1d061a6c1b98b2f04d2082404382bc851316149a48149151e16741ad83af05110d6e2c28ad102fb4df43e9888504122cba0a4c1492b7e05f451393c12096220c1048a5a82fb56fc1ef859d06b605f4542435b84ae4f043fe8b068293180c9a483dd144e4f043fa881b0fe202cc1d5818f0a96164c1a88a730f1628d41c782a504560e8cab386ab098211241d883d914ca0d6c8de87670292537c74a43dd8b0a0f741efc397059e3a0c34d837304d2021c11087e30fa6412c4428cb1155608262ce820887bb0f741d683e507be2a121f2c59d04ae05f60be8aaa87bb4d241ee8b1887bf16142ce828887bb167412b817d155905660ac834702aa462a144c5930a960d4422484c10762180c1ec8c5308f6021ca6f95cb080a08843f1904b036a04b46a9828909421c643278e9487b31a4412194a30bc50bc62c282f087971654ab843a3996202cc1d585ac874340cc110405580aa05721c5c59d12310e1e2ce88c0839f0e2419c81ce87070b2c840437f87120cdc27d435d87120cdc42141aba2924a7c0d5432580523c04754853d02490c860a0933500410c565bb87ad16a50c0632f8249020d0bf619d832485e324645c742b995d61eb458a42b194a61eb453842a98f9e2d4a151ca3503aa2922148c56b0bd50a1e08f8a0a84ab114426a874a84730e2415490fa82070d0408142358546166a111c003050d084e2c0820883db130436040fb8b7203ea0f3c81d01fd074e2c4926e82ab50dc0aa41b7858e24120d2c46d01fd067611d801c82b7057c014412f85d204ba08ec2e9023901d60af8074823f057c1fd404f88a6013a07ec58106fd03ee0c9853681ab0a8c12a40978f5a1c2202bca35126a2b7a011c3510311007618a8023160e008c04b80d5003a4c2c1ef801d01f61ee41c38057146903ee2d085810b8a22143e994fb2b1e28aa06ac023162a008c04b80fb003a107c2d08581163212f4b2185c71106222442680fd01aa2bd207ed04b2922105428781a700d103ee011809707be0fa451a40d5897a069204bc3ff0047008c00e801b012e0e64abb8f0d03aa2dba04bc02328de2adc2d08a690a364dba02bc58101fa05aa011c01d28de006c0ce839900461ee4abb81b706a216042648057196e3ce4786888505e60bc427040578b0204dcac78a98804706742c0802300ae006ca37801d083e15141a880970b7a2ecc5d78aab075e12f46268f59025a131c06a815b1c0a47aa02bc01d033a008c2a28056812f2d7c02bc5bd09723d642e484c71112422c3e880fa8047067400e841f07321604a37801b00d232dc44188892096411c403884d0f8a025c011958f00ae2cbc5d983af29224724abb811f0a1e075445e8efc80af007465b88890fa2006c2de84b9073255dc02b84c72c41015e07d908a8047007420f835128de006c2de8abf1556015c25b8022812f01a454c8b5f09722ddc5bd81a52922143cb214023957e0e64abb8023057219a40378eff04461c0426381ed0d56381484580971342008413881490c4e4bda0cec19d036f22ec034419d833a16749b98cb7110a1f4c441801d06a21604a378a272b1e290416692fd101e1f5a0cec01d0b0251bc0ce838f036e306c0e981e70b8a289c4418889109a29c425e8a7314b6069c20a81a483cf167c53941d38b0203f40b5852e836f06749a480690b0251bc00d852f196e220c442888920961f4c426851329f60ebc672949114b629c4044850f034b01bc3348440833b067400d801d0a8a0d440d28f311e02084c6f395811ab9069694f92330315067600d80690b3a4dcc524416b8b4218242e2415b83aa568494d8f0081ab0d44a384049898e25aa00ec04915d600742c1804928de2a8c2d084b30b8e22243e88d1717050076024801d171101260b5815b01aa012457a85830036455c2d084ab0b8e223c419838282d7006c0248ade82b7012400e8b0081ab51bc542804981aa113c02440d580920354a3783cb052220c4413816b0cce4d0456041298b3e04a2024c0d5003a012409d801d28de056c559413b82224cec41c803f12e5035609d844f0276007406a838b0b4233ec599413ba8de2ae400e946f2b4e0e2c2ce813b01aa565c54784b30e7d035684980d482d7067455f415bab16074a09dc01d08110356a37801d01aa307441888272b86172206acac10752263441888270cce2aca067c2351571008e0ea8a98803b008c00e80d48047220c8258023003a51bc067933f0cf62a8a07dc08726c9033e441904b00460074a3780690b3a2a8ca0b87488047))))) (q (q (q (ReplayFast.packedGroup 6 0x3be05d80d701cb02ac02080bb055200a42d0814f043e197a06bc0ab0082168409b8cb12096220c06b846120761b5c32f40d781560104154811d026e00a412b82d1282a197a05dd0930176570c05d84a90da602ec25480ab0d8a456463c941f0eb2083a05dc041026e02ec014857f050a0de205dc0bb0972035a05dc04101ba02ec02080e516d102ee02092fd026e02ec21f8b6e8177010405d92fd026e1a6c2c980ef0d162502077c0ab00822d4a05dc04101764bf409b40d780822d7a05dc04115be517415283a2815702ac05d80d701de1be440a40ef815603bc05d80d70052230c14280410bc204dc29a861281df02ac05d80d7005216841498107076626a4994844d095a42143e9888501dd041e05580bb01ae00a4020811d026e095c697868081af214c055c0d70176010418e8a9901561b5400c40d7961e02ec020831d01ba02ec020831d01ae0adca3e83a281bb424c09b40d780822b7a05dc0bb261200a205dd4cd008202ec4f8807501ba0c3406b40dd808203743b5813681bb168402080bb13e209ec42440bb808202ec06b88c70031035e0208a988177010405d92cd15bd02ee02080bb03de292205dd4cd00824df43f1904b196204dc16687b906d61b2495780ad04522dea050c04118720062020d34900820a54083839900824d2406b87c900ea0ba403580a1102a559481d82d3017655dc06e82928143035c9a480410f920cec08380750b42052c14988db13fa028409980f104c6320c1d585be82970ba408383992692035c02087c900ea165c11d81590579041e06b934900821f2412884ac81af07bc06b81bf00824d2408384ac81af01049a484ad06a2592c06b410780824d241a880d720fe0a4c9be87e90fa2023430984b926c903be109861281af01049a488150b4216142df94170fe2412c3e9888326fa0a4c46d82090c25034606b81010e220344007820481af06b413f8371073e06a407783d081a316e408681010e2209b43834057861206ba022d5a915c501069a480d10d72035c02b8041020e01140c882e9037e1d6c2d0821311121f440a5839f045e1b241dc83830532249c19181f3048255320a5c0570d9203449a484b905d2118438181d51a2e3bfc260812281af015c06893490082041c25c82e9053e0b2c23081d500de06fc3ad85a1042622243e880e11a2e021c09184c10ddd01169a484b90cbe055c2d081bf0eb5010606b934900820c4c02280750d7201b402b842108c21654174807b03aa050e0d58dd88083011402b8041073e0f2c04a91c708420b2c11781110a961654174834f047a133c268850506460484926951703f207d41204041a692035c23081d505d2152c0208f0082470fdc5c440dd83aa376206bc05703be011602b934902460e2406b88db078a197c2c287ab0cd6037402240d782461eac9a483c50fae1f4c442865f0b0a015c35c820901ad048e9a481230286197c292934911b6052c5c4893501bb1f4c44280dc829719ac02b4143a5a6015a091c05701ae4d24068865f08c24df43e988850a4a037610486b881af013403440d18ed6015e9a480570932035c15783a50f560374068805726920c4c42c872f10561f4c9c5814281af0374068805726920c4c03a8123020e03e406b8143a8a6197a091c0d12692015c06e831300ea40ec9a4807500ae197c292812281bb03743d580d100ae4d240a5909b020e160481d8143178d052e06e82af074a015c9a4865f039e052c18041cfa692197c2c282af0f562f1c259808f08e60e848e9875a8297161409140dd81a2015c9a480dd2136576481d8b89028712cc1bc814281bb015c9a4865f02962e242598935011e1f8c3f4904b0fa232c43ad91d3055603720a5c0570a4a4d2432f80d111b6167409182f109721ae2091c0d10d36236c02b9349247e021c35c81230441034602b93490932015c9a484610296090c06883a5054a015c9a4831306721cbc0e7882f105a1d6c3e887dd06261ae425c806d2bda0d6406f812d010e02b463540d1848608ac152814b00ae4d2418980750b2e09a42cf80d1020e1304150867d0d7203e41c78213051222144438087101a21943ee90ef048e21041f982f309c50a869a48057062601d4260859f0b2e46f404386b90513084c9b3835881a30eb42cf8075054a064435c84b900da228c3ad84c10b7207b43c7941f231246cc10780ad082a034406f80690f961f4440b886b111244f42e187950aa63a72121c2430f56015c9a4828905422f1a144c14b00ae4d241448243071e118a121c0572692090c5c482a19a5e050ea37875a81074de40a181470105090e0a580572692090c144c7790eb5090e13482a500ae0e8c35587950982507c121802684d3015c0bed3491739052e02b934908c2015c9a4865f04560a941c7858505124d4a0a4c2a10fd1015e98586032692015c520814900ea27a41348057159e052408c817c824721bc1044057a616015c303814900ae4d2403a83531416272449a941105f9015e3019349029201d402b812303de277a091d349029201d40918a0b1a5e2742091c1ef00af052402b82a5024601a4001814900ae0a94091826880af2a141748cb10fe21f4c02b8b00824757241c7822b06e6289c0a5812326a50dce12b8d2f14c105269858148857b0754035807b1bb105668a4929f036105260a482bd02b2) (ReplayFast.packedGroup 6 0x17c00c819301ae130434d8a530056031c5c740d78082007406b841c81a7010402f83ad0b3e000c00c80d307120abcae490de81a7010402f80030032294c3658b88819f53ec50740c783da147ca6780c399aa03ea015c041005502c6985800301a2006402080b10712124c4188827014502c606889f680bf000c02f80b10186031c9a480750032064c0208a731a86213a063d349001a01d2061c0b12692017c03a815f0006006417480c70186236c53985130fd21f441ad40c3a692030a063c3b50b2e0e6484591f3106a06f2061c0411a8629ca058d34900be000c00c8041173a0ad439340a18dee2f6a030c3b50b72415a02fd349143a015ea378002805700aca7d4031a69229ca016c9bd1721000e0018a8f006204bc01680030082289c4e88a9927161f4c4428cf5155500c6020801d11b600b4001805700620eb42ce8041144e180c17d8aa2805b0284001802d00c2017c09789d115322a1440282bc8143000c0168061014201a400185150b2e015c01883ad0082064496c86ab01e50286001802d025e010428589d115322adc06780f90c2d017e81d8060805b00c40018057005a032c9b095a715662a8c25982af03f64ad454c402d8082007481d8041003a0e7c46d885f156e2acc259860315460abc0fd8a99021e3414398802d07ea2aaa018c0af0007000c0638031026e010452089e90b0a4e2c3e981388063031c01885a100ae01041d58cb10c8a1fdc47380b10f321aac0508069044626f422484c1284a52140cb805f018502860208cb12096220c690804100060282063c00300ae010400e80c70082290429c8603164d031e020800300ae32c4825888319ea010400e804114b614e43018b8281630104658904b110633d40694003806201040c880b1018e000c0d889e9165e12e40eb40c78362032c08c9361026e2ccc59384b3061d02c60c880310082000c02080c7003632c43f9904b0fba220c67a80b10266046c5af40b1808232c4825888319ea02c2069d3491765031e02b86030062010481d811f018e191450540c780820e7c1d585a10796021c6588645016606a43fa904b1036220c67a8b7d055e33eca98864306aa081c13c400380d226f400140b1803a2802018c0570062031c0588b3908a61b6401280690b42010462c85b10d2d02c605880d281e711242d88cd52ada1a32069ccb12096220c020816e816332c482588830161031e9a48b4926921892058c5a100823162018c11f000601a406389e900821b640ce801d259a562c0588b39026e0ebc3c585a1031e010401284c9244230941268ce525b22c9c33a81350ea21d3c01840c78082562cac740b1ab164d240918b4880af02c402b8abe8163015c0588a8f097a0104693958511cd02c602b80afa6922b0202bc0d300ae2d12012c3af0f1616840c780410b0213246728c2525b248843a880af0049015e0e780d3018e010405888db00d2015c0798585038d03ce25e85a10082171c44287d301e6071e5f78a4080af010425e85a107ae171c44287d301e629042d08137075e0f5c04b8b270732165c25e8041219a1aac10c80ad089216c414d8cd5062e015a079c041003a04dc9c5860b13a502c625e81cf01a6031c0eb81c713d2114c0658695008212f41d7878b026e16840c785c719ba08648668883110a02c405786ad209652442868851088e03cc52041c7839e12f40eb8041075e1e2c0698137018e114c2d0818f07ae171c66e8219219a220c44280b1015e1ab482594910a1a214422380f3148203bc4f440f38fa60e44b0f81c701e5075e02088b0839f06c4069ccb101a60104a34904b11061d92069ccb12096220c9a4804101a633d45d840d39962412c44184bd01a506ae0c886d081a701042e440cb808231ec00e40c7835606c4599800300d2010433388832096524406983af0b0608648668cdd0c7e1d3408f874f0a1a143c4f4818f0082160c2d0866711061e2c91084452096524409a812d110a219405780b1026e1b2c0ce8031164e25745209361068a0cbc59c8c8907f2137c01682f51e5900c605780b10082199c4428583075e1e2c2d0818f0712437c0948097038e031c065921111661ecc41f822d07fa075c3db82ed006106c69a48b48812f0e2404b41ab808219140d49469178906a6020864526922f1a098c3a715be27c438d898c82070e6c1a0813102060b7490f92b703b5055e02085391491053e0ad8b528297035c4fb41238082563a08ec041113a2c5415d87a3079d041e44e8abe81a30104068801c81df010481d801c80571f4c01540e5858e0aec58240dd858e0aec4ee40038082000c0ff801c81af568caec8c7b0a4902ee020801d003627c2055c8db0039028e67a8a00814332c482588830d1d01060558699014202ec055804101461d6a050d093008202ec0508657153102ee05580bb052a035c05d831881af035c05d80ab09b2160c84980ee81af010406b802901ca041c1ce8597021e06c404380dc820f02ac05d80410562161408340dd92820372072c0d7005202ac05d8041023a0e7481d8597021e0ae40d8808701c9047605580410a4a041e1bc80dc81cb0b4406e40d7817602ac0208314817702ec06b84b901561ae206bc0d7017602ac02082a901ca1184165800a81af02ec05580d70246160c077c04106f204da06bc0ab0176035c077866b08c1)) (q (ReplayFast.packedGroup 6 0x3c4272409786763bea024c003037e012455f8049097a00a4023859f01fa2ada024c02d008e00a4024806900bf167c020805f1106022662c884480bf16c49a4802900ea11242cb8041034e3354213831711e901262fa81330ead00b69a4802900ea0644020805f005a00a45c18003008e010467a84b9110e075c3ee80491545017e01480470b3e01045c780f90c2e3162024c1c1025a046a023c04700c205f2023d34902fa03149a4802900ea010481d908b1632021c38a402980be00a402483a9008e01044ef898d1062209c0238041014500a602389f7005201860ef800280bf000c01e8029808e018404480dd14320104023802900920ea4439805e80c3022405d8047011227dc04b8060813b0e6422b4097808e277c1cc8597005201040ac81d52bfa01ec7004089a076018602381a5009200a403089f7119e022450c4061808e069402080490b3e079c2e3888300060ee41a380610176069402081e70b8e221440682871432277c4ab82bf01221962030c049008e000c020822f05920a3484f89d080bf534c03083cc80a306fc0014049a6922874023c04900a203bc02f800300820074023822f073e2a640c8809680bf017c0018041003a011cad38003007a0a5c1874097821e0d0490f80011305017e0018041003a011c0588aa280a301240018041003a011c057404981de017c1d780490b06000c020801d045e06441dc8097013a0b2c028909f10520dfc5b4409d8092010402f801d00060ebc2c18191178a12f404e837f04c22da204ec0410c71025e0018041003a02740a5804880bf01249a484548093010400e8003007a031c0618041003a0644001805f0092098416d404980060ee4020801d045e07fc2de8bdd2b2a1aac05680490539017e06180c700060ee402083af001a167400e822f04de025c02f80cb096600945db40cb800601045ee959503f61aac056894c818f030c00683af00821674001801d045e07fc2de83b9013a25dc2e38219219a220c05686ab2a7601260f881f30091030e0018041003a030c01ec39f032200f2061c0c30006010400e839f03224d240638b7b021e418c1a08236818f4d241d3800d0b3a025c5ed403d99321b24165822f0772249c1c181f3007a090413240c380064d245ce80b1808202ae5f9801c813b0b242fe40618712275202fc041003a0e7c1e58095238e152c08880cb0b2a000c11783b9027e0d5c090874d030e3374a5a82cb15b1015e19b812880a30b2c20140198b62509405f80d2801b0104055400380a2000c00c819326920104006805700ea018403489bd03ba06c42cf805f26e24e2a030c057001a031a02fc00d00a2290202bc051000651bc4f4400d801a000c2dc81932692010402f80750982165c04e8003269202c402f400d800601440c993490082015c2cf806100ea003406889bd0186236c59d8a3f0c162b22061c00300c2003402880c281a30144001801903ba034444287d327162902068c051008231640a885c6818f014400180c3803201046a18a40801b4d2403080750892000c2dc801905d2064c020800d0186031c34982d51a623f4427584e91d7e3f4c17b88051f2d031e2ff80028187000c9a48061016301d400680570b3e014400c804107ae2c9c1d487c080c301444f4800300c2015c02f8051016229041008b448163014459340898b3e0ea404b405f80a2000c06889e880af4d245a48051a692015c03a80030032064c02085b900a2003404484c100be164c4de81ed00d24d546a180ad01861a6c063405f80a2015c0448003269201d400695bf0b72017c1d6859f003201042e292d91f862214355874d0fa621949aa846b271602b405e80b111b6031e0208a5b146a12e403682a512c102c6adf850b14d203e49a590b5068e54da044c04100ae02c49a4807500060144006805f0b3e17142e48585011102c69a4805700ea000c028800d00be00644418885208e1f4c693823080a3000c2dc934900ae01d402f83ad0b3e00640c980410162035c2c989bd00d2350c06384c103da462402880c30cfa1a6c5178a3514a6437c52d8339046a156444082ef01a9031e02080c70375035e02b80b100be167c0018019008256fc06b8cf518b21ca446d8b7f05c2296206bc885111e1f4c419938b12ca294a063c883110a223c82387d31066349c9c5896514a102c600185b92692015c03a81930082165c05880c70b9212a406b809d83da027206bc003018e015c02080b10b9212f400c8b990bfe0ce408e40c78082017c2cf866d01634d2402b80750b2e000c2dc805f075a167c00c80411106223c82388330f32259435580c70162130404ed35519aa03ec04e840721dd030e97f84070185034e23585970892335418b84250afa0c242698676818f017c02b80030032223c4198965110e1f7448f40b19a4e2e6202bc0570006031c058805f0b3e00640c980410b72034c07980d70d96047c3c784c103da14841678118823f180c0bf89d881e7015c02f859f0006006406b80f311b6046602089df11ba2802079c02b141d035e02b80b11391034e02b80b100be0ef43aa40cf819e2722063c0c701a60104157805f0b3e02c41d685de81a727dc063c0b10082000c02f83ad0b3e006406980c707121e9411c88291062411c413879719ea1d345d78155028a4792063c0d30082007446d80030b72) (q (ReplayFast.packedGroup 6 0x2d42072c003142d03760018afc81b7000c52740d7800629ba06ac00314bd034e0018a4681a3000c59140cf80062e5a065c0031785031e0018b42818b000c58940c380062eb205fc39311e102ee04e904e8173342c8f640b5aa1e44d2057c58b011e3172055c38d235252ea051c003168102862c893a0812708ac049409f8386009a012c03d00d24de4012937681134b1c00182eb007a01a40448e0502ee165c64f80bf01720c441be8320811300f4034813b007a01a400182eb0112332204ec69d07a5022633780888133000c55e409780062f62044c5450ed20d240a6817707721e0c6a9874a810b000c588408188de49c203ac63500ea407421c900280eb10f4af5406180062b2a02fc0030c51012601e80690a8a01242d485f08093000c024803d00d2017c17582cb05fe06b42a28c9900c21dccaa84061800600f403481410ff20624138802100b20f8c298405f807a01a402481ad19324d140a087e10041012601e80690ed200f40348545010201241ba8637029a25d2024c03d00d206b42a2839f01b60504a4e935d12ea0f44213804880af000c5d54051800602cc5a04049821a0404042403d807a40f4018403da58e000c5ba803d2656006201ec0030032012400e82eb00060ea42d181a306922af401e8b11066e0dfc414904b277e02b446f800303d607940f19233253645242f780051d0a518c350404f8f520ea41b04049800600648498bd880334b1c00c8047806201060018b748063000c0d9402da3c6436c012c36727bd0066a3780252586000c00c8b4080570abc1d293d527810066963800300320e9455e93c10053412c414837e803307bc00c4025a58e006a00cc0190c0a007200cc01900064b0c5ca4019803200745518b2717122e6405982b3004a426c9a186a505aa503457586831d3500965cc86b301662e242c88b8f17061e4c1fa854d21da179c74f401d80062e5200cc0030032107c9638bd88033000c00c401b80060baa00ccb9511ee2e72006c54b0049000e020800d003650d4001400d8052167c00e800d00320104140401d80520064006802d0062000c41188db003a01044f888cf03c21a6c54c8be1005500b60168047003a00c4006934900820124027807500a214e43f6830d14ed01460068b52809f27b43f689d4803b00c40018041003a2314020801d009300c4006801900062d4c0ab8b031531011e00c9349001a000c0208a4b16aa14e40df8a9a806300340018041005a161402380290b3e2ddc25e860b15be339c0184047805a00340238b7704022d4a018c1bf153100b60068019149100a60068046804b0d24018400d80520094006802d0b0a01042cf85c5110a1f4c9c5834700064dcc83f89de805b00940068003072216149a48041143a350c07a806902d655bc560400d801a00a401280192692272403a8347005a0a8c4028096805b0d1c83f8002804b0094014c02d0052012402885850b3e01042e288850fa64e2c4fb4049805200b400c8041009e01241de841b12c9014619b88ee809f00645294031828a0454082402da69201040188029009e236c034802d26fe14e4560404fa69201046a18a1c805300342a580411ed9003600c95bf008200342cf85c5110a1f4c014938b019e0064adf8041001a00a41c8802500ae010400c95bf001a167c2e288850fa60f04014c019001a00a4534402b83260ee411783970d0e0e1404f809905c602d43088020805300a400c95bf0082167c2e288870fba22143e9890f019d00a600c95bf008200a41c480568053010400e801900062fcc529400da69200c40068031000600a4034804f0b4255bc057400d801a00ac5e74031803200c2027c8db001a01042c285c5110a1f4c9c594fb26e6276a024c3890032010409483390aa900a69a480411a8600a2016c0192692010452a8aed26e6000c9a481bf26a100a60158a10804b0104055800280330144016802902b62a64014815f00be0064001934900ea0124016815b008210840c889bd026201a200cc003269200a403a8049084200b40ad804100be006454d8a9514ee167c1d4858103010066014815b005a000c9a480750092108402f806116de000c9a4802900ea012436c815f009e09bc0208025003101869a4804116e22b8437385810395017e0248061005a053c014404980be00b4014815b269201d40c8804100922ddc54c84bd03ae26f45b9405f805a4d24014807502b6000c020805f2076022454c8b6f15be16041014089a692010454d8b7916e21b9c1638581228d017e024802d0052056c5bb8b53153212f40eb805f16e50126016802902b6011e9a48b7a805b000c9a4802900ea0224020802d005201244b28831104e33d40238aaa8093000c9a4802900ea01242108047005a0ce40208a8705760f3c418882719ea2ab2044d437009301240238029005a0ce408385ff0239012602080290092167c01689651062209c0444049805a00a49a480a0808f4d2401680410052000c03a804711960062023c047008200a401688cb269206ac03a4047808200b401483390712252c2d08831104e316446583c511b603949e7402d805a0184023401980d206443648018808f028c024802d008e4d2401480750322000c020809d157e0cec03589bd00d202c62fa94fd0b81028e25e80410b92221c3ee802d269200a403a859723e6) (ReplayFast.packedGroup 6 0x67c02b85ab00ae00a49638a5b0a9a057c0058af5057600bc5d783a9009e43d43f18ba1209601e49328bb516be0cd40858b2e805300bc5d78057140200a409d8aaa8053002c57a83a914020cf4879882b0fa601ac03d802f175e015c2d7804f14b6164401490830285013e02b927d210a013a014c7a100ad002e0178baf0016020c52d400b871a015c0058aab0b5e00bc5d783a905820424500833d015600a41e3410980ae002c0cf40298fca069a005c02916be0e6c0178baf0752015c0058b2f055e2ed43f8904b0fa620a40848a5b20c2511c1e38ba1066a1a6c262833d1402153439e91730f7e054a084c00b165e169c02b85910092280442481a509524bea005c02f175e0b2c014800b16bd00a602b81090052067e9608aaa8053042402b854d005e2ebc2d3819f165e00a49df80ad125900a61d48028833f0abc5da904b10520d72084c109005e2ebc5008aab00ae04ee2b481a4821300bc1d480570b5e2ebc50083390106296c0558ba1011e04ec1578b03165d02ae1d480570f0a2e9c16080aa81074b0c02b404f97421e145d3402f809e064c01782c30f520ea402b86490356296c83083cd105220ac82387d3165e519497380690aa2020c4de81b1033d013e555804f14b600bc3d48cd500ae16ac25f8c57021220a435a8af4809f2aac16187a907520e341e68829035a00be5d0802f009e2aaa017c2c30f521b641d48057078a00bc52d944d174100be963800300f601ac6ee82d7005e0b620d8cba701ee28020d6cc5700ad06ae23e805683531814001410d8f060b9c3c3410b83521f8c4148a01074e043481e8a5b071a22a43d494470af215345d7873d1742042c87a82df0c021d7414841a98b4e0e9c08682dd0772412c823929d045252443d480ad025a492c3a6879b14022ebc355854d19f1069ea238ba0834b069452d838d067a185403441a5867a0ebc0348cef005206945af83af19de412c41490f315ea1fd440d81330322098495a8b2f174e0abc059802b1f260d5410641a5875e33bc825882904f905fe2a3850482a7102c857828b21e9052e2618db2828f052c00140c789ea169409040c38ada1752036c17f0559014602883c5009901460a3804706720e241d3872f0e4620a4034904b268201b40638051045101b619c83890e4601a42d883a70e5e20bc3e88829209602cca0b8bb50aa222b406b8191018601b406c80df010e12a425780cb23ce11242cb938d0fb5013e1d382c7009e000c0d18a5b036e513405987a9165e424c5d9404f80ae013c050cc5f1765013e0af84b5074e0b1c3d49469113e2cbc52d85ab009e2d7c39788cb105220bc03487d10d862bd42a081b925b9013e0c886d902a60d0c130804f0141068e96381a180620222050cc5f01422bda077c2dd07620d7a027c3c50db2013a06dc0db01de0e3406940db87120e4406d418182d6060406e408b8116041a09bc13701f506360c68389034104be19d806b025d0686046824a830b0614001419d9daa0584758418f881e103431688ae830f049427592a8830b04942f440af8b1e1124200408b80d60b040188041071202bc082801b011620bc41687d10fba036448781010bfe0244042408b858200c4020835d01460b0401880410e5e0ea461c8096809b007400d92fd012e0ea40188041022603941bf882d0fba0b0419c83890e4601a402681010116015a089c0310082006c00e818505960d241608112830b00740188089020a0214046808500820d2419b83248303024404680d482ff08ec0b5808d14ad01160b58045011a293209ccb7701ea04e20bec17d1cae1b8c72c417d8db61bb472d41778b1a44b20b7c4c30bb64572068cfd71fbe10bc70f40cf82de03441d680ce82df0ea41d280c682d7023c0488a34828f0abc05140bd8f16025a041d3790692051c2a28189030a02dc20880bd0422020cac0415b8f5229ca073c4f701cd05661b3826a828305044a881c90cc5055e0f488cc82a33b6c0a88dea82ab306401a415182c23ae20a7ced902c23ada0a6c7830cba1e220a5ceb51bce058476b414192a2050421c842b1c75050671884331fed04fe2b291fa82770e34251413996ee03e453340c18a9a1e22050cb15010a2c2c2d180a1146a4f3409c8a850f4a2b3c3d483a9058e227c1e68b0101821ec441441398b461e9456787a907520b741a183b9253a229a050cb0b010a40f44ef85a30752028407887a1150a04cc19e8c82826f021409b8b15150a0ba40af81390a8e163495592a70bb215ac262806902663b5c1f88503227e119a09cca3505d2057c0928b0701ea53ec3f187e720961f7462f8eb50a8204e457b85f515e504e619d8840826f28d409b80850a8e04e42618b14827316bc2eb858f15ea240c5804137946a03d4174815f1d6a04941db8084826b0b740d092e4826304c40514033851e155c01991ea82630b3400d40e181c240c40cd412f9d5a377ca8d9520825324ac0468a3a8247163c97f412189ea37340b38ea0823f0a9c772411d96322f6c3418bc68237254c559411998fe0584649403598da2f940b08c8c806700d40198f94822b3cd46f581671d7104461dd8381245d043e15988a280e701cc08340ff82be0664aa24003800603fa086c0030c79041e0018bc0820b000c536410180062f2a07ec003156103ee0018ada81e7000c5b240ef8006)))) (q (q (ReplayFast.packedGroup 6 0x1369ff804c812b0094026c031012a02640808041020a4f1404b94fb0fc6412c5da804d0145025600e808901320144072408b803201f2016c8bd02d9009601680310049012610e8332804b009481d8089261601ec084806f011500b63028025805a02540248591004902560d0802d805a02b4985809b012a580a04dd30b0136580a056c02d015a026c04ac095022102b6001930b021200b48aa81e68117580c6ee402d811640d481c802d0b5e164463780ad025a03c4001930b021201c40b487df0fa2037c254880081174c2c00183bb0b724144056808a805b16442d7802c8297052c08241ab835606b45e241e98a8e1e220f2c1e51e79079e0388ddc83cb37940b98f4a83c304ec0e090c5204d077e6f081a51bd107766e3817b1b81076e7598eb7027636f20ebc1db03ae069c0d28e2283b73f5c70f800b1fcd075e70d813b1fb507567ad814f0306148c7a741cf834e3d020e6cef3034e3ba20e5c7a9158107261dc88bd264644da0dec1bd1fd1071e6f58f4302e63d420e1cdf31e9205cc7ab41c1834e40120dece25034e3f720ddcded1ea6067c0b98f671ee23d142a395da81ab03546f240f594d203d407bcb6f01ee29220dcc40b0c5a057c038895524e218c411981251b5e452c0478a48836f40a409d90228353402c81181a71ca106660278f3e83031da44bd416d8df6467c39a415386861d1cab0414b81ea011a0a4c07102d904de3958780822f163c08b413183520392045c08b0039042e03880fa821306fc160873881fb1e24827805310b503ee0278e2e81e74c9c00e82af022500f601e806881bb38d40a38e3c81af400480981731c8903567ad800b1e79032e0658de11bd2054c6f140c5a3860312069cdcd0a1e378a065c0cb1e8205cc7a740cb833e002c79d40c5917a0cba05fc54511f902ce7208e550de6394a035cbd517221ea45e9405f8a8e4b82019c3f12b96244a00cc02f1d9a0062017c047059e0064042838f03aa04c4017803303ee204c81b880b209607bc08296170aa2505c0844033810e02348458104805f0214098930b01ca04140468032803300bc37c805f005e0b3c00c930b02d602a416686d9016601040ea806a816704dc1a9800280bf00bc1678019261602a405984c300be05ac0d68db28167130c63491110bb100be1678019261605ac054806f1b5e0b3c01780b325164a24317807b06920302017c06f005e0b3c00c930b02d602a46d880bf059a51fa05fc02f059e4c2c05480b31d22130c77f40b3805e0b3c00c930b02d602a4166803100d7399c94b929b2466539202fc071037500be1678019261605ac054802f00de017c977802e80bf01ec0d6814a805f0b3c00c930b053e04c4018805f075602cc01781fd00d628d407d89350fc653348258bb5018901ae11581d504f2034cade8818805f0b3c018805f261604c4059801902d60a7c06c87cb20962ed43e6880d299a035c01780c4803306dc00c800302160b3c98580dd03020354019c393008e03d40ea8149017d006608582cf036e00c406e80f303aa0e3ca6680cb00320604a37806b01f9006600c803300d1042e166813102164b0c51d410b8332042a0dbd2c3098606e40dd82cf015206dc0468b0083774c1c00141b9a5862982085c13102164bbc001410b859e0b3408580a9036f057c03d80711b5d06ce1ca834b07d5007e1dc801e83633d8c7a681531e7d030e2b280c28227044c051400b8876002a037c06f001506b6257800a835712ec00541a78872002a0d2c4370015067e21a800a830710cc005417b8862002a0b9c42f0015054e216800a828f10ac00541438832002a0a0c417001504ee21e800a80f30b7403c40ef867e03ba09ac3410269039e0b980e6803309bc00c41298a5605ea090c3f1227d047eaee93ea813f027c76b411b8a8e173c2e6926c821b046c55f410b825205ac5624109a8de0262081c2c1058a0aac59240d1831617a400140c981a2032409040ff8306051a068cd35023d020e041800a80eb01d400540c982c605946e240ab800242a493c846521550286334800a810703449a68e1b08663f52009c097003a021408383a9002501e61a1961880e301c400540658282002a02bce130015013e1fa800a805f08ac1c9808d048a0754020401fa826040a005c00b1c162d7c027801f005e296c02b92bb0b162e84a7d890b174d007e027807916be015c3f1904b003e0284032401f803e019403c8b5e80cb1be4555401f80f202ac02b8541068e1da43c387830c4201949508735003e1944a0382cd0ce101963b48c1b00ae01e43f1904b16c252440968065010502ae7058b5880f31f8c8258057015601e40278ba9014317d4050404f809e280203ccaab00f2519c5d9407980f2015c5d79395015a1f8c40b92bf072e06fc57a81cd165d02ae02b807905d215041a387690f0e1e0c31092a704a9020e2d483470a821da4299935d12ea15dc0864079805e296c03c8ba7009e28041748347067603fa03cc0c900ad01b6aa7955280d70efc0fb404f80ae153498392cb06a2013c3c187890e2e0f22027ce0b00ae1534027806b0c4219c42fd92c50ac23402035ce0b06a200bc035907f24fe01e403680a91cee39b410a8e6680f3181402b406b809e4b2c58782d2809f4bbc02b402fa616002e0058b8280531624456400b80ae317c5d980570052) (q (ReplayFast.packedGroup 6 0x2ce311809b0815014e02980d081570224072857d03da22842f9840a812b010c074889b2be9018e0448063016607740af80ec809b37ac05d804d07e602ac05b80710006020404a40bb817602247b240bb9bd601340d38f5c8157021c04d92fe809b331c05580bb009a01ac05fc09b0246112405b80871222147406d404d8156013405dcd951ab2188c27f404d998e01342438f4302a202ec0bb8145218a03fc3bf40bba152037a026c0bb009a3ffc0e080ab201a46147758081000605943be81bc817702dc02680ab198e02ec08081770f6a431481281e103aa02fa080ccc711fa0074056857d09ce409a05dd0a90176037e45e801d03a102ee2b2804d0156109405d90bf01be497c05f90c51d9e058477a40bb998e409c8628053017501360558cc71c66394c6068623009a102c20780ad000a42d489680df090e0402026c623181a331c02680af007e42bc273806a815702ac71981391c95054611f80b7090e13b207fc09b090e467c0bb87b501fd04e609c852303ee497c0a880be83ef04e428b8c0d198e02ba09ccc0d0cc2331c09c88bd21520742055cf4300e202aa0eec0b7090e079a055c66103ba02ac45e820a815704ec0ee901f198e03c405582171f4107760a480be8273036c27380ae81b70134057803f215e17cc2f7845f09ad02fe00180db017d02ce04480e50ffe121c04d81e70006036c88540a180e2037409c80a1016503760ee8dc281af035c06e81a703063fe20fac19f02f6370a0f9d0231ca2060c80d41ef815a021c93841ed815a039427381e683d7379c7b1800b1e7d07a672890290016402a01bd019006e401a0f3c57d012a00061b7800082ab055400141b39ba6373c0d28dd681db03b40d941cb87e243da0d9c4910a5223620d6c06100f505b6040807a82b3379c0cf8f4c817302b4080403782e63932009c14b00260b642f7864b02da02dc04a80ad0816004c2e9814b0186129c0d181ad00560d2405c8f87006e099c1cd82548297004c32585ef0bf604d41a880c3034600dc0ac80b702da129c0a58c71017206ca0acc013026a0d4401b864b0bde17ec1a8818b0616062406180b702da129c0a58c710bca05620d9cf8702b306cc0ac932480271c5c04c4007800e004a0ddc62103b21e0a023cb8d009e2f12006c0470019048e091800c835f06ec00640c18182003202fc05f001905fe0bf800c81fb03f40064117822e003208dc11b0019030e061800c835b44a40064187830e00320bbc177001902be057800c831f063c006416f82de00320d0c3b7001904fe09f800c833717c4006418d87aa00320b6c61b001905a6344800c819b0334006415398a200320a5cd0100190526302800c828f183400641459f4a003209ad307001904be88b800c822747d40064111a5560032084d2c50019041e81a800c820b458c0064101a1da0032079d0a3001903c62d4800c81cb173400640df8a76003206dc549001903662a3800c819f150c00640bd8a82003205bc5ab001902b62c6800c814716bc006409b897e003204cc5d90019025e2eb800c812b175400640938ba20032044c5cf0019021e2c7800c81031534006406b9a220032026cc77001900ee00685670ade1754000c00d0a9a01ec0068001007615342a3812506ee013403583db02621df40388c0b17c6028409c406b99aa1e34035404d801a1534262804d00050126261800c800300ec000837706fa4c44284800d0a9a151ca878cd50f1a4634024806b8dfa01360388be6809300342b3915c807700341bb8049207a04c498892c3001a159c1e88541010233540d7803b0f1a0134035408189de0032026ccd50f1a0134038808122ce2f9a024c00d0a8e0122040c133191d012600683770ace06bc1e8803b258e44c4326879106fa150404088bd085217bc0244081801a159c0d7808107a200ec96391310c9a4634065837706fa1dc43be832c810b22fc0064077a2b60032028c89300190136551804183962afa018d039001900be1b1893b181500ae6f38f4d02e63cfa00ed0b5000a47f200dc1471ba1003600d802f003a00c4028808901b6003402680690082026408983370055014600d80e500a2003404c401f8736007c09a879105f101ce3d48b4880cf2e243d48bc680c301842ab404d803634ec0264061869231d42a28427265a3572023c3470a8e0edc3a3855f02a61f0c0f487671a9a19c201ec1611cc900966ef877d1bcd004e0078076801b4d24006803100820d1c985946f0262052c097400d807a011c0068003004a004c0824047803650dc01e8085019e00740068031008e43cc41580610082028c0c680250209011e020833901c900f600d8095077600f434d85b911ae130486d80b70a3e0e0201ec01d001a000c04a83bb0b7217fc082814b008e436c0398339025a1f9c3ee8148801b4ffc00680950a7e00f4082801b00ce021c0479527020d019e0678095006214fc01e80db020a03cc0a28041003a0dfc415882f0fa61f440cd80f10d4e019c8e980d8801b0254018853f007a041407980bd001a033c04b8041010a00740518093020d025e00680950a960d2400d81930b7213040f683d9283d0036006809580360134017c02f2af501360188041003a01340728101067203e404a810529f61f9c3ee94dc809b00c40808041278a01340188089020a033c07982490039) (ReplayFast.packedGroup 6 0x2182004c0010eea002c24784f90102018c24888970136000c02480bd22ee0cd403486a5009a047408680710161001606c80bd01ca022400580050136003c00b8081000245dc00481dd01d2009405284911cb9003e044800b01b2020405e800122ee026c07280050012077424895af001e008401280a51cb900961b280a7020d008605e80d90112002c040800101ca001445e877d024e0c0c87c4009832e06440ca81552a1e0082002c049090e026c00480052b5e10a40f385ef0bf256dc17286a2802b135c0ee400b80021df4040800b02da032c12d80948017020403d800b00021dd4013877d017a020403480d3026206740cf814e80170364000877d02da032c93c831f119900060a4802d017a020400180150086002c0008089007e03140eb816503be3792000c0010086002c00a8081000602f403b80c5008e00e403b8043001600540408003018e0094023ccab02ca2f92000c0010109010e00a808100c6461402d400b801600fe05e8015117a1dc41974039802a02f48ed80810006031c2438049007d002e00a8081000600b40b6800b018e3234012c0010112039405e80d9090e077408d80e9262a04da00ac081005a005403d80ca802b02f40348081000600543b880270a1e3cb40b2807b1bc5005600a802d01023b4c76a81730279005606c8081017a0054021802d007205b40658771004e070c0248025009a011c2458489233213e400281af0f2a1b745ed40478072012406c8081017a0054021802d02da032c000803e8087064c0c880b4807f16cc08d4025800202f430f92a30d3e19e408d4015804a02040168003007205b40658777002a02f4034807f02ce37bc6f18de1028201243b880270e4a0bd446988c9214e09cc26d86190102000c06c833d18e225c4023804d0cfe1cea012c02d02da032c7958f2d02e6009201cc08100f600fc01c816e807f020400181ab07c100e601680650c961ddc3b88039035601dc35d85630bd500e601681e4806b02846e8403382023bbc09d8eec805b00b405e808101b200cc04a80350072026c0018955018d00e6000808901ca0fc4857840d0be611940ba40358066000404480e5005a02f406c83bb21b6235401a803908ca04e201cc001091602aa01ac0d9016500ce02880d9006a04fc01987770ee2576c862803f010e025c240856b195a11fa019c08101b200cc01c80430292033201ac081006600e40218144806703640a4840c805b06540c980d924f202f4040802d07e20154aed8bec805b020412d801b01b20dec016821b006a04c2016c00500ba05a4206401b817a03640a488fc802b02f400d88bd00fa00640b68033002a020409880d907624c2c016832f06520dec092837d05c6343498a80af0355006e0b68033002a020405e813101b2017c032877101ae01a400d930b12dd006e0418d0d0116028c0b3801a81170594045405f8066017c3b883b112bd028e75181831b75017e06c927902da00cc00a80810262017c446930b024a443c1ca942a8117143c0b18dc08067020403d80812616005405e80d9027e022c70581250176021c04b80a3257e0e5c01980f301a2120200ac08b00fa4afc1cb82d3037e005203fceaf1d6205cc6de4015817a039c04083f1257e0db41b3836926160364705812500f602240728131002a0cac3b8812903ce037c232818e802b4afc1cb80e71c1602f404083f103c6022c03e82d3261600cc03480d9024a01ec0318131064e49ac0f888e902ba038c06e87772bb6353c02680791d5201c46db8def1b9237046d68dcb1b7e1c9431f8673028601fc00a40dd81ce02f404080d900f6018c06e80ca81cf020403d930b010204c406380d91c16049206fc0c70196018e0008c1900c501e607b82e901f203d202fc07900bd03761f8832711221e0203cc0791a1a05840b381831dc102866eb817b1ba501e602f80df1a1a058c6eb817b1ba1016e05e805a80bf03740978ec703063b2a02dc0d9010203ac068813101b203ac03c805b020e0204091834301ce19548dd80710142037402f81b880b703ac073865501b2021402d4123810a0364073865501d6054402dd27103de02dc0b4805b0245054606c808101d601e48dd8107019a017c0a840cd8006577c0dc81da80bf04fc04380cd09020fc402f415181d646ec06c8079010205160a480ba824700fc23490af129217cc0ba40bb800606ac05d8de481cf03640758123027e039a068c05f08ea0342073c0b7093901e693c80e712b60e7403c41398afa22dc0948780825f03740fa813b1d89048e93387ff11fa1904097910b010e021424b40eba22203640328523233e1ffc45e8b1f221603ac04280ae81d701942918655233e03ac45e8b1f2c16035409181ab0e421c644a7825304b209746fa831b277103ae03285232c1617bc45e80eb02f20fc41a181568247048c60581a517f5048e09d81a71aa903ae032812301d6148c32a81c928b6473403b412380ca148c040862a801706cc0e6800b02763b9a00dc01b1b9d045606a813b039d04060c1819f1de503b66f4817b1bc5037e70f8e1d02f6388a068c3f10146025a067c50f1c6d02ee75981671e5d01360268deb0176034204ac0010112039492f804309ee11bc2328d4703ce17cc04a80e9019e135a068cf51033e3dba05dc0bb009a071a05dcf65232e02043be81150261))) (q (ReplayFast.packedGroup 6 0x7402f800100e201ec70b4003800a0004035802f0006068c00d80a9008a2e3c0278e8880070004035800300f64d24002802f0002002a003c055000201ac004800d002e00e400395cd00a5001e02a8015000e00240068017007200040358005004631e4327864b006e0124037804d1c9e1b743ca8064800f0034004801700720004003807b0046193c0094007801a001c0048017007201ec01182250061001e0048017000201ac024800100d6002400b803906ce008c327807b000e068c0189543002641ca006c009000201ac01a800d0032007c8ea800f0072093c024812a803f0004035801900120084014876d0362007c02c8061222a45040014029800a0024000804b00a200a401d8494805300b424a4021800a0064000833100f600f4016876d02fe1254028401fa33e06c200cc009005e010cae6400d800201ac0068027005d0036000802b001a00040848005000201ac8cf8009015a002c00c8130801b009c006401580aa000400a8033003e31e401480090042005a014c01f004e003463c800100d6002401780210079003663c91d5000201ac004802f06620034010c0390045007e013800100d6007c0148075001200140208011004201441d3858b011e511c02787e30fd2412c42e845d0ab6016c0da40298002049402b8eb4803f01d4002804100220084028858b011e511c02787e30fd2412c42e845d0ab61574a0b801f060a04c200fc01f00e6017200ac055000201ac0a381bf002a519c0138077000a04c401f804704ea0b1c3d48b6b14c600a45dd403f80e201d4010806d00ae023c1c680e0802b00fc1e18009002900fe002887d00d200040a38021071a01dc09883070e621d1c01f805080ef00040358011000a044c017819900a1007616382bb0049002e005801c80a3002c02840418016010203ac00b035501b6005885480cf002c08e402180160082032c00b1735018e00586a480bf002c16a405d80162d1202dc12d0031005699e828303b21d1400a405780f204c2025c0ad01f901260058c70808700046a64039800206ea012c00b1629008e00586708037008c5c440198002009200bc0010f0d00560008788800b0024002400f866200f2006c00103d5001600080050ed21e1c0dd8783001600e4338864f02a60952002c00100d60014005800e800b02dc002800d008600040cd80230152342c83f80ef111601b4064400f961e02dc002800d008600040cd80690d4a005c746810d02663992002c0b700860ec4000819b0046064c9048005001e068437c80c307b600540c28187072e1fec00b801a801b008c0e58001008617a405b802307e200040cd812121d24a8400c800c804b00940c4404780162f12017c0090002431411f87888043294c0ad8a70801f000408b4009805e0004004804b004100261a4804b0012000403d81ea80130004025800f00120d2403d88bd013642a4ad940098292012c007802f0002002403a402f869201ea00ec01102160142007c34700ae06b4078804b000201ac001802f003a01d4049818d002211d40f7823f0f6a0134296841308b2003a017c057009600048ea81ad00d6000c024848700b601c45f28047015a05dc04e802f2c761dfa023c001047e1dfc603804680b701ac65f81e9002201c460380fb02ee014202bccc900970d24025405580023db2025c07b000201ac00180711be601ec002800b009501465e78bcd0f522e3a025c00100d631c4008804d000601c405b8111218a03ec015848f179a1b746f6401d83e606a400e81b71ca1007600e80f1020a024c04390c4803b01ac00e4047813603fc47e4043804604c201fc80303a500f600081b08063008c00582d7020600c2017c04b005d00eea87911480230014024803b2692004201dc03b000200d405b802300062acc0c986f903420054061818704663ad201dd3490046000c000803500922f142548bc70b4e01c40878b3300f60d1c83f814d0d4a005c58086cf009a089c17c890880730e541a683b105ba1da42938181023e24f201ac001006702dc0cd403180023c82016c1710049009e05b8110804b001404d8061004a02dc000811112aa06c419883490f0d0096005800100c2476c034865d013d008e0008135004601ac0124023a596008c1a4806123b606ec0a59238804b008c0308349004a06c41988786804b02dc011811112a9008e035802306a21e1c060818b031213f48cf80568047008c0058351259606ec00986708047193c030960b004500860ac8f62803701e472f4017802e05ac0468a60802f05ac580401586de00ea008c0671789003e730803d1b69002e0248004801302e447e400581320006004800500021df48bb8016801300043be91770012006c076818302763d3a004c00b01b200048bb800902921ed2004c00500021df40ed800500021dd43be80bd01020364004806900b6008400a88fd001e004405f40219806058464a4015804e00540b080ce8013036423a8008802f035408a81de802b00cc01a401184b6306408c400f91fa300c60080da801702040018087001301dc002c0d9010202f4000800b22ee022404d8049000a0024007825f2546174c01884292a1e00440aa8014801f020405e8001001645dc026877b0eea123c04d8003092222f43be802700e2376c6f48def1bda36e40e2864702fa183c392867304ee) (q (ReplayFast.packedGroup 1 0x2a40008e74800b00040358010800700240018131000201ac002806300220144017800b009e45548028e8900ce02443d480248013000c09880052126) (ReplayFast.packedGroup 0 0x4e01540038003000201ac0d1800502d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36124 : (runProg 6 (evenMask 217) (s36124,get4 s36124 0) p36124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h91 h100 h103 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36124 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3500,Z7746,(R u1 Z16 1)⟩,⟨(R u20 Z994 20),(R (R (R Z5019 u62 62) u100 100) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1736,Z5998,Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R Z6805 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1177,Z5217,Z1177,Z1177⟩,⟨Z1974,Z6204,Z1974,Z1974⟩,⟨Z2746,Z6971,Z2746,Z2746⟩⟩,⟨⟨Z486,Z4087,Z486,Z486⟩,⟨Z1345,(R (R Z5479 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2184,Z6428,Z2184,Z2184⟩,⟨Z2865,(R (R (R Z7404 u16 16) u44 44) u80 80),Z2865,Z2865⟩⟩,⟨⟨(R Z612 u80 80),(R Z4563 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5713 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6624,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7487 u16 16) u80 80) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7799 u44 44),(R u65 Z34 65)⟩,⟨(R u20 Z1010 20),Z5059,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1789,Z6050,Z1789,Z1789⟩,⟨(R u113 Z2550 113),(R Z6832 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,Z3795,Z293,Z293⟩,⟨(R u20 Z1202 20),Z5264,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2026 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2782 u126 126),(R (R Z7173 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z506,(R (R Z4184 u62 62) u126 126),Z506,Z506⟩,⟨(R u91 Z1395 91),Z5536,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2223,Z6470,Z2223,Z2223⟩,⟨(R Z2891 u128 128),(R (R (R Z7427 u16 16) u44 44) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4666 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1552 u126 126),(R (R (R Z5759 u62 62) u100 100) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2386 45),Z6680,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3260 u128 128),(R Z7547 u44 44),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R (R Z5113 u62 62) u126 126),Z1111,Z1111⟩,⟨(R Z1843 u44 44),Z6084,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2587 49),Z6857,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3842,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R (R Z5312 u62 62) u126 126),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u103 Z2059 103),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2819 103),Z7240,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z542,Z4318,Z542,Z542⟩,⟨(R u91 Z1442 91),(R (R Z5579 u62 62) u126 126),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u124 Z2274 124),Z6512,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2976 124),(R (R Z7447 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z776,(R (R Z4732 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1594 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2456 u44 44),Z6755,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3330,Z7644,Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3699,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z5163 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1948,Z6146,Z1948,Z1948⟩,⟨Z2628,(R Z6910 u44 44),Z2628,Z2628⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3881,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u93 Z1287 93),Z5442,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2159 u44 44),Z6366,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2844,Z7344,Z2844,Z2844⟩⟩,⟨⟨Z567,(R (R Z4415 u62 62) u126 126),Z567,Z567⟩,⟨(R u29 Z1476 29),(R Z5616 u100 100),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),Z6564,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3031 124),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z929,Z4965,Z929,Z929⟩,⟨(R (R Z1658 u80 80) u128 128),Z5960,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2493 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3437,(R Z7698 u44 44),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R Z7751 u44 44),(R u65 Z21 65)⟩,⟨(R u20 Z998 20),Z5025,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1758,Z6006,Z1758,Z1758⟩,⟨(R u113 Z2519 113),(R Z6811 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3761,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1182,Z5224,Z1182,Z1182⟩,⟨(R u103 Z2006 103),Z6226,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2757,(R Z6994 u44 44),Z2757,Z2757⟩⟩,⟨⟨Z492,(R (R Z4116 u62 62) u126 126),Z492,Z492⟩,⟨Z1352,Z5493,Z1352,Z1352⟩,⟨Z2188,Z6436,Z2188,Z2188⟩,⟨Z2870,(R (R Z7408 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4583 u62 62) u100 100) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),(R Z6640 u44 44),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7494 u44 44),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7822 u44 44) u128 128),(R u1 Z40 1)⟩,⟨Z1042,Z5072,Z1042,Z1042⟩,⟨(R Z1815 u100 100),Z6058,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2554 113),(R Z6838 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3813,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u20 Z1206 20),(R Z5273 u100 100),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2030,(R (R Z6304 u16 16) u80 80),Z2030,Z2030⟩,⟨(R Z2786 u126 126),(R (R Z7188 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z510,Z4210,Z510,Z510⟩,⟨(R u91 Z1407 91),Z5541,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2230,Z6478,Z2230,Z2230⟩,⟨(R u113 Z2921 113),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4686 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z5777 u62 62) u100 100) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),(R Z6708 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3273,Z7572,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3652,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1118,(R (R Z5125 u62 62) u126 126),Z1118,Z1118⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6108,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2591 49),(R Z6863 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3848,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1229,Z5425,Z1229,Z1229⟩,⟨(R u45 Z2084 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2823 103),(R Z7265 u44 44),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u91 Z546 91),Z4334,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u124 (R u91 Z1449 91) 124),(R (R Z5586 u62 62) u126 126),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨Z2281,Z6536,Z2281,Z2281⟩,⟨Z2992,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4919 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1628,(R (R Z5841 u62 62) u126 126),Z1628,Z1628⟩,⟨(R (R Z2460 u16 16) u44 44),Z6760,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3339,(R Z7660 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),Z3715,(R u20 (R u8 Z147 8) 20),(R u20 (R u8 Z147 8) 20)⟩,⟨Z1145,(R (R Z5176 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1957,Z6156,Z1957,Z1957⟩,⟨(R u20 Z2647 20),(R (R Z6933 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u65 Z441 65),Z3890,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z5460,Z1307,Z1307⟩,⟨Z2165,Z6382,Z2165,Z2165⟩,⟨Z2848,Z7356,Z2848,Z2848⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4442,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6580,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4977 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5974,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2500 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3455,Z7707,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7771,(R u65 Z25 65)⟩,⟨(R u20 Z1002 20),Z5041,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1762 u100 100),Z6020,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2524 49),Z6819,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3765,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1194,Z5234,Z1194,Z1194⟩,⟨(R u103 Z2010 103),Z6252,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2763,(R (R Z7068 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z498,Z4146,Z498,Z498⟩,⟨Z1356,(R (R Z5501 u62 62) u126 126),Z1356,Z1356⟩,⟨(R Z2210 u44 44),Z6450,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2878,(R (R Z7412 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4599,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),(R (R Z6652 u44 44) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7505 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z61,Z3618,Z61,Z61⟩,⟨(R u93 Z1076 93),(R Z5092 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z6068,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3818,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1210,Z5280,Z1210,Z1210⟩,⟨Z2044,(R (R Z6310 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2792,(R (R Z7193 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨Z517,Z4220,Z517,Z517⟩,⟨(R u91 Z1411 91),Z5555,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2237,(R Z6492 u128 128),Z2237,Z2237⟩,⟨Z2946,(R (R (R Z7437 u16 16) u44 44) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z722,(R (R Z4703 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5785 u100 100),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6717,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3318,(R Z7605 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1124,Z5144,Z1124,Z1124⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6120,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2605 113),(R (R Z6868 u44 44) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3853,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5430,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2116 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2830 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z551,(R (R Z4362 u62 62) u126 126),Z551,Z551⟩,⟨(R u124 Z1458 124),Z5603,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2297 45),(R Z6544 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3016,(R (R Z7456 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4935 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1632 u16 16),(R (R Z5855 u62 62) u126 126),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2482 u128 128),Z6770,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3395,(R (R Z7672 u44 44) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3721,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1154,(R (R Z5188 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1965,Z6182,Z1965,Z1965⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z6937 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,⟨Z1321,(R Z5466 u100 100),Z1321,Z1321⟩,⟨Z2174,Z6408,Z2174,Z2174⟩,⟨Z2853,(R Z7370 u44 44),Z2853,Z2853⟩⟩,⟨⟨Z593,Z4525,Z593,Z593⟩,⟨(R u93 Z1489 93),Z5637,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6596,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3086 124),(R (R Z7475 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4989 u62 62) u126 126),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5982,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,(R Z7722 u128 128),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3538,(R Z7778 u44 44),(R u65 Z29 65)⟩,⟨(R u20 Z1006 20),(R (R Z5052 u62 62) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1774,Z6034,Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z6823,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3773,Z283,Z283⟩,⟨Z1198,(R (R Z5245 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u103 Z2021 103),Z6280,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2773,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z502,Z4164,Z502,Z502⟩,⟨(R u91 Z1388 91),(R (R Z5508 u62 62) u126 126),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2218,Z6460,Z2218,Z2218⟩,⟨(R Z2887 u128 128),(R (R Z7421 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z671,(R (R Z4615 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1529 93),(R (R Z5748 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2381 u126 126),Z6664,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3235,(R Z7515 u44 44),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1091,Z5104,Z1091,Z1091⟩,⟨Z1831,(R Z6076 u44 44),Z1831,Z1831⟩,⟨(R u49 Z2577 49),(R Z6849 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3824,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u20 Z1214 20),(R (R Z5301 u62 62) u126 126),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u8 Z2048 8),(R (R Z6318 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2815,(R (R Z7197 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4248 u62 62) u126 126),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1425,(R (R Z5570 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2241,Z6502,Z2241,Z2241⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R (R Z7443 u16 16) u80 80) u128 128),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4716 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5800 u62 62) u126 126),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3325,Z7618,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,(R Z5150 u100 100),Z1134,Z1134⟩,⟨Z1940,Z6132,Z1940,Z1940⟩,⟨(R u113 Z2615 113),(R Z6877 u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3866,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5436,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2136,Z6354,Z2136,Z2136⟩,⟨Z2840,(R (R Z7301 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z557 91),Z4378,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1472 29),(R Z5611 u100 100),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2301 45),Z6552,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3026 124),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z908,Z4957,Z908,Z908⟩,⟨(R Z1654 u128 128),(R (R Z5868 u62 62) u126 126),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z6779 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3420,(R Z7690 u44 44),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3737,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1169,Z5211,Z1169,Z1169⟩,⟨Z1969,Z6194,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,(R Z4082 u100 100),Z475,Z475⟩,⟨Z1335,Z5474,Z1335,Z1335⟩,⟨Z2179,Z6418,Z2179,Z2179⟩,⟨Z2858,(R (R Z7399 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z601,(R (R Z4547 u62 62) u126 126),Z601,Z601⟩,⟨(R u93 Z1493 93),Z5649,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6610,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3093 124),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u20 Z990 20),Z5011,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1729,Z5990,Z1729,Z1729⟩,⟨(R u113 Z2511 113),Z6795,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,Z7739,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z7748 u44 44),(R u1 Z18 1)⟩,⟨(R u20 Z995 20),(R Z5020 u100 100),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1737,Z6000,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z6806,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1179,Z5218,Z1179,Z1179⟩,⟨Z1975,(R Z6208 u44 44),Z1975,Z1975⟩,⟨Z2750,(R Z6975 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z488,Z4099,Z488,Z488⟩,⟨Z1347,Z5489,Z1347,Z1347⟩,⟨Z2185,Z6430,Z2185,Z2185⟩,⟨Z2866,(R (R Z7405 u16 16) u80 80),Z2866,Z2866⟩⟩,⟨⟨(R Z613 u80 80),(R Z4564 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),(R Z6628 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R (R Z7488 u16 16) u80 80) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3594,(R (R Z7802 u44 44) u128 128),Z35⟩,⟨(R u20 Z1012 20),(R Z5063 u100 100),(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨(R Z1791 u39 39),Z6052,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3799,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1203,(R (R Z5266 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u103 Z2027 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2783,Z7179,Z2783,Z2783⟩⟩,⟨⟨Z507,Z4187,Z507,Z507⟩,⟨(R u91 Z1396 91),Z5537,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2224,Z6472,Z2224,Z2224⟩,⟨(R Z2892 u128 128),(R (R Z7428 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z696,(R (R Z4667 u62 62) u126 126),Z696,Z696⟩,⟨Z1553,(R Z5760 u100 100),Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R Z6688 u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3261 u128 128),(R (R Z7551 u44 44) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z5117 u100 100),Z1114,Z1114⟩,⟨Z1871,Z6088,Z1871,Z1871⟩,⟨(R u49 Z2588 49),Z6858,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3843,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u20 Z1219 20),Z5420,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2064 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2820,(R Z7241 u44 44),Z2820,Z2820⟩⟩,⟨⟨Z543,Z4326,Z543,Z543⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5580,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2275,Z6516,Z2275,Z2275⟩,⟨(R u124 Z2986 124),(R (R Z7448 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4907,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),Z5810,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6756,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3333,Z7646,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,Z5164,Z1142,Z1142⟩,⟨Z1950,Z6148,Z1950,Z1950⟩,⟨(R u20 Z2638 20),(R (R Z6917 u16 16) u80 80),(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5455,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2160 u44 44),Z6368,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2845,Z7345,Z2845,Z2845⟩⟩,⟨⟨Z568,(R (R Z4416 u62 62) u126 126),Z568,Z568⟩,⟨(R u29 Z1477 29),Z5618,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),(R Z6568 u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u91 Z3032 91) 124),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4968,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5964,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3451,Z7699,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R (R Z7753 u44 44) u128 128),(R u65 Z22 65)⟩,⟨(R u20 Z999 20),(R (R Z5027 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1759 u100 100),Z6008,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2521 113),Z6812,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z256,Z3762,Z256,Z256⟩,⟨Z1184,Z5226,Z1184,Z1184⟩,⟨(R u103 Z2007 103),(R Z6232 u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2758 u62 62),Z7011,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z495,Z4123,Z495,Z495⟩,⟨Z1353,(R (R Z5497 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2189,Z6440,Z2189,Z2189⟩,⟨Z2872,(R (R Z7409 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4584 u62 62) u100 100) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1502 29),Z5724,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),(R Z6644 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7495,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R (R Z7831 u44 44) u128 128),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z5088,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z6060,Z1819,Z1819⟩,⟨(R u113 Z2555 113),Z6839,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3814,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z2041,(R (R Z6306 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2787,(R (R Z7190 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z511,Z4211,Z511,Z511⟩,⟨(R u91 Z1408 91),(R Z5542 u100 100),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2231,Z6480,Z2231,Z2231⟩,⟨(R u113 Z2927 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4687 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5781 u62 62) u100 100) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6712 u128 128),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3274,Z7580,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3654,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1119,Z5126,Z1119,Z1119⟩,⟨(R u109 Z1905 109),(R (R Z6110 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),(R Z6864 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3849,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1231,Z5426,Z1231,Z1231⟩,⟨Z2107,(R (R Z6334 u16 16) u80 80),Z2107,Z2107⟩,⟨(R u103 Z2827 103),Z7266,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z547,Z4336,Z547,Z547⟩,⟨Z1451,(R Z5598 u100 100),Z1451,Z1451⟩,⟨(R u124 Z2284 124),Z6538,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z2997 u126 126),(R (R Z7453 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4920,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1629 u16 16),(R (R Z5845 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6762,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3392,(R Z7667 u44 44),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3716,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1146,(R (R Z5181 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1961,(R Z6168 u128 128),Z1961,Z1961⟩,⟨(R Z2649 u60 60),(R (R Z6934 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3958,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,(R (R Z5462 u62 62) u126 126),Z1309,Z1309⟩,⟨Z2166,Z6402,Z2166,Z2166⟩,⟨Z2849,Z7357,Z2849,Z2849⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4462 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),Z5624,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6584,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u91 Z3044 91),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z934,Z4978,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5976,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3456,(R Z7713 u44 44),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,Z7774,(R u65 Z26 65)⟩,⟨(R u20 Z1003 20),(R (R Z5045 u62 62) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1763,Z6024,Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6820,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z3767,Z267,Z267⟩,⟨Z1195,Z5238,Z1195,Z1195⟩,⟨(R u103 Z2011 103),Z6262,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2764,(R (R Z7070 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z499,(R Z4151 u100 100),Z499,Z499⟩,⟨Z1357,Z5502,Z1357,Z1357⟩,⟨(R Z2211 u44 44),Z6452,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2879,(R (R Z7415 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4607,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5742,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6654,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,Z7506,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z5093,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z6070,Z1825,Z1825⟩,⟨Z2574,Z6843,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z308 8),Z3820,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1211 8),(R (R Z5283 u62 62) u126 126),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2045 8),(R (R Z6312 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2796,(R (R Z7194 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z519,Z4227,Z519,Z519⟩,⟨(R u91 Z1412 91),(R (R Z5557 u62 62) u126 126),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2238,Z6494,Z2238,Z2238⟩,⟨Z2966,(R (R Z7438 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4704 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5788 u62 62) u100 100) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),Z6723,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3319,(R Z7612 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,(R (R Z5146 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1924,Z6122,Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z6869,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3854,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5432,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z2121 109),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2832 103),(R (R Z7297 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4363 u62 62) u126 126),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1468 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z6546,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3022 u27 27) u60 60),(R (R Z7457 u16 16) u80 80),(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨Z883,Z4952,Z883,Z883⟩,⟨Z1637,(R (R Z5858 u62 62) u126 126),Z1637,Z1637⟩,⟨(R Z2483 u80 80),Z6771,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3397,(R Z7686 u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3724,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1155,(R (R Z5192 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1966,Z6184,Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,Z4065,Z465,Z465⟩,⟨Z1322,(R Z5467 u100 100),Z1322,Z1322⟩,⟨Z2175,Z6410,Z2175,Z2175⟩,⟨Z2854,Z7371,Z2854,Z2854⟩⟩,⟨⟨Z595,Z4526,Z595,Z595⟩,⟨(R u93 Z1490 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R Z6600 u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3087 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u91 Z980 91),Z5003,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z5984,Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,Z7733,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,(R (R Z7781 u44 44) u128 128),(R u65 Z30 65)⟩,⟨(R u20 Z1007 20),Z5053,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1786 u39 39),(R (R Z6042 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2532 49),Z6829,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z3782,Z290,Z290⟩,⟨Z1199,Z5246,Z1199,Z1199⟩,⟨(R u103 Z2022 103),(R Z6292 u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2776,Z7113,Z2776,Z2776⟩⟩,⟨⟨Z503,Z4167,Z503,Z503⟩,⟨(R u91 Z1389 91),(R (R Z5519 u62 62) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2219,Z6464,Z2219,Z2219⟩,⟨(R Z2888 u128 128),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4616 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1531 93),Z5749,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6668,Z2382,Z2382⟩,⟨Z3237,Z7516,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z5106,Z1095,Z1095⟩,⟨Z1834,Z6078,Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z6850,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,Z3826,Z343,Z343⟩,⟨(R u8 Z1215 8),Z5302,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2049 8),(R (R Z6320 u16 16) u80 80),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2816 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z538 u27 27),Z4250,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u20 Z1427 20),Z5573,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2269,Z6504,Z2269,Z2269⟩,⟨(R Z2970 u60 60),(R (R Z7444 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4720,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5801,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u109 Z2424 109),Z6748,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3326,(R Z7622 u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1135,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1135,Z1135⟩,⟨Z1943,Z6136,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z6880 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3868,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨Z2156,Z6356,Z2156,Z2156⟩,⟨Z2841,(R (R Z7302 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z558 91),Z4380,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1473 29),(R Z5612 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),Z6556,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3028 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z926,Z4959,Z926,Z926⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5871 u62 62) u126 126),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6780 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3427,Z7691,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3738,(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1172,(R Z5212 u100 100),Z1172,Z1172⟩,⟨Z1971,Z6198,Z1971,Z1971⟩,⟨Z2731,(R (R Z6942 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z476,(R Z4083 u100 100),Z476,Z476⟩,⟨Z1336,Z5475,Z1336,Z1336⟩,⟨Z2180,Z6420,Z2180,Z2180⟩,⟨Z2859,(R (R Z7400 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z605,(R (R Z4548 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1494 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6612,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3094 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u20 Z991 20),(R Z5014 u100 100),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1730,Z5992,Z1730,Z1730⟩,⟨(R u113 Z2512 113),(R Z6799 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,(R Z7741 u44 44),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R Z7749 u44 44),(R u65 Z19 65)⟩,⟨(R u20 Z996 20),Z5022,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1755,(R Z6002 u44 44),Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z6807,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3759,Z244,Z244⟩,⟨Z1180,(R (R Z5220 u62 62) u126 126),Z1180,Z1180⟩,⟨Z1976,Z6210,Z1976,Z1976⟩,⟨(R Z2755 u62 62),(R Z6985 u44 44),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z489,(R (R Z4114 u62 62) u126 126),Z489,Z489⟩,⟨Z1348,Z5490,Z1348,Z1348⟩,⟨Z2186,Z6432,Z2186,Z2186⟩,⟨Z2867,(R (R Z7406 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z614 u80 80),(R Z4576 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1499 93),Z5718,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),(R Z6632 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3102 124),Z7489,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,Z7803,(R u1 Z36 1)⟩,⟨(R u20 Z1014 20),Z5064,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u103 Z1808 103),Z6054,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),Z6834,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3810,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u8 Z1204 8),Z5267,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2028 103),(R (R Z6302 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2784 u126 126),Z7180,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z508,Z4194,Z508,Z508⟩,⟨(R u91 Z1400 91),Z5538,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2225,Z6474,Z2225,Z2225⟩,⟨(R u49 Z2895 49),(R (R Z7429 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z714,(R (R Z4668 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1555 29),(R Z5770 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6692,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3263,Z7552,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1116,Z5118,Z1116,Z1116⟩,⟨(R u45 Z1879 45),Z6090,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2589 49),Z6861,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3845,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5422,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2070,(R (R Z6328 u16 16) u80 80),Z2070,Z2070⟩,⟨(R u103 Z2821 103),Z7257,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4329 u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1445 91),(R (R Z5582 u62 62) u126 126),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u124 Z2278 124),Z6520,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z2987 124),(R (R Z7449 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4908,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R (R Z5812 u62 62) u126 126),Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6757 u44 44),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3335,Z7652,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1143,Z5173,Z1143,Z1143⟩,⟨Z1951,Z6152,Z1951,Z1951⟩,⟨(R u20 Z2641 20),(R Z6925 u44 44),(R u20 Z2641 20),(R u20 Z2641 20)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5457,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2162 u44 44),(R Z6374 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2846,(R Z7346 u44 44),Z2846,Z2846⟩⟩,⟨⟨Z573,(R Z4431 u100 100),Z573,Z573⟩,⟨(R u29 Z1483 29),Z5620,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z6572,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3033 124),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4969 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3452,(R Z7705 u44 44),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,Z7754,(R u65 Z23 65)⟩,⟨(R u20 Z1000 20),Z5028,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1760 u100 100),Z6012,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2522,Z6813,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z261 8),Z3763,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1186,Z5231,Z1186,Z1186⟩,⟨(R u103 Z2008 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2759 u62 62),(R Z7017 u44 44),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z496,Z4138,Z496,Z496⟩,⟨Z1354,Z5498,Z1354,Z1354⟩,⟨Z2205,Z6444,Z2205,Z2205⟩,⟨Z2873,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4588 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z5734,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),(R Z6648 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7496,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,Z5089,Z1065,Z1065⟩,⟨Z1821,Z6062,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z6840,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨(R u20 Z1208 20),(R Z5276 u100 100),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2042,(R (R Z6308 u16 16) u80 80),Z2042,Z2042⟩,⟨Z2789,(R (R Z7191 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨Z512,(R Z4215 u100 100),Z512,Z512⟩,⟨(R u91 Z1409 91),(R Z5547 u100 100),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2235,Z6484,Z2235,Z2235⟩,⟨(R u113 Z2933 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4688 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5782 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6714,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3284,Z7582,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1121,Z5139,Z1121,Z1121⟩,⟨(R u109 Z1906 109),Z6114,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),(R Z6865 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3850,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1236,Z5427,Z1236,Z1236⟩,⟨(R u109 Z2110 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,(R (R Z7277 u44 44) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u91 Z548 91),Z4354,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u124 Z1452 124),Z5599,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2287 124),Z6540,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z2999,(R (R (R Z7454 u16 16) u44 44) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4923,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1630 u16 16),(R (R Z5848 u62 62) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2466,(R (R Z6764 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3393,(R Z7668 u44 44),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3718,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1147,(R (R Z5185 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1962,(R (R Z6174 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u124 Z2659 124),(R (R Z6935 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4050,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1310,Z5463,Z1310,Z1310⟩,⟨Z2170,Z6404,Z2170,Z2170⟩,⟨Z2851,Z7362,Z2851,Z2851⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4463 u62 62) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),Z5632,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6588,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3080 124),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z936,Z4980,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,(R Z7715 u44 44),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3534,(R Z7776 u44 44),(R u65 Z27 65)⟩,⟨(R u20 Z1004 20),Z5046,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1765,(R Z6028 u128 128),Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z6821,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z3769,Z281,Z281⟩,⟨Z1196,Z5240,Z1196,Z1196⟩,⟨(R u103 Z2013 103),Z6264,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2770,(R (R Z7074 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z500,(R Z4152 u100 100),Z500,Z500⟩,⟨Z1358,(R (R Z5504 u62 62) u126 126),Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z6454,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2882,(R (R (R Z7416 u16 16) u44 44) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4608,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z6656,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3216,Z7507,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R (R Z5100 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z6072,Z1828,Z1828⟩,⟨Z2575,Z6846,Z2575,Z2575⟩⟩,⟨⟨Z340,Z3821,Z340,Z340⟩,⟨(R u20 Z1212 20),Z5284,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u8 Z2046 8),(R (R Z6314 u16 16) u80 80),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2809,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z525,(R (R Z4246 u62 62) u126 126),Z525,Z525⟩,⟨Z1413,Z5558,Z1413,Z1413⟩,⟨Z2239,Z6496,Z2239,Z2239⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7439 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4714 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),Z5797,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),(R Z6724 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3320,(R Z7613 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,Z5147,Z1132,Z1132⟩,⟨Z1936,Z6124,Z1936,Z1936⟩,⟨(R u113 Z2613 113),(R Z6873 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3855,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1251 u72 72),(R Z5433 u100 100),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2122 109),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2833 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4364 u62 62) u126 126),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1470 29),Z5607,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z6548,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7459 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u20 Z894 20),Z4953,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1643,(R (R Z5862 u62 62) u126 126),Z1643,Z1643⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6772 u44 44),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3399,Z7688,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3733,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1158,Z5208,Z1158,Z1158⟩,⟨Z1967,Z6188,Z1967,Z1967⟩,⟨(R u49 Z2693 49),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z471,Z4071,Z471,Z471⟩,⟨Z1323,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1323,Z1323⟩,⟨Z2176,Z6412,Z2176,Z2176⟩,⟨Z2856,Z7383,Z2856,Z2856⟩⟩,⟨⟨Z599,Z4530,Z599,Z599⟩,⟨(R u93 Z1491 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),Z6606,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3088 124),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z981,Z5008,Z981,Z981⟩,⟨Z1723,Z5986,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6793,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3464,(R Z7734 u44 44),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3542,(R Z7797 u44 44),(R u65 Z31 65)⟩,⟨(R u20 Z1008 20),(R (R Z5056 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1787 u39 39),(R (R Z6044 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2548,Z6830,Z2548,Z2548⟩⟩,⟨⟨Z291,Z3793,Z291,Z291⟩,⟨Z1200,(R Z5258 u100 100),Z1200,Z1200⟩,⟨(R u103 Z2024 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2779,(R Z7121 u44 44),Z2779,Z2779⟩⟩,⟨⟨Z504,(R (R Z4182 u62 62) u126 126),Z504,Z504⟩,⟨(R u91 Z1391 91),(R Z5532 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2220,(R Z6466 u44 44),Z2220,Z2220⟩,⟨Z2889,(R (R Z7423 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z693 u16 16),Z4619,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R Z6672 u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3258 u128 128),(R Z7524 u44 44),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z5108,Z1107,Z1107⟩,⟨Z1837,Z6080,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6854,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3829,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1216,(R (R Z5305 u62 62) u126 126),Z1216,Z1216⟩,⟨(R u8 Z2050 8),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2817,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z539,Z4314,Z539,Z539⟩,⟨(R u20 Z1430 20),(R (R Z5575 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 Z2271 124),(R Z6508 u44 44),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7445 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4730 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z5805 u62 62) u126 126),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2435,(R (R Z6749 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3327,(R Z7636 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1136,Z5158,Z1136,Z1136⟩,⟨Z1946,(R Z6142 u44 44),Z1946,Z1946⟩,⟨(R u113 Z2617 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3875,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5439,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R Z2157 u44 44),Z6358,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2842,(R (R Z7305 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z560,(R (R Z4413 u62 62) u126 126),Z560,Z560⟩,⟨(R u29 Z1474 29),(R Z5613 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z6558,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R Z7463 u16 16) u80 80),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z927,Z4962,Z927,Z927⟩,⟨(R (R Z1656 u80 80) u128 128),Z5954,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2491 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,Z7692,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3739,(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1173,Z5213,Z1173,Z1173⟩,⟨Z1972,Z6200,Z1972,Z1972⟩,⟨Z2734,(R (R Z6944 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z478,(R Z4084 u100 100),Z478,Z478⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨Z2182,(R Z6424 u44 44),Z2182,Z2182⟩,⟨Z2860,(R (R Z7402 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨Z606,(R Z4555 u100 100),Z606,Z606⟩,⟨(R u93 Z1495 93),(R Z5708 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z6616,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3098 124),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u20 Z992 20),(R Z5016 u100 100),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1731,Z5994,Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z6800,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,Z7742,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R Z7750 u44 44),(R u65 Z20 65)⟩,⟨(R u20 Z997 20),Z5023,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1756,(R Z6004 u44 44),Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z6810,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨Z1181,Z5221,Z1181,Z1181⟩,⟨(R u103 Z2004 103),Z6212,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2756 u62 62),Z6993,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z491,(R (R Z4115 u62 62) u126 126),Z491,Z491⟩,⟨Z1350,(R (R Z5492 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2187,Z6434,Z2187,Z2187⟩,⟨Z2869,(R (R Z7407 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z615,(R (R (R Z4582 u62 62) u100 100) u126 126),Z615,Z615⟩,⟨Z1500,Z5721,Z1500,Z1500⟩,⟨(R u45 Z2334 45),(R Z6636 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7490,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7818 u44 44),(R u1 Z39 1)⟩,⟨(R u20 Z1015 20),(R (R Z5071 u62 62) u126 126),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u103 Z1809 103),Z6056,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z6835,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3811,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1205,(R Z5268 u100 100),Z1205,Z1205⟩,⟨(R u103 Z2029 103),(R (R Z6303 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2785 u126 126),(R Z7181 u44 44),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z509,Z4203,Z509,Z509⟩,⟨(R u91 Z1406 91),(R (R Z5540 u62 62) u126 126),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2229,Z6476,Z2229,Z2229⟩,⟨(R u49 Z2907 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z716,Z4680,Z716,Z716⟩,⟨(R u29 Z1556 29),(R (R (R Z5772 u62 62) u100 100) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),(R Z6700 u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3272,(R Z7571 u44 44),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1117,Z5122,Z1117,Z1117⟩,⟨(R Z1894 u39 39),(R Z6100 u128 128),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6862 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3847,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u8 Z1221 8),Z5424,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z6330 u16 16) u80 80),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2822,Z7259,Z2822,Z2822⟩⟩,⟨⟨Z545,(R Z4332 u100 100),Z545,Z545⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5583,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u124 Z2280 124),(R Z6532 u128 128),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z2988 124),(R (R Z7451 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4911 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1627 u16 16),(R (R Z5816 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2459 u16 16),Z6758,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3337,Z7654,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨Z1144,Z5174,Z1144,Z1144⟩,⟨Z1954,Z6154,Z1954,Z1954⟩,⟨(R u20 Z2644 20),(R (R Z6932 u16 16) u80 80),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),Z5459,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2164,Z6378,Z2164,Z2164⟩,⟨Z2847,Z7354,Z2847,Z2847⟩⟩,⟨⟨Z579,(R Z4432 u100 100),Z579,Z579⟩,⟨(R u93 Z1484 93),Z5621,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R Z6576 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4970,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5972 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2499 49),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3454,Z7706,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,Z7770,(R u65 Z24 65)⟩,⟨(R u20 Z1001 20),(R (R Z5040 u62 62) u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1761 u100 100),Z6016,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2523 49),(R Z6817 u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3764,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1193,(R (R Z5233 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u103 Z2009 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2760 u62 62),Z7060,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z497,Z4139,Z497,Z497⟩,⟨Z1355,Z5499,Z1355,Z1355⟩,⟨Z2209,(R Z6448 u128 128),Z2209,Z2209⟩,⟨Z2876,(R (R Z7411 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4595,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R (R Z6650 u44 44) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7501,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z5091,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z6064,Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R Z6841 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3817,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u8 Z1209 8),Z5278,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2043 8),(R (R Z6309 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2791,(R (R Z7192 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z513,Z4219,Z513,Z513⟩,⟨(R u91 Z1410 91),(R (R (R Z5549 u62 62) u100 100) u126 126),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2236,Z6488,Z2236,Z2236⟩,⟨Z2942,(R (R Z7436 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4702 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z5784 u62 62) u100 100) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3286 u60 60) u62 62),(R Z7587 u128 128),(R (R Z3286 u60 60) u62 62),(R (R Z3286 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3660,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1122,Z5143,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6118,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2604 113),(R Z6867 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3852,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1242,(R (R Z5429 u62 62) u126 126),Z1242,Z1242⟩,⟨(R u109 Z2115 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2829 103),Z7278,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u91 Z550 91),Z4356,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u124 Z1455 124),Z5601,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2290 u100 100),(R Z6542 u44 44),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3011,(R (R Z7455 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4926,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1631 u16 16),(R (R Z5852 u62 62) u126 126),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2472,Z6769,Z2472,Z2472⟩,⟨Z3394,(R Z7670 u44 44),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3719,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1148,Z5186,Z1148,Z1148⟩,⟨Z1963,Z6178,Z1963,Z1963⟩,⟨(R u124 Z2665 124),(R (R Z6936 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,⟨Z1315,(R Z5464 u100 100),Z1315,Z1315⟩,⟨Z2171,Z6406,Z2171,Z2171⟩,⟨Z2852,Z7364,Z2852,Z2852⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4514 u100 100),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6592,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3082 124),(R (R Z7474 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z962 u27 27),(R Z4981 u100 100),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5980,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,(R (R Z7717 u44 44) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7777 u44 44),(R u65 Z28 65)⟩,⟨(R u20 Z1005 20),(R (R Z5049 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1773,Z6032,Z1773,Z1773⟩,⟨(R u49 Z2528 49),(R Z6822 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z282,Z3771,Z282,Z282⟩,⟨Z1197,Z5242,Z1197,Z1197⟩,⟨(R u103 Z2016 103),(R Z6268 u44 44),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2772,(R (R Z7080 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z501,Z4155,Z501,Z501⟩,⟨Z1359,Z5505,Z1359,Z1359⟩,⟨Z2217,Z6456,Z2217,Z2217⟩,⟨Z2885,(R (R Z7417 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4613 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z5746,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z6660,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3234,(R Z7511 u128 128),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z5101,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,(R Z6074 u44 44),Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6848,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3823,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u20 (R u8 Z1213 8) 20),(R (R Z5296 u62 62) u126 126),(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨Z2047,(R (R Z6316 u16 16) u80 80),Z2047,Z2047⟩,⟨(R Z2810 u39 39),(R (R Z7196 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z530,(R (R Z4247 u62 62) u126 126),Z530,Z530⟩,⟨(R u20 Z1424 20),Z5568,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2240,Z6500,Z2240,Z2240⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7442 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4715 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),Z5798,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6731,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3323,(R (R Z7617 u44 44) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,(R Z5148 u100 100),Z1133,Z1133⟩,⟨Z1937,Z6128,Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z6874,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3861,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5434,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2133,Z6350,Z2133,Z2133⟩,⟨Z2835,(R (R (R Z7300 u16 16) u44 44) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z556,Z4366,Z556,Z556⟩,⟨(R u29 Z1471 29),(R Z5610 u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2300 45),Z6550,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3024 u27 27) u60 60),(R (R (R Z7460 u16 16) u80 80) u128 128),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨Z903,Z4955,Z903,Z903⟩,⟨(R Z1653 u80 80),(R (R Z5864 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6773,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3417,Z7689,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3735,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1167,Z5209,Z1167,Z1167⟩,⟨Z1968,Z6190,Z1968,Z1968⟩,⟨(R u113 Z2708 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,Z4078,Z472,Z472⟩,⟨Z1327,(R Z5472 u100 100),Z1327,Z1327⟩,⟨Z2177,Z6416,Z2177,Z2177⟩,⟨Z2857,(R (R Z7398 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z600,(R (R Z4546 u62 62) u126 126),Z600,Z600⟩,⟨(R u93 Z1492 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),Z6608,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3092 124),(R (R Z7481 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5010 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1726,Z5988,Z1726,Z1726⟩,⟨(R u113 Z2510 113),Z6794,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,Z7735,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7798 u44 44),(R u65 Z32 65)⟩,⟨(R u20 Z1009 20),Z5058,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1788 u39 39),Z6046,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2549 113),Z6831,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3794,Z292,Z292⟩,⟨Z1201,Z5259,Z1201,Z1201⟩,⟨(R u103 Z2025 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2781 u126 126),(R Z7130 u44 44),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z505,(R (R Z4183 u62 62) u126 126),Z505,Z505⟩,⟨(R u91 Z1394 91),Z5533,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2222,(R Z6468 u44 44),Z2222,Z2222⟩,⟨(R Z2890 u128 128),(R (R Z7426 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4620,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5757 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6676,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3259 u128 128),(R Z7546 u44 44),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z5109,Z1108,Z1108⟩,⟨(R Z1840 u44 44),Z6082,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2586 49),(R Z6856 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3830,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u8 Z1217 8),(R (R Z5308 u62 62) u126 126),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 Z2058 103),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2818,(R Z7237 u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u91 Z541 91),Z4316,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1440 91),Z5576,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2272,Z6510,Z2272,Z2272⟩,⟨(R u124 Z2975 124),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4731 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z5806,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2449,Z6754,Z2449,Z2449⟩,⟨Z3328,Z7643,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,Z5160,Z1137,Z1137⟩,⟨Z1947,(R Z6144 u44 44),Z1947,Z1947⟩,⟨Z2626,(R (R Z6902 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3880,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u93 Z1286 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2158 u44 44),Z6362,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2843,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z565,(R (R Z4414 u62 62) u126 126),Z565,Z565⟩,⟨(R u29 Z1475 29),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),Z6560,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3030 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z928,(R (R Z4964 u62 62) u126 126),Z928,Z928⟩,⟨(R (R Z1657 u80 80) u128 128),Z5956,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2492 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3436,Z7697,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3741,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1175,Z5215,Z1175,Z1175⟩,⟨Z1973,Z6202,Z1973,Z1973⟩,⟨Z2737,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2737,Z2737⟩⟩,⟨⟨Z483,Z4086,Z483,Z483⟩,⟨Z1344,Z5477,Z1344,Z1344⟩,⟨Z2183,Z6426,Z2183,Z2183⟩,⟨Z2864,(R (R Z7403 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z611,(R Z4556 u100 100),Z611,Z611⟩,⟨(R u93 Z1496 93),(R Z5710 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z6620,Z2329,Z2329⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7486 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u20 Z993 20),(R Z5017 u100 100),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1735,Z5996,Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6801,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,Z7743,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36124 ok36124)
