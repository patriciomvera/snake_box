import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s25440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953073193006) (lf 57349) (lf 57349)) (node (lf 93091568025198314593337364) (lf 1130504671472320532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 9076734923155465437220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3293449)) (node (node (lf 9740205152083120300038) (lf 17047683198) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 2056363) (lf 1130531062973005892) (lf 2056363) (lf 2056363)) (node (lf 942147) (lf 1153049060304551992) (lf 942147) (lf 942147)) (lf 3473749)) (node (node (lf 12282159251) (lf 1144008871808598060) (lf 12282159251) (lf 12282159251)) (node (lf 44535120453641) (lf 1153030365385375752) (lf 44535120453641) (lf 44535120453641)) (lf 17114718383) (lf 16643547152)) (node (node (lf 59926403964965) (lf 9298239989218691383372) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449665551) (lf 6124994653782087483412) (lf 7449665551) (lf 7449665551)) (lf 1144050661371592886) (lf 95663954444304))) (node (node (node (lf 1409359877) (lf 116560447045686) (lf 1409359877) (lf 1409359877)) (node (lf 9002857885867424645268) (lf 1130517865746268182) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 1153022670817132582) (lf 761931) (lf 761931)) (lf 3211559)) (node (node (lf 81000834017446539126980612) (lf 109955995140136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362592303) (lf 1130533262801600592) (lf 4362592303) (lf 4362592303)) (node (lf 1958087) (lf 1153035867104346182) (lf 1958087) (lf 1958087)) (lf 3539297)) (node (node (lf 1515657) (lf 1117009267900710964) (lf 1515657) (lf 1515657)) (node (lf 128106595147973) (lf 1153022669072302092) (lf 128106595147973) (lf 128106595147973)) (lf 141303419347177) (lf 17046683715)) (node (node (lf 8707709976289488486564) (lf 137998775836694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 1153035863748902932) (lf 62127843418185) (lf 62127843418185)) (lf 1024123) (lf 1144024264971190288))) (node (node (node (lf 13221666949) (lf 112163608428616) (lf 13221666949) (lf 13221666949)) (node (lf 9076626847213796245654) (lf 1130534359494672422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 8560226090190170095654) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 44531361898509) (lf 1135019264605519912) (lf 44531361898509) (lf 44531361898509)) (node (lf 581699) (lf 1130538761970434152) (lf 581699) (lf 581699)) (node (lf 16175145161) (lf 1153056760375722092) (lf 16175145161) (lf 16175145161)) (lf 3375473)) (node (node (lf 12081004709) (lf 1144024264971190336) (lf 12081004709) (lf 12081004709)) (node (lf 630859) (lf 792724803412082702) (lf 630859) (lf 630859)) (lf 68727329415221) (lf 963886874261880899)) (node (node (lf 105015240155279) (lf 140754333794312) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 891809493309505558) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902398014) (lf 1144052852273938448))) (node (node (node (lf 13355786375) (lf 16644735060) (lf 13355786375) (lf 13355786375)) (node (lf 1007677) (lf 1130512370469748792) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 1062958375522631750) (lf 8523620447) (lf 8523620447)) (lf 3260741)) (node (node (lf 14295408787) (lf 1144052852273938472) (lf 14295408787) (lf 14295408787)) (node (lf 116561924366468) (lf 828759097586679816) (lf 116561924366468) (lf 116561924366468)) (lf 139104127393965) (lf 3441021)) (node (node (lf 57727112241189) (lf 8855392028460266979400) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 7674674275065304383502) (lf 130306155323589) (lf 130306155323589)) (lf 69826975260759) (lf 13422362640)) (node (node (lf 16107577516) (lf 1130485979371716622) (lf 16107577516) (lf 16107577516)) (node (lf 134704470204565) (lf 828759099465728036) (lf 134704470204565) (lf 134704470204565)) (lf 1157564759124410608) (lf 112161729380396)))) (node (node (node (node (lf 286727) (lf 100067638165556) (lf 286727) (lf 286727)) (node (lf 134702322573461) (lf 137998642118676) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653068439) (lf 9076861023945032040484) (lf 135804653068439) (lf 135804653068439)) (lf 3293453)) (node (node (lf 109960357789828) (lf 94564442800168) (lf 109960357789828) (lf 109960357789828)) (node (lf 8389140541) (lf 1130538759554515012) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 891820484265033796) (lf 7047258181) (lf 7047258181)) (lf 3277145)) (node (node (lf 14429905047) (lf 954858784957300782) (lf 14429905047) (lf 14429905047)) (node (lf 48933703852101) (lf 1044909887320686600) (lf 48933703852101) (lf 48933703852101)) (lf 62129856946257) (lf 12080144436)) (node (node (lf 11068532865973856059404) (lf 9372081008709192351820) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12322920488879407054862) (lf 792724803814735892) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 141303956300009) (lf 1144013269854748688))) (node (node (node (lf 2483134469) (lf 16644489270) (lf 2483134469) (lf 2483134469)) (node (lf 65424767508503) (lf 1130534358420930582) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 8560172046994641551398) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457321)) (node (node (lf 11610988677) (lf 918844280247222312) (lf 11610988677) (lf 11610988677)) (node (lf 8523341871) (lf 1130538760359821392) (lf 8523341871) (lf 8523341871)) (node (lf 1630375) (lf 1044949469739286608) (lf 1630375) (lf 1630375)) (lf 3342691)) (node (node (lf 1810573) (lf 900819985864589366) (lf 1810573) (lf 1810573)) (node (lf 128106595147913) (lf 9076861010750892507148) (lf 128106595147913) (lf 128106595147913)) (lf 141303419347121) (lf 131948912074792)) (node (node (lf 8707709976289488437388) (lf 1130494775062216712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418129) (lf 7674584207470803320854) (lf 62127843418129) (lf 62127843418129)) (lf 2072701) (lf 136353132675088))) (node (node (node (lf 1006706695) (lf 138551887888456) (lf 1006706695) (lf 1006706695)) (node (lf 31339772813353) (lf 138001058758712) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820749) (lf 9076734924254977064998) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 1225023080250834952) (lf 136353669611560) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 46734412161093) (lf 1130538762238869612) (lf 46734412161093) (lf 46734412161093)) (lf 7449976939) (lf 3195253)) (node (node (lf 1368103) (lf 136353132675136) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 747675609374965774) (lf 59928820162629) (lf 59928820162629)) (lf 13724904574675183108148) (lf 117654187327555)) (node (node (lf 131403384938639) (lf 138000521592844) (lf 131403384938639) (lf 131403384938639)) (node (lf 117661972979858) (lf 7674737329858134196246) (lf 117661972979858) (lf 117661972979858)) (lf 141304358887615) (lf 524328))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (node (lf 1007679) (lf 1130533261190987832) (lf 1007679) (lf 1007679)) (node (lf 17114587351) (lf 1071971072335528016) (lf 17114587351) (lf 17114587351)) (lf 3260743)) (node (node (lf 1482901) (lf 9297969755648862617644) (lf 1482901) (lf 1482901)) (node (lf 14430052551) (lf 140749300629512) (lf 14430052551) (lf 14430052551)) (lf 138554371571884) (lf 3359103)) (node (node (lf 31338833158153) (lf 1117010368754532424) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629957) (lf 7305793436785970806798) (lf 130306960629957) (lf 130306960629957)) (lf 1684415537856004182) (lf 786448)) (node (node (lf 12148170899) (lf 1130511268139532302) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 140749300858916) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304157634800) (lf 131952938975276)))) (node (node (node (node (lf 1138821) (lf 12080382004) (lf 1138821) (lf 1138821)) (node (lf 134702591025301) (lf 1130537656821645332) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 936845490657034278) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162391)) (node (node (lf 9597722763) (lf 900818886352863272) (lf 9597722763) (lf 9597722763)) (node (lf 12685058221) (lf 1130531063107223622) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 8560226106682844512324) (lf 7852564549) (lf 7852564549)) (lf 3490139)) (node (node (lf 10134659209) (lf 1144009971320225838) (lf 10134659209) (lf 10134659209)) (node (lf 48933166948361) (lf 792711609138135052) (lf 48933166948361) (lf 48933166948361)) (lf 1657386792662171728) (lf 13690830915)) (node (node (lf 95119232770189) (lf 1144050659022061652) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448785) (lf 8560036929110215540756) (lf 5436448785) (lf 5436448785)) (lf 136905641238713) (lf 116553870213136))) (node (node (node (lf 9463472261) (lf 13690830912) (lf 9463472261) (lf 9463472261)) (node (lf 101717107957927) (lf 138000521805862) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 7674737338654227218470) (lf 2056413) (lf 2056413)) (lf 3506477)) (node (node (lf 1171471) (lf 1080973869248479272) (lf 1171471) (lf 1171471)) (node (lf 139650796011694) (lf 138004547862616) (lf 139650796011694) (lf 139650796011694)) (node (lf 62129453998121) (lf 9076861048134287851600) (lf 62129453998121) (lf 62129453998121)) (lf 3260777)) (node (node (lf 1351717) (lf 918834385984782390) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 6124994650483552600078) (lf 128107132035209) (lf 128107132035209)) (lf 132506789224625) (lf 112155286855744)) (node (node (lf 11142328850567594852390) (lf 1130512367248523272) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192721) (lf 7674593214670058078230) (lf 62128917192721) (lf 62128917192721)) (lf 14020088513050138345532) (lf 136353669611536))) (node (node (node (lf 1543626759) (lf 13690994764) (lf 1543626759) (lf 1543626759)) (node (lf 12416639157) (lf 16845766744) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 9076861025044543668262) (lf 16980353237) (lf 16980353237)) (lf 3408193)) (node (node (lf 945853788350218387) (lf 1144031961552699432) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 97926681115941660810297348) (lf 140754334679156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727060930637) (lf 3277175)) (node (node (lf 10846928731713944436742) (lf 117654187327552) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 100344827939109294114947140) (lf 9076545759876487626766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 136905641074869) (lf 139646433230915)) (node (node (lf 8781505959783715651726) (lf 1130517865075179532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610133) (lf 792724804888477732) (lf 64327403610133) (lf 64327403610133)) (lf 9445881521099733975230) (lf 2031656))) (node (node (node (lf 1122313) (lf 16107044960) (lf 1122313) (lf 1122313)) (node (lf 1548467) (lf 140749836845083) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 17181311064) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391821)) (node (node (lf 14295670933) (lf 900814489917128748) (lf 14295670933) (lf 14295670933)) (node (lf 117661167575174) (lf 7305793433487435923464) (lf 117661167575174) (lf 117661167575174)) (lf 69826572574767) (lf 3506559)) (node (node (lf 10920940896786378440740) (lf 954875277631717452) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8117504253868195217548) (lf 8707754993589701623822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140204444672183) (lf 17046683664)) (node (node (lf 31339638579237) (lf 1130533258372415502) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 1153022670682914852) (lf 48934106587207) (lf 48934106587207)) (lf 3252619) (lf 98967723868206)))) (node (node (node (node (lf 1204363) (lf 139650057355316) (lf 1204363) (lf 1204363)) (node (lf 6936804533563976614036) (lf 138000521674774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 7231952430489609371686) (lf 53332287348809) (lf 53332287348809)) (lf 3260709)) (node (node (lf 909820592747806859) (lf 100062001020968) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16980091053) (lf 1130538759688732742) (lf 16980091053) (lf 16980091053)) (node (lf 2023657) (lf 1044942872669519940) (lf 2023657) (lf 2023657)) (lf 3408225)) (node (node (lf 12416376969) (lf 98962489475124) (lf 12416376969) (lf 12416376969)) (node (lf 57729796874249) (lf 96766419206156) (lf 57729796874249) (lf 57729796874249)) (lf 132507192074417) (lf 786499)) (node (node (lf 103915728511117) (lf 1117024663345430614) (lf 103915728511117) (lf 103915728511117)) (node (lf 7584096337) (lf 1153022669609173012) (lf 7584096337) (lf 7584096337)) (lf 1121531563521933496) (lf 109957605818384))) (node (node (node (lf 10000375941) (lf 16107044928) (lf 10000375941) (lf 10000375941)) (node (lf 105015642742935) (lf 1130517866820010022) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 8781541983078813581350) (lf 1728715) (lf 1728715)) (lf 3522863)) (node (node (lf 95667109314694) (lf 954875276826345512) (lf 95667109314694) (lf 95667109314694)) (node (lf 175926223028284) (lf 17181925464) (lf 175926223028284) (lf 175926223028284)) (node (lf 1621353596925313064) (lf 140753863868504) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3244397)) (node (node (lf 88255274378863047984037892) (lf 1135007169977778230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044945627757707400) (lf 792723703900438542) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9445818463007429755056) (lf 954875276826345539)) (node (node (lf 97318524510351) (lf 1130533257969762312) (lf 97318524510351) (lf 97318524510351)) (node (lf 16107839692) (lf 8781397859094644441110) (lf 16107839692) (lf 16107839692)) (lf 9445872513899808129212) (lf 131948912312336))) (node (node (node (lf 4765048839) (lf 139651667968076) (lf 4765048839) (lf 4765048839)) (node (lf 136351858475188) (lf 138005085290612) (lf 136351858475188) (lf 136351858475188)) (node (lf 2072797) (lf 891820490170613828) (lf 2072797) (lf 2072797)) (lf 3547567)) (node (node (lf 10182981059645083369476) (lf 136355548889128) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 116561924391109) (lf 7674584199774221926408) (lf 116561924391109) (lf 116561924391109)) (lf 110016382146554406048989228) (lf 3219847)) (node (node (lf 11745419399) (lf 7822338331533634011208) (lf 11745419399) (lf 11745419399)) (node (lf 100344827939109294114897932) (lf 936845489046421518) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136355885252788) (lf 11677319184)) (node (node (lf 11879694508) (lf 1130534357749841932) (lf 11879694508) (lf 11879694508)) (node (lf 102762974726248130400632852) (lf 7674593222366639472676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304359002353) (lf 98967589650476))) (node (node (node (lf 9740061023700435124228) (lf 16644964464) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1564843) (lf 1130517868833275972) (lf 1564843) (lf 1564843)) (node (lf 1585320401323098192) (lf 1153029269094957112) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359055)) (node (node (lf 1237015) (lf 8855392013067104190508) (lf 1237015) (lf 1237015)) (node (lf 57729259987013) (lf 1153029265873731592) (lf 57729259987013) (lf 57729259987013)) (lf 13503584177088541573166) (lf 112155286855696)) (node (node (lf 11745468587) (lf 1080976068271931468) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 1153035863346249742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114783959) (lf 918828887084204048)) (node (node (lf 64325255864341) (lf 140754333843470) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 8560226089090658467876) (lf 65426915254295) (lf 65426915254295)) (lf 3547567) (lf 112161863598126))))) (node (node (node (node (node (lf 155653) (lf 16644423726) (lf 155653) (lf 155653)) (node (lf 101716973740197) (lf 1130511268542185492) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1153035864822644772) (lf 118211661586583) (lf 118211661586583)) (lf 3326217)) (node (node (lf 9740205152083120300036) (lf 139654889193596) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1126004373065187498) (lf 1130533261996294212) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 13060808272824710479906) (lf 9076861034940148318264) (lf 13060808272824710479906) (lf 13060808272824710479906)) (lf 3359063)) (node (node (lf 14429642899) (lf 819750796135940142) (lf 14429642899) (lf 14429642899)) (node (lf 57730333745223) (lf 936823495189987336) (lf 57730333745223) (lf 57730333745223)) (lf 139654084812974) (lf 139646432993296)) (node (node (lf 11068316684945203691532) (lf 9372026965513663807564) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12322920488879407054918) (lf 792716007721582612) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 141303956300021) (lf 98960341893136))) (node (node (node (lf 2483101701) (lf 117659958689846) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 137998776336406) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 7305793449980110340134) (lf 761883) (lf 761883)) (lf 3260711)) (node (node (lf 9887797121270128132100) (lf 116553870213160) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8523358271) (lf 1130534362313244752) (lf 8523358271) (lf 8523358271)) (node (lf 1958055) (lf 1044943972181147718) (lf 1958055) (lf 1958055)) (lf 3162467)) (node (node (lf 101165137297544) (lf 963869282746941492) (lf 101165137297544) (lf 101165137297544)) (node (lf 110514274869385) (lf 936825694213242892) (lf 110514274869385) (lf 110514274869385)) (lf 132507057856721) (lf 112155286634531)) (node (node (lf 8707655931444491223180) (lf 1130480481410842632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388905489) (lf 140747421188116) (lf 44535388905489) (lf 44535388905489)) (lf 1040507) (lf 954875276826345488))) (node (node (node (lf 13221798021) (lf 116561655005256) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651826838) (lf 1130537658029604902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 8707800042780114944038) (lf 6510321749) (lf 6510321749)) (lf 3178809)) (node (node (lf 44531361898505) (lf 1144026463994478632) (lf 44531361898505) (lf 44531361898505)) (node (lf 614467) (lf 140754334580840) (lf 614467) (lf 614467)) (lf 16712016073) (lf 3408241)) (node (node (lf 11544076420) (lf 954875276826345536) (lf 11544076420) (lf 11544076420)) (node (lf 13758980235) (lf 7231871352502177021966) (lf 13758980235) (lf 13758980235)) (lf 68727329300533) (lf 116554675683395)) (node (node (lf 131403519221903) (lf 1130481581190922252) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 936845489583292438) (lf 14430150867) (lf 14430150867)) (lf 14093884496544365527102) (lf 11543085096))) (node (node (node (lf 10134610055) (lf 138552693194836) (lf 10134610055) (lf 10134610055)) (node (lf 516147) (lf 1130517868027969592) (lf 516147) (lf 516147)) (node (lf 778327) (lf 1071965574777389126) (lf 778327) (lf 778327)) (lf 3342661)) (node (node (lf 12147925139) (lf 783720899605282860) (lf 12147925139) (lf 12147925139)) (node (lf 1630279) (lf 936845488643768328) (lf 1630279) (lf 1630279)) (lf 138554573168844) (lf 3473789)) (node (node (lf 31338833174537) (lf 1117009269242888264) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 828740402667782158) (lf 114912724033677) (lf 114912724033677)) (lf 69826975260727) (lf 13690830864)) (node (node (lf 1466419) (lf 1130494775464869902) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 891809494249029668) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304291885304) (lf 116559775957036)))) (node (node (node (node (lf 548871) (lf 12080119860) (lf 548871) (lf 548871)) (node (lf 103916265447589) (lf 1130531059751780372) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 828759099599945766) (lf 135804116066455) (lf 135804116066455)) (lf 3457297)) (node (node (lf 1138699) (lf 136350984929320) (lf 1138699) (lf 1138699)) (node (lf 4094074925) (lf 140754334285892) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 8560181070686570725444) (lf 7047258149) (lf 7047258149)) (lf 3342681)) (node (node (lf 118209782145171) (lf 1080959575597514798) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729796874309) (lf 140746615881736) (lf 57729796874309) (lf 57729796874309)) (lf 62129856913489) (lf 12214362166)) (node (node (lf 11068532865973856010252) (lf 1117010369559838804) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1712209) (lf 7231871355800711905300) (lf 1712209) (lf 1712209)) (lf 141303956299961) (lf 100062001020944))) (node (node (node (lf 4630618117) (lf 138550679928886) (lf 4630618117) (lf 4630618117)) (node (lf 65424633159703) (lf 1130537656955863062) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 8707745999584586399782) (lf 1827037) (lf 1827037)) (lf 3391789)) (node (node (lf 13758472325) (lf 954873077803057192) (lf 13758472325) (lf 13758472325)) (node (lf 12819292335) (lf 140751447654427) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 1098992666073038928) (lf 1908841) (lf 1908841)) (lf 3178857)) (node (node (lf 120958896734348) (lf 954863182198341686) (lf 120958896734348) (lf 120958896734348)) (node (lf 128107132035269) (lf 6124985643284297842702) (lf 128107132035269) (lf 128107132035269)) (lf 132507057660081) (lf 16643547176)) (node (node (lf 1433647) (lf 138000521560072) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 792724803948953622) (lf 62128917192777) (lf 62128917192777)) (lf 14020088513050675347548) (lf 1135019264605519888))) (node (node (node (lf 1543577607) (lf 139651399532616) (lf 1543577607) (lf 1543577607)) (node (lf 35737953558569) (lf 138001864065092) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369941) (lf 1044926379995103270) (lf 8389369941) (lf 8389369941)) (lf 3391803)) (node (node (lf 1543675923) (lf 1135023662652096552) (lf 1543675923) (lf 1543675923)) (node (lf 97926681115943860034904130) (lf 1130537662861443182) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1941613) (lf 3228021)) (node (node (lf 30239724216359) (lf 1135019264605519936) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 8560036925811680657422) (lf 44535388872717) (lf 44535388872717)) (lf 13724936101521842143284) (lf 136353803845699)) (node (node (lf 7010555477762724118670) (lf 1130504670935449612) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 1153030366324899862) (lf 1744981) (lf 1744981)) (lf 140204310388927) (lf 13422362664))) (node (node (node (lf 13355901063) (lf 16644751446) (lf 13355901063) (lf 13355901063)) (node (lf 417835) (lf 1130534360702631992) (lf 417835) (lf 417835)) (node (lf 17047478486) (lf 140751448440912) (lf 17047478486) (lf 17047478486)) (lf 3293511)) (node (node (lf 1745045) (lf 819749696624312364) (lf 1745045) (lf 1745045)) (node (lf 118210990497927) (lf 7674674271766769500168) (lf 118210990497927) (lf 118210990497927)) (lf 1135039063399170220) (lf 3383707)) (node (node (lf 57728185999397) (lf 1080973869248675912) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793800333) (lf 7674737325460087685134) (lf 121509793800333) (lf 121509793800333)) (lf 1684411689229533238) (lf 16107044880)) (node (node (lf 12282388627) (lf 1130512367651176462) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 7305739405685070168100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075) (lf 16644407340)))) (node (node (node (node (lf 1204357) (lf 131953475846196) (lf 1204357) (lf 1204357)) (node (lf 103915996881045) (lf 1130538756333289492) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 96768164036646) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277079)) (node (node (lf 13624254603) (lf 954862082686615592) (lf 13624254603) (lf 13624254603)) (node (lf 1548469) (lf 1130533262130511942) (lf 1548469) (lf 1548469)) (node (lf 7852564517) (lf 8707800059272789360708) (lf 7852564517) (lf 7852564517)) (lf 3539291)) (node (node (lf 12416376981) (lf 819754094670823476) (lf 12416376981) (lf 12416376981)) (node (lf 57729259970569) (lf 7674584201973245181964) (lf 57729259970569) (lf 57729259970569)) (lf 1657386792527921232) (lf 14227767363)) (node (node (lf 103915728511141) (lf 1080981565830070358) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223433) (lf 891809493175287828) (lf 6510223433) (lf 6510223433)) (lf 141303956185273) (lf 6442975248))) (node (node (node (lf 10000343173) (lf 14227767360) (lf 10000343173) (lf 10000343173)) (node (lf 105015777091751) (lf 1130504672680280102) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 891803991590617126) (lf 1827027) (lf 1827027)) (lf 3522861)) (node (node (lf 3154255887) (lf 136352864206888) (lf 3154255887) (lf 3154255887)) (node (lf 1441187619047702584) (lf 138004682096728) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621357445551784008) (lf 1153051260938453072) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3309929)) (node (node (lf 29140078370853) (lf 954863183003811894) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249747652) (lf 792716007318929422) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 141303419117745) (lf 6442999872)) (node (node (lf 11142328850567594852366) (lf 1130517864806744072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 132505178579145) (lf 747680007421476886) (lf 132505178579145) (lf 132505178579145)) (lf 141304224719085) (lf 1135023662652096528))) (node (node (node (lf 2617368583) (lf 131955086458956) (lf 2617368583) (lf 2617368583)) (node (lf 136901614297269) (lf 138004279984232) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810645) (lf 891813893100847160) (lf 1810645) (lf 1810645)) (lf 3473729)) (node (node (lf 1220629) (lf 131948912312360) (lf 1220629) (lf 1220629)) (node (lf 117111747322053) (lf 792710509358055432) (lf 117111747322053) (lf 117111747322053)) (lf 68727060930605) (lf 3342711)) (node (node (lf 10846928735012479320070) (lf 16643784768) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344237589254090412032012) (lf 1153012773601722382) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104664330421) (lf 1144046255204073539)) (node (node (lf 8781505959783715618958) (lf 137998105247756) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135043605) (lf 6789149506826970382372) (lf 64327135043605) (lf 64327135043605)) (lf 9445881521099197104318) (lf 16912449576))) (node (node (node (lf 22541129293831) (lf 2031712) (lf 22541129293831) (lf 22541129293831)) (node (lf 1548459) (lf 140749837393976) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348696) (lf 140753059053672) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457357)) (node (node (lf 12147925125) (lf 7822338316140471222316) (lf 12147925125) (lf 12147925125)) (node (lf 1646665) (lf 7674728314962298044424) (lf 1646665) (lf 1646665)) (lf 7584210991) (lf 3539327)) (node (node (lf 1400875) (lf 1117009269511323724) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 8781541969884674048014) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16712130775) (lf 100059182333968)) (node (node (lf 64324987412517) (lf 1130534357884059662) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232775721031) (lf 7674728330355460833316) (lf 52232775721031) (lf 52232775721031)) (lf 3285391) (lf 100067235512366)))) (node (node (node (node (lf 80273610948740) (lf 12214337590) (lf 80273610948740) (lf 80273610948740)) (node (lf 9002857885867424759956) (lf 1130504671606538262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 7305739406784581795878) (lf 53332287332425) (lf 53332287332425)) (lf 3309861)) (node (node (lf 1155085) (lf 1080963973643681832) (lf 1155085) (lf 1155085)) (node (lf 2072765) (lf 140754334302278) (lf 2072765) (lf 2072765)) (node (lf 1908935) (lf 140750642413636) (lf 1908935) (lf 1908935)) (lf 3473761)) (node (node (lf 1220745) (lf 136351521964084) (lf 1220745) (lf 1220745)) (node (lf 57730333745161) (lf 140749300662284) (lf 57730333745161) (lf 57730333745161)) (lf 141303419363537) (lf 16107044931)) (node (node (lf 130304007577741) (lf 1135043459901522006) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223377) (lf 7674728321559367811092) (lf 6510223377) (lf 6510223377)) (lf 1153058410315186360) (lf 1080973869248479248))) (node (node (node (lf 11074117765) (lf 2031680) (lf 11074117765) (lf 11074117765)) (node (lf 7010591510958326464662) (lf 137999850078246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 9002902911963730853926) (lf 2056403) (lf 2056403)) (lf 3391797)) (node (node (lf 11678113930) (lf 112156629106728) (lf 11678113930) (lf 11678113930)) (node (lf 175926223028280) (lf 1130533264412213352) (lf 175926223028280) (lf 175926223028280)) (node (lf 1621357445551554600) (lf 9076861061328427384936) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3260781)) (node (node (lf 88255274414891845003001860) (lf 109957605818432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044949476249747592) (lf 7305649321597894688782) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7986913395) (lf 112156629106755)) (node (node (lf 105015240155303) (lf 1130534357481406472) (lf 105015240155303) (lf 105015240155303)) (node (lf 16107839688) (lf 9002758787979561713686) (lf 16107839688) (lf 16107839688)) (lf 9335178535360133824700) (lf 138546787385360))) (node (node (node (lf 9597689991) (lf 117661971955796) (lf 9597689991) (lf 9597689991)) (node (lf 516157) (lf 138005219508342) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 936857585956028486) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 1243039680132456452) (lf 1135039055815114792) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 954875284611965060) (lf 1153011673687425032) (lf 954875284611965060) (lf 954875284611965060)) (lf 139104396091597) (lf 3375485)) (node (node (lf 100067236438150) (lf 8855355999663247949896) (lf 100067236438150) (lf 100067236438150)) (node (lf 114912724082885) (lf 96766553423886) (lf 114912724082885) (lf 114912724082885)) (lf 138554908508340) (lf 12080021520)) (node (node (lf 131953275027628) (lf 1130537656284774412) (lf 131953275027628) (lf 131953275027628)) (node (lf 117112149942421) (lf 747687704002871332) (lf 117112149942421) (lf 117112149942421)) (lf 141304358969585) (lf 100067101294636))) (node (node (node (lf 9740205138888510980100) (lf 138554572243056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2056383) (lf 107758045659163) (lf 2056383) (lf 2056383)) (node (lf 942181) (lf 1153030368606601272) (lf 942181) (lf 942181)) (lf 3457359)) (node (node (lf 47832446984199) (lf 1117010366875484204) (lf 47832446984199) (lf 47832446984199)) (node (lf 40136939708425) (lf 7674737322161552801800) (lf 40136939708425) (lf 40136939708425)) (lf 17114734831) (lf 116553870237712)) (node (node (lf 11611234443) (lf 136353132838988) (lf 11611234443) (lf 11611234443)) (node (lf 7449747527) (lf 140747018534926) (lf 7449747527) (lf 7449747527)) (lf 17114783927) (lf 94564442800144)) (node (node (lf 64324987297813) (lf 1130485979774369812) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 8707800041680603316260) (lf 65426781003847) (lf 65426781003847)) (lf 3178761) (lf 116559910174766))))) (node (node (node (node (node (lf 90119) (lf 138550143057966) (lf 90119) (lf 90119)) (node (lf 99517816152213) (lf 1130512368053829652) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 140748494929956) (lf 135804116164759) (lf 135804116164759)) (lf 3195149)) (node (node (lf 13490004103) (lf 900814488306286632) (lf 13490004103) (lf 13490004103)) (node (lf 4362575925) (lf 1130534361507938372) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 1153055657374416952) (lf 7315726437) (lf 7315726437)) (lf 3178841)) (node (node (lf 12282159239) (lf 918829987938271278) (lf 12282159239) (lf 12282159239)) (node (lf 48933166964745) (lf 8560226073697495678984) (lf 48933166964745) (lf 48933166964745)) (lf 1974385) (lf 11543273516)) (node (node (lf 11068532865973856059428) (lf 1135043459230433356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12322848423588385046542) (lf 6125057704176870785044) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 136905775554793) (lf 98962489376784))) (node (node (node (lf 4630585349) (lf 12214599734) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 1130531059885998102) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 7674728331454972461094) (lf 778315) (lf 778315)) (lf 3309863)) (node (node (lf 11610988683) (lf 6442975272) (lf 11610988683) (lf 11610988683)) (node (lf 4228309039) (lf 1098992666072973339) (lf 4228309039) (lf 4228309039)) (node (lf 2023623) (lf 140750776631366) (lf 2023623) (lf 2023623)) (lf 3195235)) (node (node (lf 1220749) (lf 1117010367412355124) (lf 1220749) (lf 1220749)) (node (lf 128107132035271) (lf 1153035863212032012) (lf 128107132035271) (lf 128107132035271)) (lf 132507057856689) (lf 117653515862051)) (node (node (lf 8707709976289488486540) (lf 1130481580922486792) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 9076861015148939018260) (lf 62128917192781) (lf 62128917192781)) (lf 2072827) (lf 112156629106704))) (node (node (node (lf 7231862348606289805445) (lf 13422559304) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515577) (lf 1130538757541249062) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 8781587019075087368230) (lf 6510321741) (lf 6510321741)) (lf 3211577)) (node (node (lf 44531361882121) (lf 963886874261880872) (lf 44531361882121) (lf 44531361882121)) (node (lf 680003) (lf 1130534364192292972) (lf 680003) (lf 680003)) (lf 136905372803273) (lf 3457393)) (node (node (lf 12080947332) (lf 112156629106752) (lf 12080947332) (lf 12080947332)) (node (lf 13691871370) (lf 7305658328797149446158) (lf 13691871370) (lf 13691871370)) (lf 68727329169461) (lf 136353669611587)) (node (node (lf 96218744414351) (lf 1130484879725854732) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 96767090294806) (lf 14295916691) (lf 14295916691)) (lf 141304358953199) (lf 11677319208))) (node (node (node (lf 11208351879) (lf 139652204838996) (lf 11208351879) (lf 11208351879)) (node (lf 516139) (lf 138001058037816) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 1107994371796418630) (lf 8523604055) (lf 8523604055)) (lf 3162439)) (node (node (lf 14295408787) (lf 7896017206044386557996) (lf 14295408787) (lf 14295408787)) (node (lf 5839069255) (lf 96766150770696) (lf 5839069255) (lf 5839069255)) (lf 138554573168812) (lf 3506557)) (node (node (lf 57728185999399) (lf 9298113886230101524552) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960662733) (lf 8781478919489890746382) (lf 130306960662733) (lf 130306960662733)) (lf 65428660084791) (lf 14227767312)) (node (node (lf 3691421747) (lf 138000521609230) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 936845490522816548) (lf 990909030104334484) (lf 990909030104334484)) (lf 141304291885296) (lf 117659287601196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112162266251316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716973625493) (lf 1130533258775068692) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 882802295128490022) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195157)) (node (node (lf 1006739467) (lf 900815587817930792) (lf 1006739467) (lf 1006739467)) (node (lf 8389107765) (lf 1130517868967493702) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 1153030369411907652) (lf 7852630117) (lf 7852630117)) (lf 3359067)) (node (node (lf 963870385950048390) (lf 136351119573038) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535120437257) (lf 1153049057083326472) (lf 44535120437257) (lf 44535120437257)) (lf 62129722695761) (lf 548928)) (node (node (lf 97318390292645) (lf 9371909876321398472788) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223437) (lf 7305658332095684329492) (lf 6510223437) (lf 6510223437)) (lf 141303956283625) (lf 109955995140112))) (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407855654) (lf 1130538756467507222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 8781532975879558823974) (lf 1810643) (lf 1810643)) (lf 3440941)) (node (node (lf 13758734477) (lf 963880277192015912) (lf 13758734477) (lf 13758734477)) (node (lf 17114325175) (lf 140754334384208) (lf 17114325175) (lf 17114325175)) (node (lf 62129454227529) (lf 1107999865461997648) (lf 62129454227529) (lf 62129454227529)) (lf 3211625)) (node (node (lf 303139) (lf 100062001102902) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 7305577264003856629774) (lf 114912455598217) (lf 114912455598217)) (lf 141303419314385) (lf 954862082686738484)) (node (node (lf 61026049777679) (lf 1130504670667014152) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 7231871356900223533078) (lf 53331750363153) (lf 53331750363153)) (lf 14020088513050675347516) (lf 1144026463994478608))) (node (node (node (lf 2617319431) (lf 116561923440716) (lf 2617319431) (lf 2617319431)) (node (lf 35737953542185) (lf 138001998282822) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 140748629147686) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 12013707411) (lf 1144030862041055272) (lf 12013707411) (lf 12013707411)) (node (lf 97926090784102505085681668) (lf 1130538762373087342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68727060930667) (lf 3277173)) (node (node (lf 88858040197222780681601030) (lf 136353669611584) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162573) (lf 8707610878401625505806) (lf 59928820162573) (lf 59928820162573)) (lf 139104933028053) (lf 131948912312387)) (node (node (lf 8781505959783715651750) (lf 1130511268005314572) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327403610181) (lf 936831191771381782) (lf 64327403610181) (lf 64327403610181)) (lf 9445881521099734106334) (lf 786472))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558540946620442) (lf 1130537659237564472) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332555800657) (lf 127555160834136) (lf 53332555800657) (lf 53332555800657)) (lf 3342663)) (node (node (lf 12147925125) (lf 94564442964012) (lf 12147925125) (lf 12147925125)) (node (lf 13490512007) (lf 828737104132898824) (lf 13490512007) (lf 13490512007)) (lf 1957999) (lf 3408255)) (node (node (lf 57727112224777) (lf 1144024264971386952) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 891790797451083790) (lf 130305886822541) (lf 130305886822541)) (lf 17114800375) (lf 2031632)) (node (node (lf 100067639189650) (lf 78071231373326) (lf 100067639189650) (lf 100067639189650)) (node (lf 1098999269653250196) (lf 7674674287159932289060) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195139) (lf 138550008840236)))) (node (node (node (node (lf 1138823) (lf 16644472884) (lf 1138823) (lf 1138823)) (node (lf 134702859460773) (lf 140754333892628) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553853078) (lf 1044931881714122790) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178789)) (node (node (lf 11476787339) (lf 98962489376808) (lf 11476787339) (lf 11476787339)) (node (lf 16980091061) (lf 1130534361642156102) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 9002947964452679057476) (lf 6778560549) (lf 6778560549)) (lf 3318163)) (node (node (lf 1237129) (lf 900818886352961588) (lf 1237129) (lf 1237129)) (node (lf 57730333810761) (lf 828759097855115276) (lf 57730333810761) (lf 57730333810761)) (lf 141303419363565) (lf 14362001475)) (node (node (lf 97318390243469) (lf 136353803927638) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965257) (lf 936845489449074708) (lf 7583965257) (lf 7583965257)) (lf 1153058410315284712) (lf 138546787123216))) (node (node (node (lf 11074084997) (lf 14362001472) (lf 11074084997) (lf 11074084997)) (node (lf 101717107859607) (lf 1130511269750145062) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 8560181054193896308774) (lf 1827019) (lf 1827019)) (lf 3359023)) (node (node (lf 95667109314694) (lf 1135017065582231592) (lf 95667109314694) (lf 95667109314694)) (node (lf 1441187619047702584) (lf 138005084799064) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621357445551783976) (lf 140753058463832) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3342697)) (node (node (lf 29140078338053) (lf 1080963973644025910) (lf 29140078338053) (lf 29140078338053)) (node (lf 936859236700815496) (lf 7305586271203111387150) (lf 936859236700815496) (lf 936859236700815496)) (lf 8892402629997261095088) (lf 954873077803057187)) (node (node (lf 11142328850567594819598) (lf 137997836812296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027423944) (lf 8560036930209727168534) (lf 14027423944) (lf 14027423944)) (lf 9445872513900345131196) (lf 1144030862041055248))) (node (node (node (lf 2617434119) (lf 16644669516) (lf 2617434119) (lf 2617434119)) (node (lf 16711622839) (lf 138004548419692) (lf 16711622839) (lf 16711622839)) (node (lf 16980353229) (lf 1044936280431722552) (lf 16980353229) (lf 16980353229)) (lf 3506497)) (node (node (lf 1243039678052057092) (lf 16643784744) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 117111478853765) (lf 792711608869699592) (lf 117111478853765) (lf 117111478853765)) (lf 62129722466349) (lf 3449251)) (node (node (lf 100617059360903) (lf 136355548889152) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827885064449117683724) (lf 828759097989333006) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 138555110105300) (lf 327696)) (node (node (lf 8781505959233624260750) (lf 1130531059214909452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632900) (lf 7231871364596804927524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9408965512754617893054) (lf 17046683688))) (node (node (node (lf 40133315338247) (lf 16912449632) (lf 40133315338247) (lf 40133315338247)) (node (lf 2056381) (lf 140754334187576) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 1108015262517346412) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490125)) (node (node (lf 14295408773) (lf 7896125292435443646508) (lf 14295408773) (lf 14295408773)) (node (lf 44535120453701) (lf 882780299661443080) (lf 44535120453701) (lf 44535120453701)) (lf 8523735147) (lf 548880)) (node (node (lf 3154485291) (lf 9298113888429124780108) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 9076689875064563744782) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16712130743) (lf 131948911853584)) (node (node (lf 31339638464533) (lf 1130537656418992142) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 7674737337554715590692) (lf 65426915254343) (lf 65426915254343)) (lf 3350935) (lf 11677466670)))) (node (node (node (node (lf 1089541) (lf 109963377180726) (lf 1089541) (lf 1089541)) (node (lf 9002839869819446395028) (lf 1130511268676403222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205854937160) (lf 7674674288259443916838) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3326245)) (node (node (lf 42334217707533) (lf 136351656099880) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564735) (lf 138002668650576) (lf 1564735) (lf 1564735)) (node (lf 1908903) (lf 9076861041537218084932) (lf 1908903) (lf 1908903)) (lf 3490145)) (node (node (lf 1515669) (lf 900818887963639860) (lf 1515669) (lf 1515669)) (node (lf 99135754527527676485877828) (lf 7674674273965792755724) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 141303419363505) (lf 2031683)) (node (node (lf 130303739076749) (lf 136355548889184) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965201) (lf 936830092259754004) (lf 7583965201) (lf 7583965201)) (lf 1153058410180968632) (lf 136352864206864))) (node (node (node (lf 13221601413) (lf 16912449600) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651925158) (lf 1130531060959739942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 9076689888258703278118) (lf 2056395) (lf 2056395)) (lf 3424565)) (node (node (lf 11678113926) (lf 1080976068271767592) (lf 11678113926) (lf 11678113926)) (node (lf 175926223011896) (lf 1130534363923857512) (lf 175926223011896) (lf 175926223011896)) (node (lf 13282160193960214593576) (lf 9076870070726705397868) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3162479)) (node (node (lf 99517413499013) (lf 136352864206912) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249731208) (lf 7674584203072756809742) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2007157) (lf 1080976068271767619)) (node (node (lf 97318524477583) (lf 1130537656016338952) (lf 97318524477583) (lf 97318524477583)) (node (lf 131955422757064) (lf 9076545764274534137878) (lf 131955422757064) (lf 131955422757064)) (lf 2089087) (lf 139646433230864))) (node (node (node (lf 10134560903) (lf 14227865684) (lf 10134560903) (lf 10134560903)) (node (lf 499755) (lf 17181925552) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 108863463030854) (lf 6510338135) (lf 6510338135)) (lf 3195205)) (node (node (lf 1220755) (lf 138555109113896) (lf 1220755) (lf 1220755)) (node (lf 112163609419908) (lf 792724803009429512) (lf 112163609419908) (lf 112163609419908)) (lf 139104396091565) (lf 3391869)) (node (node (lf 31338833174565) (lf 1117004871196311624) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 140749300678670) (lf 112713566560397) (lf 112713566560397)) (lf 1135043461982617780) (lf 12214255632)) (node (node (lf 131953275027628) (lf 1130538755796418572) (lf 131953275027628) (lf 131953275027628)) (node (lf 134705007206597) (lf 8560036937906308562980) (lf 134705007206597) (lf 134705007206597)) (lf 141304224751857) (lf 11543248940))) (node (node (node (lf 79791760605864921497911300) (lf 139654083887216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466539) (lf 107760394633284) (lf 1466539) (lf 1466539)) (node (lf 827459) (lf 1153035866164822072) (lf 827459) (lf 827459)) (lf 3539279)) (node (node (lf 1252047976952643590) (lf 1080958476085887020) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 48933703852103) (lf 891787498916200456) (lf 48933703852103) (lf 48933703852103)) (lf 16175194287) (lf 6442999824)) (node (node (lf 11745452171) (lf 1144026463994642508) (lf 11745452171) (lf 11745452171)) (node (lf 5436399631) (lf 9076861011850404134926) (lf 5436399631) (lf 5436399631)) (lf 140204310192311) (lf 1080958476085461008)) (node (node (lf 93089501971846011145191444) (lf 1130494775867523092) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 8781587017975575740452) (lf 65426780905495) (lf 65426780905495)) (lf 3211529) (lf 117659421818926))))) (node (node (node (node (node (lf 155655) (lf 139649654702126) (lf 155655) (lf 155655)) (node (lf 134702322573477) (lf 1130517865612050452) (lf 134702322573477) (lf 134702322573477)) (node (lf 122609976533143) (lf 1153049058962374692) (lf 122609976533143) (lf 122609976533143)) (lf 3244301)) (node (node (lf 13490004101) (lf 918828887084204072) (lf 13490004101) (lf 13490004101)) (node (lf 4362575917) (lf 1130537660042870852) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 7674737355146901635140) (lf 7852597349) (lf 7852597349)) (lf 3211609)) (node (node (lf 14429642887) (lf 8855355985369596788782) (lf 14429642887) (lf 14429642887)) (node (lf 57729259986953) (lf 1153035862943596552) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946281) (lf 11677491246)) (node (node (lf 11068532857727317475340) (lf 1144050658485190732) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12322920481182422974478) (lf 7674584206371291693076) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 136905775554745) (lf 1135006070465789968))) (node (node (node (lf 1409392645) (lf 131953610063926) (lf 1409392645) (lf 1409392645)) (node (lf 65424767508519) (lf 1130533258909286422) (lf 65424767508519) (lf 65424767508519)) (node (lf 614427) (lf 882796792335859750) (lf 614427) (lf 614427)) (lf 3326247)) (node (node (lf 13758472331) (lf 16643522600) (lf 13758472331) (lf 13758472331)) (node (lf 8523341879) (lf 1130537660848177232) (lf 8523341879) (lf 8523341879)) (node (lf 2023591) (lf 9076861042636729712710) (lf 2023591) (lf 2023591)) (lf 3228003)) (node (node (lf 1548437) (lf 136351522226228) (lf 1548437) (lf 1548437)) (node (lf 114912455614601) (lf 140746884317196) (lf 114912455614601) (lf 114912455614601)) (lf 141303419347153) (lf 131948911853603)) (node (node (lf 8707709974640019669132) (lf 1130484879457419272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395921) (lf 6125057705276382412822) (lf 53331750395921) (lf 53331750395921)) (lf 2089211) (lf 1080976068271767568))) (node (node (node (lf 1105927) (lf 16644636744) (lf 1105927) (lf 1105927)) (node (lf 35737953558581) (lf 140754334040102) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 9002947947960004640806) (lf 8389402717) (lf 8389402717)) (lf 3277113)) (node (node (lf 1225023080250851340) (lf 1080980466318344232) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1613893) (lf 1130537662727225452) (lf 1613893) (lf 1613893)) (lf 136355549880520) (lf 3482023)) (node (node (lf 98967590576260) (lf 1080976068271767616) (lf 98967590576260) (lf 98967590576260)) (node (lf 1679437) (lf 7674593210272011567118) (lf 1679437) (lf 1679437)) (lf 13724936101522781667380) (lf 1144030862041055299)) (node (node (lf 105015105872015) (lf 1130494775330652172) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1044931880640380950) (lf 14430134419) (lf 14430134419)) (lf 141304358953151) (lf 12214255656))) (node (node (node (lf 13355835527) (lf 14362083414) (lf 13355835527) (lf 13355835527)) (node (lf 516123) (lf 1130531062167699512) (lf 516123) (lf 516123)) (node (lf 1040479) (lf 114361021169744) (lf 1040479) (lf 1040479)) (lf 3211591)) (node (node (lf 1220741) (lf 810742497369554988) (lf 1220741) (lf 1220741)) (node (lf 12027664485213765386246) (lf 1044931879700856840) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 131957301805228) (lf 3539325)) (node (node (lf 57727112241161) (lf 9371900862525073948744) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323533) (lf 1153022669206519822) (lf 130306155323533) (lf 130306155323533)) (lf 69826975031351) (lf 14362001424)) (node (node (lf 12282405043) (lf 1130504671069667342) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 1044931881579905060) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304291852528) (lf 11543511084)))) (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (node (lf 134702591025317) (lf 1130534358286712852) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917328870719638) (lf 891809494383247398) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277077)) (node (node (lf 2885787659) (lf 95663954444328) (lf 2885787659) (lf 2885787659)) (node (lf 8389107757) (lf 138001997561926) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 936856480538820676) (lf 7315693637) (lf 7315693637)) (lf 3391835)) (node (node (lf 1237141) (lf 1135002771931267118) (lf 1237141) (lf 1237141)) (node (lf 57730333745221) (lf 9076861008551869251592) (lf 57730333745221) (lf 57730333745221)) (lf 1657386792662171752) (lf 13422362691)) (node (node (lf 97318390292621) (lf 1080980466318442580) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583965261) (lf 7674593213570546450452) (lf 7583965261) (lf 7583965261)) (lf 141303956283577) (lf 112155286831120))) (node (node (node (lf 4630683653) (lf 13422362688) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407855638) (lf 140754333909014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 9076680881059448520742) (lf 1810635) (lf 1810635)) (lf 3457325)) (node (node (lf 918828891447050372) (lf 109957605818408) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114325167) (lf 138004279394392) (lf 17114325167) (lf 17114325167)) (node (lf 57731139051561) (lf 140751447720016) (lf 57731139051561) (lf 57731139051561)) (lf 3228009)) (node (node (lf 319523) (lf 1117002670965063734) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 1153002877996924942) (lf 128106595131529) (lf 128106595131529)) (lf 141303419314353) (lf 954863182198366262)) (node (node (lf 11142112669538808283150) (lf 1130511267736879112) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843385361) (lf 7305658333195195957270) (lf 62127843385361) (lf 62127843385361)) (lf 14020088513050675216444) (lf 116554675683344))) (node (node (node (lf 4764803079) (lf 117661435084876) (lf 4764803079) (lf 4764803079)) (node (lf 1405154423445291048) (lf 138002669371472) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14832804045) (lf 1153049059096592422) (lf 14832804045) (lf 14832804045)) (lf 3375425)) (node (node (lf 14161436819) (lf 136353803845672) (lf 14161436819) (lf 14161436819)) (node (lf 97926681079912863791333380) (lf 140754334629998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68726792478797) (lf 3252619)) (node (node (lf 10846892702916925472774) (lf 1135023662652096576) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 59928551661581) (lf 8781397854696597929998) (lf 59928551661581) (lf 59928551661581)) (lf 139104933028021) (lf 16643784771)) (node (node (lf 8781442908838841073806) (lf 1130512367516958732) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 9076861016248450646038) (lf 48933972254741) (lf 48933972254741)) (lf 9445881521099734106302) (lf 16107044904))) (node (node (node (lf 7305658333200028598407) (lf 139652339056726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564861) (lf 1130538758749208632) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 134152230699096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457353)) (node (node (lf 14295408773) (lf 7822320301741961707564) (lf 14295408773) (lf 14295408773)) (node (lf 14430036103) (lf 1153022668803866632) (lf 14430036103) (lf 14430036103)) (lf 8523751535) (lf 3473791)) (node (node (lf 57728185999369) (lf 1144050658216755272) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132676) (lf 8560181040999756775438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140204444672215) (lf 16912449552)) (node (node (lf 1482805) (lf 1130531059349127182) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 828752497295687716) (lf 1761367) (lf 1761367)) (lf 3219847) (lf 139649520484396)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (node (lf 134702322458773) (lf 1130494776001740822) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 140749300875302) (lf 53332287348821) (lf 53332287348821)) (lf 3195173)) (node (node (lf 13624270987) (lf 900819985864507432) (lf 13624270987) (lf 13624270987)) (node (lf 1548461) (lf 1130537660177088582) (lf 1548461) (lf 1548461)) (node (lf 1958121) (lf 1153035866970128452) (lf 1958121) (lf 1958121)) (lf 3375457)) (node (node (lf 1515671) (lf 954862082686713908) (lf 1515671) (lf 1515671)) (node (lf 48933703852041) (lf 936845488912203788) (lf 48933703852041) (lf 48933703852041)) (lf 132507192107217) (lf 786467)) (node (node (lf 130304007577765) (lf 1144031961552781398) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416017) (lf 1044931880506163220) (lf 5436416017) (lf 5436416017)) (lf 1153058410315284664) (lf 918844280247222288))) (node (node (node (lf 13221568645) (lf 786496) (lf 13221568645) (lf 13221568645)) (node (lf 100617327796375) (lf 1130512369261789222) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 8707755006783841157158) (lf 2056415) (lf 2056415)) (lf 3457327)) (node (node (lf 9597698182) (lf 1144024264971190312) (lf 9597698182) (lf 9597698182)) (node (lf 1441187619047702584) (lf 138005219033176) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282160193960214593576) (lf 1108015258624950360) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3195245)) (node (node (lf 88253503491431971867082756) (lf 136351656443958) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560226109437932765320) (lf 7674521152677973508110) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9445818464107209818288) (lf 1080973869248479299)) (node (node (lf 97318524510375) (lf 1130531058946473992) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955422757064) (lf 8707610882799672016918) (lf 131955422757064) (lf 131955422757064)) (lf 9445872513900345000124) (lf 136353803845648))) (node (node (node (lf 4764917767) (lf 138552156323916) (lf 4764917767) (lf 4764917767)) (node (lf 16711622837) (lf 138004682637422) (lf 16711622837) (lf 16711622837)) (node (lf 1810637) (lf 140749837828152) (lf 1810637) (lf 1810637)) (lf 3522881)) (node (node (lf 1243039680132456466) (lf 139646433230888) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 117111747289221) (lf 792723703497785352) (lf 117111747289221) (lf 117111747289221)) (lf 68726792233005) (lf 3187075)) (node (node (lf 12282355879) (lf 138555109113920) (lf 12282355879) (lf 12282355879)) (node (lf 100344827939109294114947084) (lf 891809492772634638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 138555110105268) (lf 11543085072)) (node (node (lf 132503030849709) (lf 1130533258238197772) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762089264516544363790356) (lf 7305658340891777351716) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304359002361) (lf 95669054717996))) (node (node (node (lf 40134926016521) (lf 17046683744) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564851) (lf 1130512371275055172) (lf 1564851) (lf 1564851)) (node (lf 1585320401457315920) (lf 7674728341350577111096) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539277)) (node (node (lf 14295670933) (lf 954857685445673004) (lf 14295670933) (lf 14295670933)) (node (lf 48933166964805) (lf 8560172030501967134728) (lf 48933166964805) (lf 48933166964805)) (lf 8523735087) (lf 109955995164688)) (node (node (lf 7181017131) (lf 1117010369022967884) (lf 7181017131) (lf 7181017131)) (node (lf 8707854107422429315212) (lf 936826793724870670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905775308983) (lf 16643325968)) (node (node (lf 64325255864357) (lf 1130538755930636302) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 936838888352776228) (lf 48934106488855) (lf 48934106488855)) (lf 3482023) (lf 109962840309806)))) (node (node (node (node (lf 872488965) (lf 112162400469046) (lf 872488965) (lf 872488965)) (node (lf 9002857884217955877012) (lf 1130512368188047382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 8560118003799113007142) (lf 778333) (lf 778333)) (lf 3162407)) (node (node (lf 9887652990688889487364) (lf 1135007169977434152) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362592311) (lf 1130531063778312272) (lf 4362592311) (lf 4362592311)) (node (lf 2023663) (lf 936857580050448454) (lf 2023663) (lf 2023663)) (lf 3514795)) (node (node (lf 12416360585) (lf 1117002670830846004) (lf 12416360585) (lf 12416360585)) (node (lf 114912455614661) (lf 828739303156154380) (lf 114912455614661) (lf 114912455614661)) (lf 132507191877809) (lf 16912449603)) (node (node (lf 6936768500368374268044) (lf 1144046255204073568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 9002947938064399990804) (lf 53331750395977) (lf 53331750395977)) (lf 2056315) (lf 1135017065582231568))) (node (node (node (lf 11074183301) (lf 17046683712) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651925142) (lf 1130533259983028262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967398977738) (lf 936839987864404006) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3522869)) (node (node (lf 9346855575561) (lf 136353132675112) (lf 9346855575561) (lf 9346855575561)) (node (lf 565315) (lf 1130537662458789992) (lf 565315) (lf 565315)) (node (lf 16712081641) (lf 9076897092324469669996) (lf 16712081641) (lf 16712081641)) (lf 3285391)) (node (node (lf 98967590576260) (lf 1135017065582231616) (lf 98967590576260) (lf 98967590576260)) (node (lf 1663051) (lf 1153011674090078222) (lf 1663051) (lf 1663051)) (lf 68727329415253) (lf 1144026463994478659)) (node (node (lf 131403519221927) (lf 1130538755527983112) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 1153012774138593302) (lf 1728595) (lf 1728595)) (lf 14093884496544902529118) (lf 1135039055815114768))) (node (node (node (lf 11208302727) (lf 131955623329876) (lf 11208302727) (lf 11208302727)) (node (lf 499739) (lf 1130511270958104632) (lf 499739) (lf 499739)) (node (lf 794719) (lf 1044943977013116998) (lf 794719) (lf 794719)) (lf 3227973)) (node (node (lf 12147925139) (lf 139654620758056) (lf 12147925139) (lf 12147925139)) (node (lf 116561655931012) (lf 1153012773199069192) (lf 116561655931012) (lf 116561655931012)) (lf 132507057627309) (lf 3416479)) (node (node (lf 22542605918217) (lf 7896161336625625464904) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 7305739393590442262542) (lf 121510062301381) (lf 121510062301381)) (lf 2023543) (lf 524304)) (node (node (lf 16107577518) (lf 140754333827084) (lf 16107577518) (lf 16107577518)) (node (lf 121510330671253) (lf 1153012775078117412) (lf 121510330671253) (lf 121510330671253)) (lf 1157564759124410608) (lf 109962706092076))) (node (node (node (lf 9740205152082650513412) (lf 16913465468) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2056371) (lf 138001863344196) (lf 2056371) (lf 2056371)) (node (lf 827427) (lf 140749837107256) (lf 827427) (lf 827427)) (lf 3391829)) (node (node (lf 10256777044238822162438) (lf 136350985355308) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729796874311) (lf 8560181037701221892104) (lf 57729796874311) (lf 57729796874311)) (lf 140203907735727) (lf 131948912074768)) (node (node (lf 1417261) (lf 1117024662674341964) (lf 1417261) (lf 1417261)) (node (lf 7449747471) (lf 9076870019049658892302) (lf 7449747471) (lf 7449747471)) (lf 16577650871) (lf 1135001672419213328)) (node (node (lf 93091568025198314593337380) (lf 138000521658388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 9002947946860493013028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260681) (lf 11677728814))))))
set_option maxRecDepth 524288 in
private def p25440 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c0df8b7516e52e5e0398075009e0124021804116762d445964b7580e601d40278049021e045c5968b5f094e12745ba8b6f0d462dc41b0852b09ce065c59d8b5183ea2d425a6c1bd039206ac5a6464581b218343224b51801200042458c6c969b013c1b2800518b2318c111807300ea011c05b809700220064086849d07de013c62e8a4d18be2d445a6840918ca1a8c630836107720b8428283cb09762e5c20e4b4d969a10fa5a8c405078631943518c61169f0d841704b4d885a129c2064365800a03140268049008e0d942548b4d01762d1a5a6c4a901762d0c4f1835b863e0bc4203840306d210fc1ad834500220b721b4c35f07690d9625481ab000a03140398075009a0124087811706ca30946088b47171e307461f81c3188a28e41118047016e025c0088019021a0fbc203840b0806312421f83dd06d2310c351849b18810da61b482e087bb0f2c1ee863f03f2311a1b2c1ab00e601d40268049008e30341b28b43063e01cc03a804d0092126c5a584a1094a2d3c5a886a3169a0ede1b0852b076d0d960d58223008e070c05b80970936004400c810d080e102c2018365063e0b741b0835f087e290451e8a450d4628fa1b2cc2d146a30a4617843f0d4630ac2958365077130366068b4114620c7c05b809705e20044203840305ba0b7c227843e8c7f001c000863e8c1b1b643064cf393e610fa636c4b90276185c3564bc780860b72351c00b0012121428384c909721aac2f586a30d7a120c2b184f8976314c40ef4b9589522ec2002c0050446012c026804f008e2e545e3815b175d2f1e0028b950096013402484a901762cc25cac10f178e02ec5ca40d5879e001c00080d48c7f036431f841c8c2f1b6430b4b9580e601d4026804f00922e545a24bc7895201cc03a804d0092126c05d8b4916562ccc5a5461d80e601d4025804d024e33c42fa83cd069e2e9c5dd8bb7007e065c10b81468beb1224004800119e212e404e86b5027217d430e4bc580e601d40278049037a2e565968b6d079e049c24e8b6e96a7065c0f04b33879e049a0dbc1bb036e0a0a093c00b00022cca002c005018a01cc03a804b009a013c02481270be2043c5a98b6b037a30c25a9c00b000212a424d8b8f187e31041e78b33891212e467682d081ab107434386d90c1a0352093c04d009e316c2548c10800b00140398075009601340278049024e2ccc5ca8b53076e14ac2548bb7069e22a25a9c3b90a662d4a5cacb35037a2eba5a9c2c7009601340388d11177d2cce0938005022e0b1c039804d009201c402383b5077214cc0eb85311a220ce45a98223016e0064086840b0b3622fc04e888a824f00141da804700920014111807300ea012c026804f172a2f045d58b33064a071c05b81c5178a2f1c00c8126972f1ac45c1c6bf0d11049e2448a19001600041dc8505096e1ab42f7865d05a20f3c5c1812701d207b41414097812e02da5cac10f044601d4026804f0092011c5cb8b41181e2e2460980b7064a0f3c00c8c15021a0fbc5ca4b97858e01c46884b9589121bbe005800119ea0b42303c43f04ea04aa2f8cb37037a2ec2002c0c5013600140bf82c700e601d4026804f0092011c22b85f11a2a01cc03a8c6d0f9517c622b83470096013402786ef0c0e0eec686810f025609bc1398b9509fa17c25cac00b000e00045c98cf918b9181e1a3804b009e181c5e0832519e22f1a303c457058e01340278071021e04ac13782731a22303c25081cc8be312a40e64005868e0b1c062807300ea026c025804d009e01c400580050002115c0518cf30c0e17c432f82cf091212545ca82970256043c5cb81d71a260de40cb8ba89a270eec6888baf064a2ed25cbc04b009a013c6864b95868e012c026804f0092011c68986ef0fbe012c5ca8b97064a043c5e34d1388ae0b1c6898d1586e20d0c05b8b6b09522d1a689c88518db0ecc0f04b97972a0c945cb83cf18d9344624e84a90671343e00c810c972b0b1c026804f00e2303c24e83388b5716842d546ef8016001c0008bc3021e2e5467c8c668cf71bbc33d4d0d978212a45d54d0b9066342622980eb025503be07080ef003533ce00580050002028c67982cc9a0f113c1f24d0599f611d2681c65d0db21912679c65f0d9f1b3c30346798dd619e2307c6bf0c1d1ae636786b88c7f33cc30645f98bf218fa680c5a50b7133fe36c865c99fb1ae4367865e8d071bac341462b8dbe18aa67dc6dd0d3133e61e782cd0cc217cc30780d499ef132c2894cf5883a1974679c6d90d0d173e2d385ce99e3002c0008489059e33be25c8ced8cba1b6435646c58d8a1442370c63d0daa1b82374c17903991b1637486eb0d8117de2fb86c499d7168c23384ef0b7d33a613e81d499cf05e40d24cc98b4613bc6644ce58b4a0a6427085ba845f0a7c1174ce399b20ad2670c6510c771b7c31d4ccf999e144a66fc4d3031133760f38cdb82f20a441414cd98dba1942117c1e5045d335e36b861e817702ec00a80bc99ab1bcc15a86578bf2195a31cc5f90c71334e2f586a3090518de31b85c28ddf1b1c37746378dde1b1c31b46358dd618d2668c3c307cd333e36186dd8dbe1b72666c6eb0dd1332e35586d70d45332615184670b86331e15c8cc58dd21bac32742bd87320aee22f847484b70af412d82ba99870e6423cc38d12fd11de23c841f08ed) (q (ReplayFast.packedGroup 6 0x1b2636c86c8968b024405b4b4382f6006a59dc22702a12cde0e181de966b022c05c4b33858201641734b318c321b3635f86cc965b079c1414b2b99ae17ea448ccd70d550d6e33286d70bf5005e00b835a8d7b00dc16f4647851216b22d5c4470b55191615f82ce8c871b5c332461d844e225a09cc12d027116b62d085ac8c0f168414685ac8beb0afc244830b059d17c6244830f097117be127861f0dae190a2f5c5530b6d16e61a0844506a50da61b4847289f3113c1698370897b169c234857d0ba1101e150864488070a3c26b85b087bb0a24223845d076f11d41b4c2b906b31a7434f865486ab0d54210835884731694228854d0b7508de22a85b8846b00d410ac20f028906ee00685ef0bd906de23a85c3024f333434b4009855e1022003c48b02710016003804b000a013c0268baf1782012459a81bd018a2f240048bca80eb0ab42e740098a66077a002c007018a012c0268049008e00145e18b370be202f2002c00700960134254800509422ee2002c04d0952001c025804700922cc405e804d0952001c02580491662126c5da8bab00e601d40d581c1000a049c0db8bad063e0edc5db84a50992141c2428009177a12f429d86ab177617ac35e84f90b7a2efc29981b98b1e179a0dbc04b009a2eac039807519e217d41a78ba7176e14ac5a94127894a090a002c04d0952001c025849b176a001403980751766049c44b811d063e2e045998bac824f013400384a90096126c5da8bab000a01cc03a80711766225c091831f0c3a2eb206ac51f0a05002e0e480bc800f0314026804f0092011c093800716d6316c0e28c30800f049c026804f0092002c6078b45000e30e404ac1c30175001e093804d009e01240058b45008e02f4093804d009e002c00381171835001e026804f024e002c6078095000a01cc03a804d009e01245a28047016e0044155804f009a28dc0878b8d1866001c61a80d508062f5a06ac011009a013c32381f5080e308a003c011009a013c5998b5118462f5c0a2804d009e01245a281b9055628dc0f781e7000e0a0c1e8821518750256093804d009e002c08b8c1b012a011c024804f009a049c00580bd16890256093804d009e01240058b45181e00140398075008e02dc0088019021e04345c68c3307de03546118897065630d45a88bd70286075c0cb889b0a0e30da005c127009e012404a800b09462dca005c127009e012404a8b57008e06dc24e8b6f02b608d411c823716be013c02489eb00e601d40878b2d16da2ccc0058b5116d20a0c59d8b97031a050a0dbc04f024e012404a89eb16ae00140dd8369046a08dc5af81b7009e01244f5807300ea043c5968b6d00162dbc29881e119ba064c59d864703ea181c5b4400b80e601d4027804916662d445b48b3b172e002a1b4c127009e012404a8b57000a01cc03a804f0092043c08b8bc516d2225c44e832b094e2dbc2cd853306d2226c2838b70812b011c0e2804f024e0f74002807300ea0252203c0070656071e1e582de812b317408b8c53021e2e4c5268047012a02ec05b81c70022006408682370506101c62f8293052e04fc5f1864703ea3164303c32b1121101e5268b5117c6100e0a18cdd02890f7602383dd038b06f405e4095812a071405a43dd824e00140398075021e045c08480bb038e011c05b8011093a013c6298b93149a317c5a88be3113a050c0a284a719b6081c2cc435b803202da093c4a9018a01cc03a804d0092049c1ad8b47022e043c5c783dd183a011c05d80b70382129424d8011003231040868b51047a2f640f3814487bb30fc08b8c1d021e2e3c1f780d5184a100c20383ef1472011c05b8097002210fc1ee82e905bd0d6e2548049009a181c5a4810f06b62caa351c5510b310d6e024804d13c601cc03a804709360d6c5a58b331685181e02380b70032004409380bb0382126c08b810f095200140398075009a181c178810d094a0c7c11e81e7028a1a8c60c8c1f0bea2f4a351c6a31852312c5c8864717b91a8e5a686a3184e17d45ed4b4d971617d45c246a396a22ccc5ea46078936045c2058109113a166c2998689008e02dc00c8097021e026c08684070806181a344c4570771049e08784a9018a01cc03a804d0092011c6088b89182630341e7849b024e3052322c289057108560218193042a051a005c1930285002600580090992141c2428483199612ea2f9c5f30d121072003c007000219141274647892a002c00083cf03ea0b44681824e8bab0a1c66444098b4e17521b2c1bd01750d7e35f8646800b088c062804b009a013c0248047000a0d7c1b28b35178210145d74365809601345ca804b009a012402384a9175a2eac598831f094212945dc8bbd076e2edc05e804d0096126c5da807300ea06ac351435f84460314026804f0092011c1b2835f16d6316c6188405837a056a1afc365009a013c0248b4d168a02ec026804f06ca2d346078005184601340278049168a070c61c81ab044601cc03a8047016e0064086835f081230f41b48c370d4630d4298832b07750da61b0852b07710d7e1118047009a013c0248b45016e00640868011012e070c61c81ab146e01cc03a8369186a0d7c20283c3187a1a8c5a78c3686bf10fc1af845305c10da6195836905be2dd61e1843e969b088c023815b06ca00140278049169a2da45ab81ab0092) (ReplayFast.packedGroup 6 0x1345da8ad917ee19946008b8717722fd403580730c3e30bc5d7860317e6193435a84b9176612ec2438bfb0a0a2ffc1788c030b66163c27182d30aa90cd619a8b509773013c5d6835b185d19965da861f17ae2b6433284a517e919960278c2f0cca129c5ec4bb59752187c5fc8bd915b22fdc0258bb90c021a543128b91176a30025fccbf700e612ac2548bf506760fdc4564bb58c06193433684a517ea2e9e1608bf88c3f187c0878ba6975f00945c085f0974f2b641ef8bd9009a071c5f68b87185e180434a862516762e362528c0096a3066c5a8461f95b22fb40398be51752012c1ef8bd917c62dbc313861f17f6193436b86b50bf612ec03f8505171e066c0f043df8952071a1edc3df07b5071e5fb8ad900e612ac5fa833b009e2e345d481c71802129c5ec8ba70ccb04bc03986030c02193434a86b50c4a12ec5d7814e838f013c0398bad07ea19ac33286950dae1acc2fd86850be201fc20e8bf3003a071a5c6cbf517ee0fdc5c642d1857e0b425c6c2c115b2013c17386650dae17ec03f800317192ebe2798bae96af02fc03e42cf97ca2b640398015176a0b3c5ab4c31890e12e2617c02100fd2e9e5d3807e97f30fdc1734bc5809a12a45ec43d787ae2f1433f407380e6126c5fc4c2d80aa09c25d5c44f07cd06de23081b680e72fd4616807315b2016c59e8bf9092e2eaa039cbf500e60c145fb46b78db21ada616cbf500e60bcc5fb830505ee2b645f98c2b806e0222614c163044e17bc59d4b9584e22e52324c6eb0c9209b206cc0cb079e00bc06c4c2787a21072612c0210196309403d4c1f87ee307a612c5fb0dae184407e4c1f8582307a5c5c3fd04522e2a60fc163183e2f8e1128bc880e72fe424d8072866b16cc601407380e62b645fc812117ea0cd46128be287db15dc12043e987d210b41f64bfd80b22ff2612cbed044a015c1608bf707ee0b9c33486bf0c2603fc0658b94984715dc2094c1f976e0b9a60ec27d03950cd608a8ba880e72fe403983349837343c05a436b807a0daa609c1ab01752ff65d68bb7167704bc59d4bdd89921362039c49b17fa12740398bf517b20b040b18bed023a045c5fb8b871752032c1fb82e70cd21afc30980ff04562f72608c0cb01fd303e28c81de97fb2ff424d8bf497fb2ff40108b8f024a2e1a5fec499009e2ff403f4bb7976e19aa5fecc010c0619343368bd317ed0dae1b682dc86bb0dac1ae843e9773047403f8021170d11fe0d580b8866b2fe419a849b09322ee424e8bd917ca058c5f68bf51802013423f8bf7175a19ac33286950dae18942fd8bfd181e30425fecc01009a08ac5d4807b00422f5e0898b8697a7013c5d64bb989362ee219acbf917a62f5c24d8bfd093230040388bf5009e12745ec816317da2f9429284c717ee0cd45d6866b0cca1a5436b86250bf6304c12c807b003a00845c78b8706da03c41704c13825e088c608c153181b06ac0ef46a58db21a942414bfd89362ff45ebc49d17b2058c5eb4bfd97ea2fec6068bed093a2f6424b849917fa1324600812f009e0b045fb8bad0cce199436c86d70d4a17ec241807b0a7600940108bff17e62e1c108c3e104221562607c52f180530360b18be3893a2f625ebcbd717d9020e097804d16750206040800101052f7624c8c0097a72fe424d8bd297b7044c5d44bd78b26300a5eac0250d792f4e5dc8bf8979706f45fe838116792f260978150978b1b7c34c847097732fd424e8bd917ee013c04086030c9a19b409786010d2a18940a78bad180206ac05d8b3d07022ebe24f8bfc975b0b041fa82e696af011c5ab8ad900c2017402f8bf517522f645d6830317ed2eb65dc8bf705820fdc5d682e696af2fec5ab816700ee2f945ec8bc500da2fd416080691752011c5fb83f7175e0b9a5e2c5050a0e077c0df8bfc96af2d5c5dfc31b17ed2d5e5fd804716ae01b40358bd917522efc5c38021178701fc5e0c6030c9a1ad425c4bbf96de2eee08e8bec96df08945b7889117652d5e5dd8bf50582011c5fb807f0c06180432686950cda18941738b5707ee2ea25abc04700d2018c5ec8b3d025e2d5a5dec5fb00fd2eee5fa8021170e2fdc160804709721aac36b866505ce0fdc0878ba8831f06640c78282977305940908bec976f1a543124baf8cd62ebc25942cf833602bc1a3836d17e600941674bb5801e00542428bfb0912066c5f9836d015d2ece24284b8975b2eb425c4baf8d2a1aca5d6c6430d552eae1c08bfc974f00840878b868d7b0afc24883cd05a1105619186bc8827104c2198414972f0f0c2084b9582362e1a5c9c3cf05a12e2e5c48b8b01fd2e461158b6e971f008c00f8b12971b0b0417380fd171708843344b8987fa0b9a5c2c4b9009e2e06359807f04871a543004241848209dc121405180a202340064b6f825e2dba5b9c12f044e05940a8889109752dc60978163029e2cac03f4b6f80aa0542138c12f019608940a880ff0c46088635f8612843b0884138821c96db03ac22983e691d30a24142828711d12dae2b8807496d300ec09f4b5f8b42113404e840309ae062432cc6e30c5f1b1c31746338cb218ca5abc0b3029d0f6e1ed843e81c7051c07180f70036029c1704b53855608ea5a8c36d09d518de0d985a30c6d2d3e07b821a969b024405a4b4b812202ba5a4c5a70b4a178a0bdc0b902f602440d34b478cce))) (q (ReplayFast.packedGroup 6 0xb62f98668804f018404483230225001e30780d916fa014c08d8ba5000e302401a802d1906050c0ca8b29011a009c08a8bcf019611f2016c0d916fa046c5d2860f000e302401a8cb700a604bc11a8cbf07a2121c25c86ad0d92050c0a2819503de2ca42a4808d004e12040dd80cb02322f3a003c053005a122c30a800702fe1b443558cd7029e06ac0ec46d1896e14140f046158c2a185c66b86ad029e12dc0d586198a0a077a307c2f3196e183c65d8303061e329c64e80611855183e65b860f193a0bdc194460f81b22df459a849700c232f4202c381194d0d9665b831505fa32ec194c49b194d0b3628e8cc081b31b4402d80d9059a327459a8cbb006e02241918ca7196e0bcc08a8bcf00ae0fdc5a88669044230441118121190605942028c50859b2e1c06c860f18120b3465d816506ca3142166c0350c320bcc1948331196e329c6588143032a2ca41a582cd0da3046c5d242cd859a2e2c32d461981b2016c044803518120484641860f82d6057465d8495893a314206cc05b196e046c5d286d119762cd464e802f166e00d460484950242320c0fa813b0c32183c06c8b88966f016c04482f3166d2cd601b832f01111b4608a8cb702362e940a88c9d00b600dc0448323194e0b041798b8d1652009c5e7841301962d4402b83f70da2199c3928c51037606f459a4b3780b62cdc65d849d18a202241948ca7196e1b4609081150236320c5e786d117492cde65b8b8d16be2cdc6584b5f96be329c02d8327011102d60de80b4971b024402d80b696bf2d7c5c5c64316a22e2608a8bce96bf122435584b8966f2ca45af85050a1632f459b8c748227327465b8b8916fa014c0908c83022605441128ba502222f3a5c4c165170f04846414b8582ce053a1bcc04d02ce30ba1b9c373085e0de2166c02f05992dc626f853496df1224677869096bf1a743484b5180ae2e9a59ec4731677174c34c4b1383ce086256ccced0975224635684b287c30f8417046eb99da12ca2fac3490be91b7e1e7841c859b0f3c16646d987ee304236bc2ad05051b56242850d0965044e24481128d2300ac34846d389220b42368c3f718591b1e1e786948d1f1a3c5f046bf87ca10e41b8462180be022223ec12f044a0b3c0b281130c4211f40dd46b58d5612ca354c3e105bd1a9e03082f08d3f0d0c04c469d99da1a4a34ac693091200bc3568cff05a11a4e24484b68d230d2c2fa4335866a053a347cbe702ca2f4205ec06301791a360268b708d170c1c5c2467f809a30a233ac059183d19ce0b28b6e8ce30a3c5af466f851e337a096c3031861001e09680068807168420145eb8b4a17aa2dcc38d0b7104de0968136827704b409d42cb857e0b2a166c2bf059908be123822e82a704bc0a9414d825e0532173c2c105cd053e097814e8b83168c2e045bf8b4616fa2d7c5a10b5d16c62d085b08b87168c2e143fd861e0ff2300c69f0c0119ae34f869c8c9b1a7c33a46038c9a180a332c6950cd5182634a86088cbb1b1c339464b8d8e19ba314c6c70c51182e363860a8c7b1b5431e45d38dbe174a136c6df04d9190636f86708c231bac30846278dd6190230fc6bf0da1181636c860489071aa424146138d4e120a214c6930851184634684288c031a4421445d38d1e10a2136c64b04d9174602c8bc88b9b0c145e942378b4a08da2ddc5a70b9916de2d385d08b6b169c2e945698b4a16da25ec5a50b6909c62d285ba84230ab425e41a988aa3392039c36305b90036006811500e505461878210822704bc089815080e72ea40d4805717ea12a403941a98ad201ca0d1c1a304e606a2039c27100e517b628384b28b0f0c3c33240ff87de0bc2039c00d17522f6402a80ff00e62fb40b28bf7172a0fe45c64569895203fa1fec02f0cc90f7e1558cdc866b193431342cf82ca2f8a07fc00d023603fc138c121001906e6234800881ff2e1c0398bf517da2fdc07f8bd902ca0b3c13840ff97ea01cc5f68bf706062e1c1678ba9019603fc0dc42cf822a0032138cba907ee09c2108c02f0be233b433241c782ca2cec089c891097103fe1608b8a801b2b64006804f178a2fd2006c00d15b201cc0b38bd9095201cc56c800d02de2fb408b8ba901fe2e1c0398ad9001a05bc5dd40ff80e62b645fa800d02ce2f6407f81130373129c600411380e62b64006816717b2019459e800f060e0b045c483fd0cce309436c80bf0cba0b3c58940ff95b2032c0398bf5060e0b04006816717b22f942538c0117120ff433486bf0c2603fc111815b09462f2a006cad900e62efc00640fd87aa022e34c80518dbe19fa006cad907be2f64026861f001a2e1c5ed800d170e2b645fb861f07be2f640398be5175e2fcc02884b909762ecc243850517f62ffc19a8b8f00fe180434a8625172230042c3821080a32b6408983ef0d561acc36b86950c22180403f800301f9003656c8bf70226187c0e3807307de30bc301864d0d161ad43698c27097212ec5ff847b0a0a00345d4840b180215a42de81b9180500365f28ad917ee044c0e383df17b201cc5d78bf3185e180c32686b5097212ec28283ef0d16309c5ff8bb317f60cd4589812f0c021a54312814f035611f42fe86d90bda0084065800d00a2022c59e80670169199615f84891725163e012807e8227187c5da81130cca30045fb8ad9170e2ee45fa84a917b2) (q (ReplayFast.packedGroup 6 0xd1421f41378dc619741ab40d9807e04fa066c04d060a01fc1ad82e6813f0f3c0178cf505a101e601a8142809703340f6401d8356018c60d4005800a01fa003c01d000e012c0e18c74809702ec003402387a61b4a005c0650015001e0038b0f0046314403c804b02be027c01f8c08809701e408e804a817306ac06a404b990602e40038b0f16fa01240258c9d004a036403e85fb19ae008c628801d026e2f3c11282cf029a32ec0d58c0f18e904de087807881b332dc00e8007161e2df463a80c31962147c03c80b900963274012802318a2012403f85fb19ae04740878c83179e19d41678ca719760c941dd40b9809602e204fc079004631440038b0f02be058c60480d91905012e0258b29024a01e2025c0790082008c6288b7d000e2c3c1b28cbb02ce027c3548cbf090e32dc18d8bc10095027e0118c51000e2c3c1b28cbb16fa059c179804b0bf6335c0248bc9026e027c64141378046314403c8225021e2f3a04fc11d00f101ee01d814280f32e940038b0f08fe320c0118c5102c600845be804900f632c406180790bfa17ec30b8cd7029e31d40d582cd03ba05fc04f813718110b36166801c813f001c5878ba50042008c628847f1906058c5be8049018601e42fe860502fe0654594808d013d04de0fa813680f731d45d2848b000e2c3c23f8c83004631440b1802116fa01ec2fd8cd703be06ac2c3407b800e2c3c024807b00fe02fc179837f1651161e0118c51000e2c3c0b18b7d0092053a245c01d0a3e31d223fc007161e2e94010802318a22df402483651976059c63a8cb706360de42fe85fb048633fc66b86b30b0e2e1464e81ab08fe186425b447f8916121c6048cbf080b010c10a4365892e00720edc03f01b1071601f8217028903fe02182e081031acc25d40538ca20ada011c4a3003b007465d805306ca008c604848b09720d940ed8b2900a6001c58786b3048600140038b0f00a6076c5948365112d012e00f804916ad008e65b8007161e32f4029804b18a201341b281db1652008c5be80810bf6335c00e8cbb18262e12025c08100962f3c00e8cbb197a01a423f850b1962071407f840488ff020412186b306ca007465d8053097507160258bcf00d2071463a408186ca076c5948053000e2c3c23f8005800a020223fc365000e2c3c0ed8b29003e014c03f404b86ca001c58781db1652007c029804b00fe0d9465e801d1976014c12186b308fe32c428584ba88ff17ec3218cd70c2a30240038b0f00960d9465b8b51194e11fc07fc5ff193a0c7c07f45ff84861acc00e8cbb00a617c207fc5ff1706010c16f83cb06ca03fc20e4ac980860b7a44bc01f1701185600e8cbb0916001c587804b06ca076c594801f00a62f0a24acced0c890d9600e8cbb000e0d94587447f803a32ec65e8007161e01b40338c5104662df20edc01d1976001c58781db06cb0c6c65b41db98ea001c58781db00922df40268c51008e0ca60de8b4c83b7007465d83291812122c0ed8053000e2f0c587432998ea009e01d8026846706b45c241db800e076c5874231863e01ca0edc021024a2e9200ec01d18e90666195807282f7010435440d9841a051203dc00700f22c3a011c01f017e01ea00ec007161e0074594801f00a632f4118849b093a329c628838116fa11fc0038b0f177a335c609814e803b001c58780d9003a008c0138c0881b311fc0298007161e1274628817b0bf601fc06c832882f732f41198c8306ca14c423f805319ae01540a78bcf035606b40ed8b7d032a0664031817a88ff001c587804d09290dfe65b8311193a01ce01e807281b3001c58780d905f600f464e4365996208cc24a8cbd06ca0dfc5be4365800e2c3c641805301220d9430a8897194e019c1908c9d004a11fc346489786f632f230ac6150da3018c5a246158292320c5e78241044a225a119c233092910162028b7c8467001c58782310c2a0654604802302fe014c026807f000e2c3c02680230bfa17ec30b8cd7027204dc5e4849303de088c65f859104b102d602680c300f706b403e8b2b029d014e65e8007161e014c05a8cbb046201ec594803b1812057c24a40b9993a001c5878311196d01ee05a8cbb003a003c0088007161e1274628815f02c630246418043193a08cc24e8c510936329c0038b0f009a32dc1c0807b16fa17f42fd8cff19ae1af465f8591041e02e40d5815304460962119c007161e003c00880bf016e2df205ac00f0022001c587816718a231d41198ca7070202d45be405380a632f2118c329000e2c3c1828cb680a7001c5878231194e126c0298cba8467001c587805382ce014a118c007161e2b241bd8cb107022df43688cbb02ce05bc0b68c51190631d46048065037a056c1188233028a050c105818d05051b460038b0f159231d424e8c5102be058c6048c83028a050c0c9818d04060a0c0e08bb081b3001c58782f306020bec06c461583c214bc660405580aa2f8a307c42b082117ce1488ce688fb03c466841bb82060342089c3cf05a1001e0038c7481b332c40398c9c800f001c62884a3197a03645be8405000e014e2548c50804f06540a14007822a001c65d8bcf0652046c5d28cb70c1e03645be805316a20fdc3348221182208945c34007996e183c08d8ba501b2001c0b281611906302411a8035197e0f440138ca702322f3c065cb5107ee) (ReplayFast.packedGroup 6 0x10ac09548fd852603a409582190156050a47bc21d11d730f41f448bb83ce0abc2d38cda9113113426b8c648293052443945c985421ffa0d9cc57036324dc12588d48293312465f881110ee06c42b6828910e2052448182b90c9e18d40d945c5851218540dac53d0aa216b42d784cb089631844b841b3920632c405d87ff104a13cc5b281b5044e2dfa0a4c1e7055a08f40a48cb10ffe0a8420384f30c9e18d40da41b190ee204465f8c4919ca17242e284ed051206c40ee8d1312060ae432985f7036622ec255850f0946134c47188eb1a22222245dc28912060ae432886dd11ee16620d9c28912060ae4327863511fa242c0ba80b3036506c62e485c509da0a242d381b11a26240c15c864f0ca2194c33c86dd0bee2e444848d150956143c0ef84a3099622ec6878c60917724c44828d111175345614484ed0b4e06c448182b90c9e19e432886dd0b32242629e85510b5e108420f844b121202cc1ce83889a27079c251823c83630a44276890b0542101c32786350362077c2518d12931f14f42a885af0896263a0d8c1e7047a05240d88173050533962618ce49a27242c49a88d31a23052c1258c0a99cb127c2cd4c4990e621dc4088cbf19ca15b46244d0f84fa1852624c2af0512312466582b90ca21b7443888f70986166247bc53d0aa223da624c1e7189134161578cf58ada173a47bc5ad0b5e134c22588f699cb140467a8d050bd2339426582890b4e130c2b683df19960ae432886dd0b5a343629e85989a0b0abc2e7856d10e5340e2d88cf998b61b9a0dcc56f037133d62d383df0512332c15c86510dba33c64388cef97222142048c17905221ba40e885f303420244032813d19b607a400d4ce5855e169c0bc829108ae02b466d81a7040a04aa371c44d09ae027420186e30cba2e2266fc4570255337604d812a843f2fd410f4ccf82fa0752665c29f1049330605d8cb116b9240e1508902997f32dc4084cbd987a0ce2481c29f120532ee0ca80ff08a604aa65bc25710e532c605987fe994f045419d4c9d807a0b821b3c3670771320e02f815a98eb0ee41ce8c6a8407080c1414c6d81ee04aa632c09d17130e445c44c63853e338a62fc45718bd318614b80ad0349317e14b80ad023a04aa62ec289080619c4373826518b7195c15c4c5989a20ea46678b9189a22e42629c0f718a30b4c1f44c4b8aea31260ab823c8a7f14fc3524c478786311a0d1c1a3034e05e40ef4bc98262061a2c3c2a90b0d06de2d181b696830c6c5a04b6f809a2f2217fc2ff16dd038e02080e2979f15445e74b3785522cda623c4530dc124be156892e988b0f0c5d74bc1871a2f0231bc4670c6d1856149861486f30c6c1bc4233809a08ca089c02f02250b4615382d0897b0a5425e432980ca0ca2621c059029d18b622c862c96bf112c5af4c4186222f52011c02f0045181e6718606841308240254c3d8086050a5ddc459177530ee0218146987311141d28474912f11841cc889681eb03d40954bcf83ce03dc5e742d188ca0b4261bc287056505ee16c845702f530d62a883e69867274c21f4c2d8496096a615c2a7103930a62398c27824e1702370c5510dc112f62a784bc984b15bc2cb43db80820f6c16f4c1f89c208da60dc2af09fe173a609c03b033a051a607c02509121a2a5dbc2af01752e160268b84968312243758bd487c301041f045ed890a17b202acb51176e015259ccb391682057c56a45698a9a15a2604c36109c5300e244864498030c7c5fd4bff9a0a16c25fdc361178d2fd601d8bf497f3010c5f64bf78d9a15225fac19d02852fce199808897db065c0a14be5842a05145f1c20d07cd2f6e2428167096d2f662598ced0d2118be31786528ceb0c1433a4bd787ee03325e5c037065a2f2a5e9c5d70ad12f3e129821a800b007c0024bcb86c20b725e4c16300fd2f161a783130c8917ae22882950bd500b61fa802d17592f0e10781408f3b106c3ce462d8bba18b25e0c445171118de0ba80b3055213dc31b4bbf80ee03220bdc17b05be10d6055812a831710e421a8410830f062c12e8186977b118441f46018b4218025ddc29b0ad12ee622c862c976b03a410e463d850e18f213cc4ab0b31074e2b784690b6d073e0e98279039d2ec61e08610972b13fc5d446018c0216c2497c57d1729247e48f8247125d2ebe07583e486ff13541c7837e97530abc2da4ba7998a17025d2c1750ce103461e380d0972b042411f4b938136060a166c1b3059a0e225c8c44d0b612e1e31a81b28c7b05d40c4462d85363402201c44d0805098e1438b870ca20ad413282630312080431e862c970f18ac31d8b86971f15141a24b8b8bb613fc5b54b8986820d5a5c3c18904d608025c0c54f0ad10dfe15184ef08ce0dfa5a9c15516a52df615185c08c33119c30c4b5f851a15142d74b57849a0ad259bc4f10b852cd60f3821a8c0318043724b2b99c616ba594c2b5161f33642d8489789de0dfa0a6c14d06a11b8607883e6868b0a341a285ae8da711342d746c5999a170a354c3c501a118e60af8c148c3313bc2e146178dba16ba30ac0e9043518161e1840e8bff052c11645fd86820e222c3c4f106fd122e26e8d0088ff1b94335846e86ff1b142e143658cf60e0a1adc4f70b850d16370820085cf170c33d838885a3159c2e042cf83ca1922166c6390cf9053632686e4827f)))) (q (q (ReplayFast.packedGroup 6 0xe601c803b04392c5e14a854f17a52b562278b7495a72b4c56a80bf01862c5a079c457052603ca688ccc519fb0a1c15c4cef80f608625a4c0f91691339615480b309ee119c1c88341059918de31b88769977115426d8270982b30542d84cb785460ae263ec175030531de2b8823e989713142ce4c15883e170a5f3c16b18292f4621d843107c92d4e2ba859a892b0d3c24a4ae7892e312a56bc391018f02cc063463995ae2f9c31c8ae695af2b5c0b3816d17a10b9e23382e68d5f1ae435741cb80b6017c0e54ae1820a2d4a56ec0bf15c12b5e56b816115b9240e148813d120531b605d809896b312fc2cd4173852205ca588c33907692b5656a8b11018a2d62571c9ab149205bc5294ad395aa2b4c0608ae298cb292451881631355316665880bb16a9312e24c84088da71b4c56f4bc994ea2b0c5ccc16f138122ee45d8b2096cb125c24c85ce969301c40914b319382058c5234205840a0a0a048c091106d2c6608a823e933f308456f816917bd263e0f38571047925f6251896d894e173a49bc1d1126b128c0e5491196322b9405f8b5a920702a40cf490188a631b235ac56319a61ad20adc4a70952056c03484128da72b6c0b08b0c8c1b2cc42a445bd851216ba1adc57d081108de2a781b18bba2eea048ccb703620244074829508b204ac30682a3046e0d6c2a78bb517ea09c211bc1b101220a5422c86510c5621cc2a78bbb04e208dc3f341b1996e02442de854f0c1a24040d845bd81d20a5436941b181d20a5422c812b0b7a179c5dc819b033a315c10c81e7036124060488873097b13742ee84bc91ff079c1558c4a91fb30f410e48d78aa203c410e48bb817e2bba369c459176a04ac0ce82708c53153c2eb8bba8c1b21cc048854f1776175c43b4091812221d22ffc4cb031114de31e82870c5614da1adc2b9050e23fa135c06300b6048a11bc0e905261164095809b099616cc5e441b589b608da06dc46706b5024665b80db03ce0a4c07482190122050c01d87e70256317422b885081b7024406d80e905260a2466582b90ca218ac36e87e70806214422b812b10e2026c269826a81b7024414980e901b60a8c0da81e70c2a086429e828902860ae401d865102561b7422085ae84d716b42ff8186836b02440da80db01220a8c074829305120ae43278ccd104a1f9c1688c5d10a2115c09588fd014e02ac0f484670b82219c2af801b02e3041c175841281b702440b880db10ee13fc135414985920d5206dc0910b5207bc0a481b481af12a40ea40038c1a036c00180d68bff04c42e2c53d176906d666582890572194c305829301d21f9c62e885108ae04ac04d88450f9a0e5c5df41b383ae0abc27f8c1b094e1ba2048c8bb01220a8c14485fe812305c40eb88bb054605e414482b90ca21b7404881e707be185452e853d169216bc22681b481230a2415182b90ca21b7407481d70b7a05e42d481b30b8a09dc13f80908b8b0a2430a85c50a7a1b4a048c4fd05220244265862891770a4414485a903de052445d890112da267c0748cdf12fa316425888d69203169c0b883df0512240466582b8920316a40b888bb052203a466f85a707be07bc0a482890ca2194c36e860b120233bc1de828912d6234c49a8979131e092c03b844d074610d406485b105ba0d3c63b4901877a17a40d88c7d10a20e741d1896a917705c443b85a7055e13fc45d80910996332c074829105120ae432886dd0c5331942d845ff8572194436e829101d2337c678417381d2337a0b8c17302e217fc0f386290ffe0a2415182b90ca21b7431581e7052603a430a82190a7a1f9c09885af02ea060c2208cdc8c530a244888901080e31740ba865112fa18ac14980e919c917fe5b281718ffe05c40b988770c6e1f9a0d9c5e3036505c63ff8291120605cc14485a9080e193c32886530c4e1b7431480e919be209442887cd089a092c0a585b10b5e14f430a8bb503c604c449b85ff02e209e62af827892e313142cc493799be178c0d88b9918ae065465d812b164231e422983d3069e25c20d7c05b011105ce0d78cfd126e079c15685a70512172415c86510c561b7414980e90c2a0a0c29e81730b5e1104095809b10e219bc3f34bc997922ed2687c4d302ea061267ec93716cb079c2e4829105120ae432886dd01d218546328b6499bf02b466f4937835e02ec658882503be1f341258b548a6f194415c41af89f616a40f785bd029206bc65880e90526172414482b90ca2194c320860b0a6d06be0d786350b5224da31ac5db16d506be65885a903de16f40a481af0c69339610c8457172704c4444cb93025518d64818289057203a4329860b0ca219041498537908a1f9c1cb8889018e214404d8cde870b0e5c1728384835f06bc2d481ef0b7a052443985db0b9e16ec13b842b052203a40958219015a06740ca83b50a6d06be658855f0ffe240c0d7864f104a0a24159824b0f9906be3e688250c4e18d40a5824b035d336e29e8cbf87862db2632c441089a04ac0568850989307a466d4435827a03b410e40f381e610d2484c5db0b3509ae0f3829301d208642bd8143001200ec4844149997e21dc0a48873098a176c2b6859a835f17fc13581ae96ff01840914b658a7a16ba49bc291055a079c2d380e90c2a0a0c10c81910256114c2aa49318aaa086a485ccfd09b102460eb80909213) (q (ReplayFast.packedGroup 6 0x26d26c2c5a50a0a141c4dc84e5832e13922c7c3130b1d360e1888aae9b03121428384b49aff0c6c5474d7d955e0c1c4da4d7b95362a2c17d89c09af335e44da8a8f05f629fa6bccd79135e0c1453b4d7985ee0c444d84d7794ca0c0c5304d759aea0be41818a7e9aeb2a3c1878a769ae704545124d7194c201645194d6f947201645464d6d8a1629346b5c4a114ad35a624683cd06920b2a6b3c489090e2a1a63ac05f18e935961d284d117fd1efe6b287bf09ae1e9a6b2c4d509a61eaa6b1c48905f212e22b5c3f50ad532961068b6899430d642d64c9b89e206da580c28f09a62ffa2a3c20f0a8d2be657c8c9b160117be2f785d08603358c6508ca5060232ba650c305062e32826b1cb0b160e0bf4580499f933e058c0ae8ada993732341888ca495f32be458582fb19352be617b830515f135860ca8c3c9abf06ac6214d5d8896151459c4ba7854611945d38cb6984f309c3cd839f0f4d309e1d683a712b51e5e2308c2687570eac1d887968c0f0a1426986069ab7118414482a308ea1a5c34c86a1199a1b7432b8b7d0b5e0adc2af853d048a16626acc1e704a22d3a587c28909a62c3c67e4d498a9e3522288c39909de0af428885f70d35355e15785ce993f130c199498f84a6263a5d7c453175d314e2a88c5281b70aa406d4bcf85262f3a300c2890c012ffe2238bfe9613105c42646c588c21b142394af59946327c185caf506162c226aac28f0b5d308e0848c2291d703c42a888eb11ad354e40d82d1107d330609e8cc091af095c46b41bb81be06ea6a8c46108ba21ba6a7c4610ee13536436841710c50f961f2803d05b9352e1b68c9c95fb328c57a8afd1611352614a8270984f309c23a46c58d8a1a5a6a3c46116f935160268b729a87118415183b69a8311dc69fc35904b502be00c8013015d18e622c8270840718e41018a531356059c5184d3d854606da69dc447088a2302480c293120134e61898c8e9a6f137468e419d833a2ed2651cd3719320bec6514afd85f22bf269bc3070626322265bc289196d06ee1e381ba9a5b111422187a29a1f2bb412d4a7394e61d5a4a7c4470886253a67cc2a3167133d6430841710d530a62308c28837707a40dd4cf1888e11143d54217987a0f9410b83e299b301441ea4c9f993e32a41838b0295db20ec57687d0998303b40224cb180c231d601a8088841700d40d742038416080a36bc5a703ce1b5a62cc12104393116223844510ad252e223844512951ec666c825a8f3b1e743d84be18aaa2ed25b1c53d16730a2467c85bc963f253420d893c95db092c41447c58f8a092c3f94a7388061dba4becba50fb9254e150840719fa1fb2496c447088a110c4ba49278cd611da1ffc45d07fd244e5b18aed017e2c7a304c2a310ed08262738bb8805302440fe8029055e077c6604029805225f44388be100521f34493892c80531f34493891312fa0a5c0fe85a703be05e414182090052317c41b8811050a096c32886dd19e221d2104cbbb04121822014ca73106e2044142825b1996193c328863b0dba21d40148cf0924f1f344be887112a62ce44938c5717c3317c63a4b3983fa2dac4a985011981254e59c8872924f254c4934b3983be34940fe4b21820a0554120497d83c22f843e68913164207845f081fd12fa2ce428081fc967333d40fe497d8f9a244c05d8cb112fa3164090814116712f8643987cd03c209540a0883710221f9c5b3c24d17c122662298c448c130a5c22c8609177122564898899112a091c45248bb91762d9a66fc1210c713356008800f016d254e126895297c304cc5f04b2184b2315a0f9c467016607ca538ccd505a124ce2a88b4e83fb07f443b48e7852e337a0fec09103fa2042100c121067107f64388837011f0a146644029850a05e414b80ad19be317c069811b01d624cc0f28247040207f45388b2115de04c4324808f017e00a45b3815f037a267a07ac453052e02a407a461b87720032304c19b0255080614b80ad19be067c069813103f904e6142828711cd028e14485b0805300a414b817f068e337c05180d30c12080430d84930271339642887e702ea3392136c4df18c107ce27b8d2c830b18ac13681f3030907c6269828f0dba07c421185b083e305d414785a10c5609b40f88d0e983f0a6460f4d3585320a0a167cbab0872113c1bb82cf06e934ce2b78b969a6315c420442cf85a60eea152c2a5059d34be2be8b969a270f1c0f641ff83ca07fa58dc2a31a2524e65748b1b018a31aa499c93916be24ca58ec1e5048e2c722b4c4510ad134b61a08391071134ae0f5823e9a530e741c14d27860a1a322ffc62b0bfd0d6e156835a9a4b14045b54d238aee04241f684a908253486683843909f133860b68c8096c3010c0a24b1d856633840ff492d98ae244e58e8913049a24b258ec249049624622a5c1a50342151e01d814488f7152c23d854695d72c7457580bf16c12d561518618962b0a1c0c24add962a2b745aa4b77968a019c02d833696472ddc59180bf1605347e0928cee92f30e741c88978802b005400780ae9a3b0a542a9845104e1188601886209a372dd401a82189a3301a40ea4ccf893e333c00d4adf82ca2b7a68bc17d014e1a7a2d6c29f056506060c085ac9a2b0f0c683c2d31a0d344e66a85c297a70a4c48080f719dd01960e881cd00ca2d125bac1430431) (ReplayFast.packedGroup 6 0x1bbc01649258b4a266c4c58545079a0f44492820d140512d625381530b32257c25a42f3886e0b8c21d840d14de0bcc52f44b5896a296a4afc1530db2166421b82e30876103421883e30946226c56682f31509226e01a827504fe0e0444d88b78222086c0a2489b84f609fc11f89e1037a320a393ca1909ca289a29fc7270a7e231a446ccd70b4e22dc253849f146a2a1427b8c42860f10f421b84310876139418345318a6212da36cc6d914a214cc55c43079562009c18346d995721b362d285a70bc9187611e81630c391aee51a8a5f0c4701640e34227947a157c13d827f14ce08f40b18227113516260ca837685eb0bd44dc45319382059c52342f995a22a2c17c8a148a5b29a40b789b889032aec2728a52839b059c521415382a6073424084c306de12d621d843107c610dc171855f081a292c52882f314b112060e6849914b5020e0b1808286df16940e28bd10aa908960238a8515662b145668025091e17343338cff0d7a044c56581c5141d073611281cc860f0d3c619421595162ae45ea8ad0839b14c41dc415382a60dbc183849700e2011c140827b0b4e0854263849d039a1204632859314b9120645b88b109e222321b7c49714ae0c1e29882250779054e183833102a6148c1dd430782a60bd627289aa82a70bd40a989b885eb0cc41dd8531042b14b452e415385c610dc218843b135e123c0a989bd042a12641f189b5081a26fc179c3cd07ea262a10ac2150b1226fa10ac9bd135e0b8c0238437086210ec2af83e3136a10341e683f50986257a0a9c9af008e16940e289a717a226d42aa8585137e0fd404f404785e608540238153178e35e2112c199087a10c4272802706ed054e023821505e6054c5648d78833310f4218837117ea0dba0a9c153007e03c40a24153844a0bcc18384c705ea01ec0ca84810332054a240c22505e60c1c26382f517ea011c10a843d08620dbc2968d7a85eb10f421882f5187a0dc42918376860f011c10a830716c235e2183c431087630d217ac281087a09d421884df06ea14c40d24225844a011c10a89b715220c146be4225808e085411283071afd08966c389b0808f011c01a8144808f08541798047044a0bd417ec313178d0896023815382a6293c17e8a5082a708545264047842a011c0a98a910d9a29320a9c48100ba085450f805f146e09ec13f8153048a0594112823b0f8d011e24081ef00ba017c023830302a628ec511822502ca17ba0a9c21505e610c421d8d751aee2b2411a8be2808f120402d805d00be011c35d86cd147a289453f81ab096a08940a986230442046c55786d9141529fe53f851f03bd29fe4f7838115791b36179853107751aee240805b14a6125c52b838113c9120601a82f301110bd624086bb151e0bd454e46bb86120bdc546448194ee29e417e8a7e842b0bcc10a8cb1090112d60908a66895f126c5294313887a10c45fc8d6106e9085610a849b06262a042528ac1095228f41798ac9178e2d8425784b5157d12be0f7820f095d12d60f7843b0a7a2eac10684af8cfe299a10ac31305e60c6418d84af096a12c40b78167042a12a451a421585c6010c61e8b61178e2b240bf84a9094a07bc25083470796362c5198a45148208545ee8a430d7614ec5fb44b594fe128455986cd096a36042828c0917f22ac2366cbc7068e30f40bf86ad0d6e1b3426cc4c90a0e1362366c6cd113b2a845fc8a4e8d9b300455846139506139452544af86260b8c17984af090a12a42528d8b14fe09ec13f8b61159236441078551047a299455b84ad844e2272240c31309360bcc4db89af187a2d845e38ac9090212bc2428487095a26e44de84df0aa22362240c49b136e365c3098481062626bc25089bb095226a41798ac907962d840f78c3d093626dc1408275180201cc6c181a50d761adc6c286cd0d5a12d40b28549135a083c4de4613862626bc25489a9025e12844dd84a5137e2d840f782f30086126c4db8d95136630046c189b90d761ae4264835f0c2614ec4de8215135a0594113824e9b4326e45fc89aa9b0712844dd8bc7068e30f40bf849b136e0a0413a8c0100e606944dc8d8517b90c4e6c1831305e60c3c65889b49b3f14cc4e04d838936360c4db82f31961367628d8a9a9b3700942fa4d5b888e356a604c5a514aa30245274d998a16295a17cc2f90045365e4d98d95862a26d26b6cd6d090e29626b6ca4f063235b425b4d91890a121c5638aa718022a5a693c04d1b22292a040c2430101038e2c58ac2803b2abc1c089ef1416008400e8d2680c70fbc55780cd0702009400f802113de2a044ea8a0b00c6038a2f0c5e11585247e48f893c8b1316244e04d93868e362601d81951695139629584e497672a242528a768d17007c3454625890a1a2a118c01f004227120a7ca3f000e2ac4026831b16e5038e0ca80e281ab129425080d5159a141c00340d5894203545628a41090a01340e3831b1b11035616385070a16362c5508083046218944eb8243003e2ac418d8b6e800b0c1c02685a70d561acc66b8243029e06ac06a8a6b0702279c0318b4d000a272a05cc5a70a0a139453485070a1a29ac5318bb30d56335c05c814e9b23364424484b89b231acc121858e978b007c2428bc49b1f0d3c3224d8d8a6617826c5ca39146a28dc6008a3e89cb16942724d89951e12845594d878606))) (q (q (ReplayFast.packedGroup 6 0x93e0158d8e844307145538491008e16945fa84e313a214140158153153e12dc3568cff0d7a2a720a9c5211559044e02a811306920d2c0a941cd839a275a0a9c03f02a62fd40e6c02714a9054e4eb8bed139104b600082e30665044e0008199008e22a4171833301c7130c45f40bd86920d2c02bca0d17ea271202aca090002011c1718437087601542068a1307ea22b464f88ce80ab281c1bd849f141d000602385a50db2000405e80e3038a0dbc5e8855b03de083c02a84890be205443588a0106be015c50985831429015e17182c1086e169c21d855f07ea188c20688d10e4a27f42518a0f09ea13bc35a824e80ab038c2d286d9038a2f442ad820f0002011c5018a5f0226287402b83f716a201543348a350442129c60882291511044e07186d9038a011c0a98001140604541718339135e013c61785fb0c8604b2071c0bd00021b640a982e3008e359c0898a8709721aac3218b51143a038c1e88a0302220ce44d7812d8b9a223454440e3950e10ec21883e3008e09d413f88ab06720444501811901c6297a089c6d9087610c41f180bd0002054c1718047181e044c0e688ab0672047c179812d0d5605443218b51023227ea179ca1107fa196c3218b51023228aa0e6c3cd079e26f408f8a10822702f400086d9181e011c08983cd079e26f450881110be228ac355864316a1044e05e8d670db210ec21883e30002054c171804704ea09fc4558339006a22dc2d388cd0b4a232c171859f086e10ec20788c507ea0fdc1f983f11456268461886ad19fe0b2c22683410ba61bb45be88a2817b000436c815305c6011c21b843108762a0405e83e3157e0f34455833902260734088840f144a0fdc46241cd94ce2afc13a827f1416038e10d81f9112502f60a98a8100021b641718047038a2f4450583cf11560bcc19c40018db2054c02385a5000202f454089b7009e038c0e28bd11416156c1e7820f005a299c5608163094e28f2071c153017a2a0400089b7004a1b641718339008e10c421d83e3157e0f3462089630cb6198c32186030b9a2b042538a3d16de038c53340bd80021b6402380bd135e059c51a8a4b094613945428a830bda1aac32185cd094e2a2205ec0bd02a61b6417180010672169417c81cd044b07141078bd10ab5073636c8001039a132c27282f50b4a169c52c8b410a0a179452e41cd8db210ec21883e302a600041718339017a0be41608047039a296452a85a5079a258c39a8965135612245a08c4114ba133432d858b19a614ec52d41cd8db210ec21883e302a60b8c0008339008e169c0e68ac713720f340b38b4112ce28fc25184ef1589073636c843b08620f8c0a9800105c60ce405e82f9044a0ca40e689bc8653011c21e84310b4a0f344b2832909a61344477858912b10ca61e68b410651089636c843b08620f8c0a982e30672011c2518225137626f46c283cd0653367c4b04225887610c41f18047044a2b2c2f686ad19fe2f141c089db065227d2112c04716820f34283896309462b3c2c5822485f32b8c4d684e502ce14b451982f914da2d0428384a314d50be6023843d086207140138bd114020ddc17c89ca817b054c36c82e300020ce4023843d086209140b7816515c626bc4d482f509ca02f40e2802717a2269c1bb89a305f30f3c1a78958817b26bc12282e3067210c421d83e3137a0f344b184a70b31000636c8153008e00d400081c5046a050c17980bd09120be4500816513fa27fc27284a3032a283450789c50bda00ac24a40bd808e054c36c8001038a08d41798a5f0c26059451a8a4b09462a142f686ab0c862d441c08a1d13d206f405e42f9808e054c36c8001038a0dbc11a82f317a212241fe83cf0cb633fc32186ad09660be420e858314e9107617184370b4e10ec2068a6f07ea2eb44c68d71094613bc53542f9808e054c36c8035000207141b7814503de0bcc24483fd19fe1ab42598505079e050c21e8431013e0be452d84e5032a0ddc1dc42f982ca129c2c18a4685e72a0450583cf022a032c512409f87ea18fc01640018db2054c023800115022afc6b9849107ee027c08d8a0a82271244023811f1416044c3308b83023228941fb86de80031b640238d6700022a1c1798b511456046400086d9008e359c54382f316a229b40b28a4314b2129c251889b15950bce02386670cca33fc35981131422047c53681651486296427284a3158e17b456540018db210ec21883e305c610dc25a800105e603e41fb840f083a24942c580470db22d443338cff023e0be220ec6d9008e2d4433286b3093e10740b28a6b149217b42728a68883b28d41e680ca85e7000425a82f3022a285c0b28a1a85e71b64023841d02321c9c08f89fb07fa33fc35685ed093e28a2000c4b51ace1b64023856b00020f345448a1d02321aea000c4b50ad61b640a982f30c3e000420ec119143900061fa8047083a1a1c3428cff0c861af40008bac8c3f046451642f3886e0b8c21d840d08620f8c2cc82f3131605941fa8a44883b011c20e456b886e0b8c36c843b081a359c21883e302a6011c1fb8b510cd2199430f86b3096614142b583cd13161b342ca456b951228d429d822b0ad512d636c8047094e12d45a886690c3e1bbc1e683d11512280c29d856b0452076c52f46ef808e032a25ac6d91ace129c02384b5023228b450e83cd07ea) (ReplayFast.packedGroup 6 0x8340118a048417141c242804704ea09fc530816f0d261ab467f824f139e065468f8b68835f00bc28384850002011c218843b00aa29dc5268a8f0bda1ab467f86c9049e0ff44e78a05032a07145b48217152e07bc1e6847b0596135c47c8533153506b601a84ed008e0a0413d8c75035e28dc4f581d5035a1fda0a8c4a913f9047e0008a77008e08d454b8023023e2812017c001005e2a4c2728a4c81c7125c54a402f8936120401784e5150601544dc802501c62a0c0238ab102a62b1c0e281511419054e35e8ced0be1038e2728055137203660b3807b895228fa017c02f095228c40b382f500ab0c9c658402f949600bc2448047097100be02386ad19fe29545fa89c90056300c1a382210a4e2972005c19900160bfc550400b801629e40008a8d09362a7c244804700aa2a8c01785ec80ab00042508a8c805f1ab467f824f06bd002e53c8001151a126c54f84890332011c13a85a504fe01ec4e8802f15420d3c1278cff0d5a002c55381c505e62f0c0a084a91182221c68d8a3909a62f6c4d9402f8b4a13a2005ca79069e002c29e8a790862169421d8a9d07c60f344ba400b94f212241278cff0d5a0d3c29e843108762a741f183cd0966134c47940018002066400582ff02a600bc03d89d0805f00040cc802f00aa002c0718a9f04160bfc0a98aa10912011c1278cff0d5a0ddc06c820d14c6059451c85ed09462a8a1bbc489049e33fc356834f154e10c42d2843b140e0fac1e988f312ea134c25942ff832e293a0a9c17f00aa000400580e3153e12240238aa105fe2a8c264850702a627441a7836f9216093a0a9c00b0002054a1afc15313a10bfe005800101c62a7c01784a31472059c0b289b30242298a105c489008e293c0cb8027154227441a7824f0cbe1ae4179817f09b22a8c2518a3902ce059410542f382862f0c01a8a6302de26ca105c9b3046a298a071c00100160664179800b00aa000417180471542126424e8aa91ade038c4e8807b02a7065452740e3891e093c32d8643175a2a72005c20b092e082c02a80e306920d2c005815317ea14544ef415382a60154071834914a9054e02a80e306920d2c0008199032e275c6c4836e801700040cc82211576275c013800b05fd038e10580e302a6294c2d3835f0386140a1afc37d13dd054e071800103320b8c023835f0416038c25180010332088401782e30a1a28fc0b389b902a60dbe1be89f085ff0a0413d85a7126a140a071c20b0002066407182ff17ea065c4ea837d0016270a17fc20b05fe1474529820b05fe1474071800b025b0df44f2400b80162724518803b005e00041718167025a26aa17fc0e3041600bc000819905c614e42518ac306fa0bfc6c489c702ce054c4d142ff93c6059c0b289a50242279a071c505041601540718ac30416128c02a837d0d2233fc356805509120004171804713f2054c29840e38a0a011c28e80e314a5082e000819906f6082c562819714ad082e1b7837b00aa011c2478349041626ec012864519fe1ab417f8a570a5e2b3a17fc6d51579082e1b7837b087a10dc218843b04160bfc1be8cf285ff0bfc55e420b86fa27cc260820a86df0dec000805503320dbc55e8a5704422b142478047004e2764127865b0c86011c24e8a4100b22acc5d6849915990dbe02a837b000206641108ac506920b8c02384ab0a1a0d7e199895a85ff12ac00082e302a508862d284e2839b0d2c4e440e389122f6202ac00114f2015407184971501065e2d2819709d1054e01a812d80b62fca071c00114f200bc1bd837d150a27a40058a3502ca059c52f8121135d00be000802f033216940718a8309d2065c52540e3800200bc53c8199008e16942d384cb01c62a04242850d096e1aac09688b5115222c426b834d110a27340ca8535111a128c5448153146904b6071812c82a7190c66b82c1025e174459985650ace334c47084cf1185038e017800114f2125c02ac37b150900be0008199008e054c01780550692038c4544055805e054c02a80d30002066402381cd17a216942aa855b0b0a07bc54e8aa9079e027a0e6c0d30862169421d83eb154e08841e980e31196134426088c6805f054c2478055005e00040cc82c1008e16942d381cd05fe2a7c1a488c10e46230c32288bd099a196c2848cd7157a334c251849f147a2b042b185d085ff07340a9800103320bfc1a4850d11790bfe0a9848f0002011c17f802713a2093c67f86ad1ac50bfe0008a4e839b054c2478055005e00040238505039a12dc34a86ad079e33fc2fa8a9c839b14140a9848f00aa00bc000819905c6011c54f8ac3069222a432283370cbe00d435c814302fe2f7455e851d14a5054e02a80010332011c2d281cd1542138c2828153153e1a541e78a9c839b0154069800103320b8c0238bd1039a0dbc17f835f079e327c455435f8b4a2ac455784bf09c50bfe21e8437086210ec0a882ff06532ac45fa8c32839b01540698bd100020b8c02381cd09560ccc45583cf07a62ad20e6c05501a62f440008199008e0ca417c83d3115607342d28bf513aa1304271432981a609d42188cdc82272aec24c800680ab10c421d8055038a0f8c08942f9958e2fd44ed42f38b4a054c271422191560f3454e411382260154000819904422a840e28aa705c6011c2d28a9d079a22ac46588b911920ccc26884c5118d)) (q (ReplayFast.packedGroup 6 0x2b8a011c50d0a122af2005c5a70b4a177c567837b1535000600084a9004a292c005802b008e008c000849b004a294c2868d9b19fe1ab410640258056000424d80230016011c0138a81147a00942478349025e0134322865b0cc6180c017807d02c6299c1128abf1502123c15f84a1157a1324669853b094a2b02017c0010936008c005838b0332030c06289ef1b122752013c02b0046002c0178a3502ce00d41a68027139900d6000849b004601c4005838b0332011c02a402f801600ac2868023008e366c67f86ad17b600bc0b78a33044a290c0248a3a805f011c011802b0016143434e8d9a805700040178153005e000403d802f001600ac541834b13ae000424d8abb004600941c58199008e059c05a89f11b122952017c02b00160e2c0cc8bf5032e0734005838b0332015a015c02300e2000424d800b07160cf4000849b0046002c1c58199008e22a4015819701b22aea015c0010936008c5298167095228c2000c00b07160664000802b005e2a4a015c00114ee00ac548800b0716008c03883370332011c1a48d9b115233fc0b386ad146e128c2f68a948057008c0008a77004a002c02380351526123c1a486450cbe1ae402d817f0055016e0008a77001600d4549834900460094023848f0c8a196c66b82bf0282126424e81c7153228dc54b8083041e298201ac0010936002c1c581990442148454d40238002008c24d8a4d0046000424d89b100f205fc53b800b071606640238197004e2a4c4e7848f0692093c32f86b9005700ac28480e280572f74071402380160e2c000802313622a4401a808d139e2fcc00080bd152600d402d802b13d5023608f803500160e2c0cc8195002a2fca015c00b000229dc1a4802b0d220304046865f0d9e02840bf8142823f000452640bd8002002c1c58199005f065c526402380160e2c0cc802f023e008c4dc81971355008e01180bd02a7128456240bd80160e2c0cc81971ad5008e005838b0332008c5418057832e292a011c00b0a16011c24484b30d5a33fc34880bd07fa008c17c81c500ad02f621e8437086210ec1944023808e002c285848909661ab467f8023079a0b2c08d80bc823f00bc005838b03322aec0cb8a52805f00bc08f815309422af20a9c4a902a501260248d6882a7011c2508a41022a0484514867314d5047e017815280ab0cf4454402f8016011c01789b7135e26ac01389a30d22012667f8048805f00bc01a800b0a1213b4265838b033209ec2d384a9028601540ca8a4b0a6a1ba41a4898309ee241a02ac035028605fc242800b008e01544e6834d0bda1abc26c4055806a050c0bf84850016011c1a484d90d6e012635686d4805f00d400585090992011c540848f0692294c0a1802702fe0dbc4ea400b8002002c024802f023e2a4402a89b6823f126c4d88331092e06b454a402f8092002c0178001008e047c53b8a91057e123c0d781db044a281454b80230cb6071e24b8499093a2a5454c8a37099214ec0978cd2835f000413d827f14c206bc24c849d09862a6451b823d02c612b20d7c04702a3298413d827f0932127454c861d146d047e08f80490936002c2d285a7158614cc2f2411f8936294c024c0010092047c53b84a11509047e024800b02a2071c08f850500021b3454d411f8002011c218843b023e071c54a8a61151e06bc25d86ad19fe0ff450281c5152e0f8c1e68d9d118d06be0b281ae823f047c0e3c05502a712844dd411f805e1214000804713621bac08f41518092002c000815102a62a520d7c4a3146d054e012802f090a000402384a3146e059c026815314c2071c24f8a9882a700040238225152e054c54741518092054411284a1159606bc28286cd159d06be5a08ab282a301242508a6b02de16942d381510a0a179456741519566011c0a881c50d8e283a0a8cab315962b646204049801600bc24284ab008e141c0d7820b0466012452589ab14922b8c01282ff096e33fc359824314a22d041fe8b6f02a22962024c00b0466082c0d7802f0a0e0bcc17f8cff042a00bc2428001008e0c9c0b784b70d561acc66b8243009212a45d98083146901262428047004a093c6018307008e0094601834702de0ff45b7858f009205444ed8d8913e905460e28150864f297c5328a6d07fa07145004215801600bc1198507035e0bcc17f8cff0992011c10a8a5f1882299210ac53d090a12ac2d2816f042a236c46e85330b39085629e843b08620f8c67f82150a661ca429f42ff8a0e1214023889085e700bc2428047112226bc0178485008e33fc1278027134508ce10581af005e141c242804705e61ab43558cff19ae0bfc11284a9046626bc4de824f0046268c1a789a68467089467f802f090a011c1938233146a290c1278023138e27f41a7c19519490c9e01784ed19fe0d7c1128485008e0d3c1bb812f02ce0c9c5c24377946a278c1278067169a271a1afc485008e0a0413d81ab03aa2e1451a824f004a271c6c98c02869f1214521834f03562e12112c5a504490d3e54389f5049e019c5a689da864f06ac28384c9094a14f467f848509560c9c29d86a50e561ca42998594864f2a244fb824f00ce2d344ee42ff808e26ac2548a3102ce349a179c02f090a011c259420d97b628c2105c1af005e141c2428001008e29dc52689b104161bac023824f139e06542a38b69152e) (ReplayFast.packedGroup 6 0x1892002c001187a00140ed843108760f9c00fc8e701fd00160008c3d008e0a0413a8023159203fc196832b06c60d841d981a5000a299c4db89d5003e009c51e8c0d0d19009e2d285a7094e16642f04005800230f401180ff06c60a0413a8361034a2b241d98347063e0cac196817f008e10dc21d8005135a26d44d882f5004e05944d484a3094e26ec2cc840d137e36141fa8998804f26f424389b5086e10ec61880270d5a127c35b84d9137500160008c3d004603fc1b1828104ea0d840d28ac907660c7c1958047000a05bc0178ab5151e274c243868a805f011c000802315920cac18f80ff06c60d841d98c3d050209d40d2800502de10dc2d285a70876009c24f808d0b4a169c2ef88df11b213bc56740278b32103446488cf082e2352002c5a50b4e299453089cb14d2007c00285990bbe29d2002c49f094e29ac51985ed02ce00145eb8a1a804700045b0827504fe2d3a005c0ff0626293a003c023001600040178035094e001c0268bf900ad001e013800116c2169c0248035000e160421d84310dc1001e0178035094e15d42528083000d012600080350ae6009c02388b305a622fc1c88776806b00bc0138023095600045b08047086e10ec3518049006a233c459805985d2103201ac049004e00045b08023095600bc351800700160e2c023803500b20bf45fc8323016a2a4a02cc4370876015c254840d12d20b4c4bb83910f6d015e5188165149100d601780230016000402384a1094601345fc803514a1013651f816514d1012602b83ef009a012202bc00100162ac45fc8a50805f009c0038431087608d4017404d800e000419186a68093001c02483f707ea0454516404995320fe408a8a1e804f0004013838b01fe0c4c2518a570002001c20a838b01fe0c4c02b40278716000407f8313000e105402d838b000203fc1898a510002001c20a849f071603fc1898023008e009c02689ff03b600d2013c001000e105424f838b01fe0c4c0118b6103de011c0248026809b00040038415071603fc1898023008e0f4452c8049846a00d65268a49146201ec52d402794b2121c5268a3114b60164012c53b175a2d1c2a44023800e002c0008023065e2aec5fc8a528047001c015800b071600045b08c3d008e2f1c56482fd0046293407883cb03de09d413f821b0aa2294c26384df0226283404f8ab0804700045648bc7000e10ec11a8048800f002c0008023000e009424d84af17f22aea012c0250001001e00080230016001c012ca9317f22932003c0a10716000401a84a9146200042508d9916c202f425484ab004a009c25280a1041e008c005838b008e0134003807d04861acc6b640bd8002002c6d040a1814226ac0508023017a12a452640bd8142008c05e84af149902f60508023149a011c25284a11b322924518804d16e6296a050c023001600045fc8a93137229a424d84a9094a2aec0a7816f01a9008e005838b00020b8c01182fd17f2028405ac37b1589028624b833a806b0c4c01a80fe80470b8c1c5800116c210c421d8023093a128c19d8ac901422b8c107802e8143000461e838b178e2dc402380a11b3222c2050c37b1579008e4d58027009e008c282800b00022d8402385a714aa28c45fa89c9003e02845298d99004a01f42fd8cd71abe140a011c02314a6028624b837b14ad008e4d584ab0002002c5b08047009e0094040802700fa007c011402780160314011ca5517ea2722003c4ab008e00840118bf5000e28345b981db14d1008e023801f0462076c013400b8046002c4d58023005629340008c3d09960a0413a8023034a2e34096402b80020c8c658402380160e2c00082fd00460cbc24d849713620dec4dd4023804600045b0838b062603fc2d285a7006a00ac2a8808d8bca1672015c00107160c4c01185a50b4e177c0158479133901561d3897e8047000461e81d700460e2c18980ff05fa09ec13f8035067601542538b19190501561c5800105fa008c19d831301fe00d45b0827504fe01544998083886e09ec2d3827f0876045411d840f0b010156000838b062603fc01a80231ac22d84023843d086e10c421d86a300aa0d344e789d5138e277461989cb00f705945fe405592f60e6c3d4402380020e2c18980ff1ac20bf40058b610952129419189a9006a268c4db89ad0d460d340b288be8017132c1c5800116c2011c038800b0a0a008c17e8d610626130407f833b006a12a425286a3004e0d3406287a8804f27544e389dd1a8a272a011c38b0046126c2508534804701ec0008c3d050201c41c5833b18c22f1a005c07109960e2c013800b095e008c03d833b00a901ee24b805b94ae015e1bd8a4c80471424529849714ad002e038838b00022d840f782fd062603fc01a800b0a12015c19d84a10045015e24b8499093a2b34535867f1481002e000838b062603fc01a82fd004e015c24d84970986002a02bc071067612a425282271581009e03884cb071612ac286802700ab0004023843d086210ec5e38ac905fa22c41ba8ae30a8e01260ed8baa804f14342558071071600045b0833b0952009c6b0802511a60e6c3ba4027800210c421e8071071612ac19d84a50a1a132c5b085a50b4e0dd407f80350d46177c5e48026806b0004021843108762f92017c1db07cd00ae2868ac2804f22f41a689de804b01c4140827b0406))))) (q (q (q (ReplayFast.packedGroup 6 0x339a1fbc29b0c710fce14787b10b610fc6234856f0bae0abc2db41198826046419c42f388d20bca1f5c4fb0c690d661ac8cfc860b0a141f54027860a009a179c1091a5d09fe22882f284eb0abc13f4005852a001207fc27501fd0616145818487db129c66743eb853e2c721f1c2931a3d0f86157896c87b30a8429b438588c60e12129c25311fd0f4e234857900110eae2bc85b68723153465f41c581d601ea0d1c29b0352138405688e7038a068a1c4c5d70ad10e062ec81b486d7153414d80eb047231441f4836b00f50df622387d284db05e413642cd8542107c2108389059a19f412e8c5a817302e4239437b8b4a34d21bcc2af05050dde22f83b686df11842c3435f888a0d3e14281ac818f0e6c063434d8caa0d2e33581ae86930a1c2218d42866f046c03d411199be0442198c44704410cbe12a8d2285eb095417a432d821e104a195c567174d0ca612383278512318c2d7431f882e0da2189c657196d0c1e22385bc8607111c23942ff87620f7217ec447167101ee22c807a85f3170c284847485ef091c12d42f582120fb2179c54d19a10b7e2348d328597179c68040758af601d215bc57904190a061c785fc84ff13fc204427b8aa611f2127c39307321e6a121c7bf0ef21df4268877e847b0e343b14021805a2bd4010823b804e2bc211ac4a1092e0cca119c1e704a2086a118c45901ba04aa113c419075a11da112c45d041508861448d02842b105c1e0847101160f62107c0bd06a1083623485ba810f021c042801a8417110c239420388d215bc2dd41db88c21b6c3728ccd0cd6170c2858474839b010416f41c7888e33e20d7c39b057506b61d883b6830f04cc0c341a58a9e2ed20d0c28516ad06661518cfc832f0ec46a040d58546118422380d482a717ac69b85e682a30ec423b414f88c22cda097c3b1025b0aa464d403588c200d2093c6d302be05b4627411f82de05ac56d41118d1e04440ae8be682270aa427b80b305cd03fe14080fe8223302c0b08c5481ff00040d040e3852a2e0206cc289172103561448368819b0ee465740cb984e0e941d540c58bae307a02ec25500b9030623880bd8cba1a6a03ec2af00f902e61ac82b6816b0a8415c40a1871a11d204fc4db1771023626e862c8113136c31640838532122a040c651186d01fe07588e680fb13fc0e8407b853604aa039c1430439018e22a8b1680bb079c1568c7680b70a245954057851a338c5af404f85521b12026c6990dba2d7a024c24d04b5011e1d383b680870ab44c74035874e11d2017c12708dd00b6651830506360c44645402b88d210fa013c2f706062bda012c30f15fd008e650847680430c2417b8afa803f1a6423b401d83ae17ca005c65d06a1001e6a583e1025500162a98d5880070a3c26984470b6100060008007000a000c1e5800a800700140038a9d008e000c54f849b0932127400e4003800a001c54e804700062a8c25084a3093e00765468d6f005a2aa2001c007000a293c0038005003a0714503800116c207bc0238bf9154217b400186ac803b00140038a9d00022d840f78047154e121c00e8aa3003e17b444e401f800e0014023800116c207bc54e8aa7090e09d400f827f043612ac35686c90a9214ec55484a5151a032c5108a4f02220cec17e401f800e00140008b61086210ec10781db07ce002a00ec4a10946127c5468d6f004a2aa2002c001004e0c7c0138021003a00bc011800116c200140e28007187a011c00f853d03de16942d383cb0aa20b4c01588d511be237469d846108ea1a6436e85bd114d00ae0b78165134e26c44d4809f094e26fa013c021003a00bc002800116c230f4023828104ea2b245fd80730aa206944598027173100860008b61008e10c421d832d15921b84423401d804600045b08c3d0086011c1408275086e10c421d801d065a2f2c0158089159201cc370805d034a1814013896915360fdc517401d805e00045b08005041e07bc023801d0042126c25484a5136e28f433f8ac0804326c4548832b02a10076017802300022d84002820f038a07bc13a85a50b4e09fc01a8ac901fe24c419583b3003a28f425385e50b35007650589b7004219d40b1867f0bde28940668ac104460fbc24f801d157900d6017802300022d8400281c503de011c1e58551019600d41958a0b136e289404f8ac1093e129c55e8a3d02c617bc52980630446007201ac02f000230f4023828104ea2fec03988b3034a009c561849d166100be011800116c200141078047006a26b40178a670936126424e832b02a229bc6b88ac9079600b201ac02300022d84002820f0086011c1968cb101122b24530805d0796032c50d402f80022d84002820f008e26b40178a6109520c7c5198ac902ce1544459402f800a07140008b61041e28044d680210046011c027802f14de1734016866d0cca0f2c30186b301fe0de403f8361146614b425185ed14d500be0278005038a00045b0820f1402008c02384a714660de40b3808101722922011c00500022d840118551187a00bc00281c5141200045b0820f14ca011c5e3832d06560c7c4da8aaf151e00840b7804f00fe090c35983b90a0a12dc2428ab10a4e2ae2017c28104ea0d8c1b081a51572009e2d285a71b19008e0008b61000a083c53281c5159203fc196832b063e0d8c1b089b5155e2a3c558823102de) (q (ReplayFast.packedGroup 6 0xb041da8c87072a17646464235868e0cdc020871d0bae2ee410182350a2e0ee21a3c469078e040c2074337865a15e4209432d820e02ac166c10f00f50b0e03d80e90ab1083e04283370157029c055801a80bb002c38e805d0e3e0a6c11c84cb07120ff43a9854d06d632fc39f8d51041d017638e800b08c21c7c14d823909960174166836b0e62083e15f82c3088a0e941078c3880bb0ff4075836b00f61bfc02e873c859b0ff4166871a80bb026c02e42c5817a16e213dc4450de219ac050405d857e0b0c22283a706a602f423a405189a60fca005c05d000e002c07584470e421c3437a828900a21c5422e84190e3a1c3c12e85bd0a7a2db462884330e220e9c1d484750e361a842ed8657172a101c383425d8dca08a6335847a80a3114c65f83c305e614f43858327048e1c7437087088017111c11487210e1a1c440e2871300a2106c38d870f0e3a13142b7800b0bb616541508b6284531c8438686f5038a1c4c20d870f0e3a117c14484470b420b1416182290c22193c34b840708ea002c233422984ce06b438d85db07660e6c555420b8e96105c3a241c7898a356a05cc3b30971017602e8461088e001c0e2820b083202e4133825f0e3a1c3c07586f50e1a071c0d6853d0e3631442628711074e356a05cc0b90e19082e02e8714838b1c5420b871280bb001c02e86f50e1a118422382a3051206b4389871b08361c3c38e84c50736356a05cc461088e097202eccbf0a7a071c3864007800e1c6402e80d50e1901763868719000e017405c8715038a03ac38941c58e3e1c4c13f871c81730a8c23085a3058a0b0c22180b9167a1c5438f86f5048a097c0d6871b01fa1c720a6c39b08ed03f62ee857316b103e66a583f6800f001c38e409f89f60ada045c5a506ba071200fc45904f5001e02e80070e421c3438f801f0de901461d2814c803f007c38c8715088e0a2438880510bb61c6c0a886990d421b7432b80a30006101c15c84cb0e0a1c1c14f8297015a06e467381bf05ea1c2a028c1d304060abc27681910e0d007e38a871909920e9c23b86a10cae101c38d800b8ade11a413a8706800f001c2eb8720800f001c14d82bf058a2ee45dd85690a7a002c3a8873f0e8e110c26d83d50ea6014434c875102a21c0a005c71517720a6c2b480fd0ade080c6a584a1065a01ea003c0f905360afc16180070bae1d443a98445074a007c3a382390996002c1a8401f888a0afc16282c300160d4426583f70a7a0f5404584768017190400f400781f20d1c14d845917722eec2b484cb0a7a001c00580fd0e29002e1a3809f057e0b1416187510e8e1d4c1ea83a500161a0207ec2bf0582080c2508c8881f30d1c15f82c5058618b41fe81b10bba132c04f853d01f20f54340865d06a20e343a480c10ea103e63a08747018313ec101405d8e320174388805d01fa117407c83a7088a03040758041057e0b14161847114fa29ec59d40c1888a0afc16180c081fb117407c82bf05861be4222838d01fa0306060807a81fb111415f82c501a603ac1eb86fa81f31c7c38c80fd0e1a11742d082c5058603e207ec447089a1cea04fc09f0e86112439d409f8886111439c405d80ba1c7c38c845d0e1a0a2422385a1058a0b0c04f40f98512027e59e826706d1017602e86fd0e66027c3a8874f011210a43a6409f8dfa0a6c1c080290bae1d3a02ec70d00ba03e422e871b05360afc162809f1976177429e8745088603f423940f986d61c7202ec45d0536115c16282c100ba03ac1b5812b01361c041d8819708ee091434b869b0d06182c2008b490191017622e805d058a0b0c1338269167a110c389405d859a117415f82c500ba1c0c38086fb0bae110c1058bbb0d3214f466c405d88ba0b1416082c30762065c23b86970d421a0c32b83ff08020ae407c822904c2097c142861108861d14397874700ba1cb205cc2c5058611cc05c869704c2097c30842cd87320b3205cc2c5058602e413382691679119e1d8871a872f17940144041993a01ec02082e08183026c0608352872b0e5c1ce83950e6d0e5e1ca86f686cb0a9c1b24395872a0e5c37f42cd88ce0b0416182cc829b0afc1618289089a0532264c289089a0ea2214c2a306cb186433d836487530afc16183a9029b13440a68b90871f079c128892e85cf0e3c173436588ce0b0416184ef1a510b365aa84ef06c909762d082c505860c4c2144219816620020c8c0b305420e6c22f82cd076e06bc12e8b870d2d03de48080f705262f4c0c88218843f34742a9821e898f32045868163189d044e2598421022513060bc81d70a9512ee26e85d9177112e6169844f01d62ebc35f83c5014e021c260833c896f13141d9833c896b11d4230888089670aa41cd84f7036d12be15083b6895b111401a4495850e350a248cae902c6305a247c1e5171d122e13b8ce885f31954335864f199a0a8c230844705f20cc2244c6c10d86333436e8c14890f33dc1fb422189a2088209dc1fb0c1a04ea242c44509030a146a1447f8a5e14945dc415f933e30845f8815f15dd05760ae8c4e82c33204610816117e108862268220824f049c3698bdf02ce301a23ec3a707b911ee22381ae88f30ec4580446f888e11fc5af443785221b5a218c5990a5e165a138c45504e110760f580d0882b1ae4365435d88d20f0c1ae889887fb15340d843f983ae) (ReplayFast.packedGroup 6 0xd4093889912020b1c162412790b20e9c01a883f01d20a5c4328127100e0a844408257033a220c20382fd0caa14f43358435046611dc170882d02b61f541e6824b02963062093c3a7107e22040ce8253110620b4144829f06ed007611f8173003a00d6222844709d2007c42b401d847e06ec0748173003a0f0c44c845301ea32fc623801f12020f942f180a5010e006c24181710246157c20284a70932049c25b87c8803b08fc1898173106200d434b8699199a190436e883b09ba05cc418883308c2094c40d82a70b82157c0bc819d107a095c0dd86191072075c48184b3003a132c2d584bf1a1912ce04d80a50b72006c1648171105d0c4e11f84b3033a145c0d783130226201228bc19d04a606bc3508657196e20ac61687d2896705cc28a86a10cae12cc65b887e896705cc28a85a509660f7c2724515895a2152272c6a104ff195c687423f847e139422384450a2a01fc075898904fe261a28ac44310c9143e13681a2858b026c162885889cb08fc41f823f103206bc264c6a10cae096c25cc24d0fa908fe25c84c9088a08fc03f8854899f11142218972899312e414b823f1132114c03f80eb058e04ac04d82c510a908fe25c823f099a132443f44b38966200a266c31308f512e625c807f01d609fc62284cc8907041c24144cd897201fc65f853d01d609fc11f84e5099a0cdc2598800899b141467c84cd068e201225cc4cf088e110c27484b910c5133e11f84e50a2a133c25987f0899f0a8c23082850a1e06b4267451582261fea267c113099d143e2a28cf889cb0e6c19b81af0d42195c65b84e4847f08fc41d450d821e142e0958401814a100226ec1130fe9132626485e70ab22eea264c4dd0ab20fda25cc08d03450e1e04c820a847f202c11f807f01d632fc418827f0a7a111401a883d0d320a3430b423f9066110c11f84b3035e1fd434c826d0dba068c5af883c847f20cc221883109720e9c01a84c9107a1a5c0968ccd0cf21fd40bc8619054e206c2bb8109184608fc0c582e3014a02641a084ef01620e1a011c247050a008a162c2c5035d0c4e18986a08a130a246a1450782f2075c0cf44f5850a205a274c443088a2132272c48110260a6440b44db809a11d226cc883011a21f2267c801011a2012266c857011a214a264c839011a20f2260c545109912e6223883310622d7c67d8034896f351c1a586f0864f091c2a28326889f0f0c22786e0890b11a42bc82748907040c00d43f396860a0a15fc56f057e104a1d4c57b18350d261a4886685330a641afc4dd09810d56222841b059211c405ec0bd06a90d261af834904520224435435f906a0d241d4848304521d9c1f9839b092a0d7c11b88fa89070d24114808d10d50fce222884e875320d41a483a904521d9c1f9886b0452177427e8d0510dd0fce427886f0fca1ff42ec809d07e62ee21d4c229097621ba1afc8f5090a23921a4c34912a21d9c0488923050a264c1af83a8847f0aac12a8b21047d1006054801a86bf08a41a487670052175c4ca434990d221ac3b3822909060d7c41a83b108020dac43787e50692216a200c76706be20d43f28467109d0d7e43482290906068c41a886b0ece10046a88229033a0d7a11fc20b047e02a40f5801a86bf203c1af884e895704742cc448789561634243419d88b203a42a782571a92067403d44838452120c43584898bae14046824483906a21a43b381f30ff903961e280e488cf0a1c1d88445013a13542418c39084a0d5c33b86570c66119a241c2870d321a84315865708cf0f5c1328cfc87af027426a8188875333244cb428188be02cc2798280845321b443384470ece20d414482291aa210041b2c39b076d08a641a83d70ece0d9427f8229075218d44354229851208a221bc5db18950d963b38365106a0a2422383d70ece05e423383a910d210dc22f81af1aca1a6442786dd00fe120c1834467906a0bf4233817300fe120a1ebc867106a1d9c14483d704530ae411486548907203c2a2885a88cf21a4110884e885319643374415888e11d467d840286cb117c1b2419382de2b7a0c6c18d03260a0a200c2a310dd0fce26583d8800f001c24143d785421ff20c2c6dd0b42028c0c2864685670a2415082b30ca2168458784d302ea181c0c2c423030909b60eb826c83e713cc0c840db83e619ec06d43d5851a3592089c39b02250ea614f8822872b2f7420a854886cb1f9423c886886c3345c00d43538546331c59b435185460a1c66380da8143111c05041db8912076c2874347871a13dc69e4337873213bc69e42f987322c02176cae705da0ce2050c40319f60282160c55f1a1908d622280a081cb0394683420185f232da0e6c54f04ae15cc2cb41c584ae15442b68596812714f41194007800e1c6202ec0930035002e16984b6800f001c02e81c5000e0174005871308361c3a005c71d05d201740e686f500161c7c61182010e160d9438d42018112131407e80410401073639080070016017438f823503990afe2eb84a1040508d60e282350af2128410642358bae1c72105c29b00f608c4073801a839b0a6c0e6820b0bae2eec5dc823500820d840bd84c30ada166c090833a846b0afc1608c8c839b08d419b80f9853607340bd80f900f50cde1a3829b066e0e0411a82bf05820e54643434785360cdc1c0823507750cde11a8041057e))) (q (q (ReplayFast.packedGroup 6 0x131c0c98aef02ce30820aec15d180d0b0e161880082330ba408c859a850710ec68982828133006c20080988587044c43e42b786360c3c579424f8bf21a82096c3a5025908c605987f4845711a45ca421181e23452106c3c3081a01ac5cb420585460a7c41641c787620dba0e0c50107a5068e1c98760831f0f0c234856f0bb60834094c4a10819007667381c106f5006614b801d08d200641e1845301ea03ac09580a509062e5c252840e81830e641c687a6806b330c23a4019806a00643b640b78b4e05e41bc40a9815a13841b94059852e006c20080e7025500d6197801d006a012e2ed80c0806b00742b7805900960eec1dc817111ce043c01a40598ade11a40b980a9020e0f6c216840d05d202a416c80588153095c074856f08262dfc01a40598376041c08a83db08023304054404b803a15bc0258171006a040c2008469052e043c095842d00b1012e00e8297009602a405b81070206143205bc019049e00742b784130952142c6568bcd187e08ac3ae40a98ade11a4216842f02520dc420681070206120c2508b43037231b2025c56f08d20a5c008800f01ce02a410580350256045c216840d0936156c2cc4019803a0a5c00c804b08a603d416f80eb09060294095404b803a00642b78469052e012c05b81070206043c20088e702560ed42168117022a103424d84a10b3606e42ed80bb019b077c56940b7803a00642b7841305de00d2025c019003a15bc234829702e200d40818401021e239c0958117022a10b4206804b019a0c842cd85db016e0b82066c01d003215bc0b880350206100414b810f0256045c234842d081a012c2178115067a131406680b7802202dc56981df0a020022066c10308d2120c5a181a30131012e3448325121100d62b784690b4e0a5c1b8841103160f6c1e384010256039c00d8b4301322edc05d84090506072417a804a803300742348035033e00641e180f5003e01fc44c80eb05e6103c202832304b2048a00cc035019a067c00e845908d2169c0c781c7015a00642008579082605c41718061163e08140928122840b0e6c234824504b20d6c276825b0c9e195433c866b035e108420f8382838f067c234829700f608c407385790316104c0d182ef16860e1a0d1cbb701761404204419f820e040c20082cc831f00d4066801d0976116423485a7033e02b41dc839b0032100465780bf0b4e15f42e381ed031e319a0cfc4bb00f6046c0cf81a307720e6c59141a3858606a20cfc07b097611a45db80bb02f2068c1bd83b90736319c04a835b0095033601a845907b6041c00e8579017f0bbc2094035803a11a414b803508a603d403f80eb197e101409580a5090618142ab82eb07b500d600e819f006a121405f892d1076071c0d740bf803a0e3c57682fb006b067c05f801d08ae02b447384df18be043c07480e701ba046c1628035019a08141088469056e2b4c1ba851d08720d6c20782eb123d0ade23483b30a360d6c48f421188362182102c39b015a2bac056853315b9033600e88e7015a046c62f8469019a0844576419f803a17a4108819f125a20ec57683268387077c635419f88d2115c05688e701ce0374087819f055e0eaa0cfc4690b4e02ec01a819f056e172c0b8818b0409067e2db849f0b69033645d8bb70176315c0e185b480ab0ec402a40bf803a033424280bf033e20ea0e3c6a10cae200c150840709ea0ae20cfc92d035e1a8432b8803080e21fa05fc01d019a067c23480ad11ce0b1405f811b122214741ad8aec819b00742f480bf0736033205fc469015a239c08d8b27161602fc5bd8c71012a2ea405d419f896e00740cf81c7090a02ec21a80ad11ce046c48944b7833e317c21ac92d064f34fc0d741c78bd2071c62f8c7e833f0c9c2ae819f086a0e6c65c8c6f0a6632aa21ac5e9038e317c642432782e60bee49681af04f71a8432b825b1075071e1cd83b90bd232ba0cfc91b12ae15144a6401d803a1dc400e819f038e12dc17d839101ea03ac202807b014a120c3d4827b1a8e157c189c2e9082509ee230827a85f700740cf84b71a5a071c17d808d066e1daa0e3c19f003a071c26e83270f5a1e841cf83130f121f043da841b1a9e11ba193c4dd038e0bec00e819f086a0c4c67883270f561e1c3cf839f09010c9e1978326886b118426e81c7003a067c67887950f1a1e0c3c7828d073e11d434c86dd086a336c2d744dd803a1dc400e819f05f6071c62382d9076a145c3d987ab0f3e0b2420d84dc8a2f0bec00e81c7188e12dc06a850b8ec2106c3b244dd873e323a0e3c1c7003a1dc224ccb6309310c9e3b2875d064e1d6a0e3c2fb003a067c25b876f08c20a243b18d65071a071c3b544b7803a1d7a259c38d0f4512662cc8597098a179221ac7910f2a2d7c3c1440585ba22621edc29701d206ec2854371885a183a189c89901ea0b720cfc0ad11ce0c4c0cf80e701ba0bbc01a4313815a067c47380e701ba00d4087811b0826129c03742fb803a1db201ac0350035067e0cf81a3058b09b405d40ef868603ba0cfc8e702e6039c05d826d0bca05140bc88e7023602b414b819f037a007462f815f0ea9064e0c984c6847f153c0d4420587760f6c1b8406780ce104a0a5c001040904fe63c8aef05f631ea093cb0716f202fc592403596861a7a019c03300f5006600c83c7027d007611f8173003a) (ReplayFast.packedGroup 6 0x237445388d900a2222a1aac93703aa13fc0f0424388be11ca11dc51903a905be27580c10772078465989390485058e585816302de127465a41bf83c231c20aac20519f900b60df83e0804f06f40aa8360804b2bf411d802d004e0092061c0c318cd05b6639816d15d1058e626816316150d460a1815e8007217c00187e2857b209c00187da809f20e4419804f107d09c622284b5074e1db20e6c87b0ede04bc441409382ea10a400140638692024c0318211057a09c41a8804b039a00644a986510caa1b743358a73095a0d6a138c351039a09c21a8c04b06de21621a6c9730836257215ec211012620ec15e801910aa0ba43f542bd90fe007c00c84e90542117c3b687eb050e0d92138c83d003225f43af423f9322106c4b7409386920844031823f089e018c108823f042203cc22b829304e20d3424f801912a6193c32a8ccd0cd606ec12b80e90256029c05584830246018404284130abe15bc6a3845f10ca1dc4049884a84e31d7c089804b107d08fe11f834882d705ac3b7423f907608fc149845701d20064095809b12a6194c30580c70ed9053632a866b029a1db211fc09f1102044c3b6406380c60d22027c443009d018e1aa821104e220e40318853088a00643b587e9074e2e941438d4310f618a443e406384220d54138883900c621ec22b8293054200643f4840705fa194429e862b04ae03a45da812b0262026c21d4063847e018c3f4835110f909c61aa821108e209c415e43a586b621621cac39908e90af61ca8c4500320af21aec3a506b90e5612b854f0926140c0ce81dd077203042798c6884e3113c138849f064a0af2138c2a1052a153c11f806304e2117c265849710ca1fbc1cc8394857b254c32a866b0579127e223844310c5125e150889688e30d5423882108927175c612447180321d7c3ee8c471066110c097883f0c5220f41f2c45f08f10d561aa8210871f0e6c1cc876a86ab1db443c81f31075085642f83b10ec9084602187f08127106c23840438086084410a40439006085404987f505120d540e285db00961fec3fe82250d42195c02187f30f8a16b21aac8010fea0a2400c87fd08ba35940b987f88127200c10a80930423201c3fa84cd0eb1024e3eb87f50422012c1a48093038a1fea049c45d0512111c20b822506d21a6414f86dd052603a43f98093060d0846223849310022c04587845d053e08443fe42d5873e0d5210ac21510060674402421590060b5410a43899a3a0dac27342d58fea20143eb82950712007c002880706361ff43f98d1105a1085640187f5100a1f5c3fd84430a9e06c43148493092a201a02ec3c3042a01741f24211871e1fca02ec4690b4e0f0c10881bb08a624045d78019002a10fc16a805c89271d641d88800836b0a540da44918bb217aa246c3b9007e31aa238c3ad08e1121620b892088ab110c257443b850e31f21cac28708860eda06ac2a3088e03540a38417074e0a2422e82b916720cc43278ccd091a2e9c2e18561072910e606988e6869b177422a80e2862f0a24223834d0b590c5623481b90ade04a20c0c1e5051619440c0863b03fd06062d0864f0ca2192436e8180855b0ab42b88255061704046954309856e0c2a009c013001e043215bc309056e0c42184c309062a0c5c57b430b86162c0a0f5c4390fcd073e25381ce81c307ac07086a8887304cc3e64435852a3524165442189962c52137c5d707121534137856d0b9e125c2ca41858682103a04fc5d9013d014e1448247030a014a20fc2a314e110762eb8d2482930ab469840ed8742052206fc0df01da006a09ec13d00350b9e1a084ef05cd103e2318bb08103061c126862b01010c466488ca906222c1211dcafd005a08ea206c4a10952073a204c297016d04ee249813a8147111c05144058bb201d627d807487f7020c2b6842b07f5010e5b584a300850ea62ec83a887f713ec2dd41b38bb606ca1f9c42b04e90f6e1a0861082fb05f41bc42738a7a0c1a10dc27d04e6086a1c1c5a3068213bc675861907060fec13385d287a70a7c40f43d19a7e0af21e7c29f076d0f361448d64875704cc30d4393874e10521bdc3a704790de61558b2c86eb176411543738fa204cc3f5402f88c200bc2df436f82261d8a1aec39910a504de222813686b7220c20187ee868f21ec20187e8846b117c11a403f873600fa04ccb4301310cee2228346843f0a5410f42158b4e0d72109c45d042903061cd80c08297084c0a541cd8bba0732112c41704490be622f82f8838b176c0e2432d82060cb207bc27d01ed069612b81a4853312f414c432580320d2210ac44304290c8e15087f886430a84401431b85420a8c403430f8542200217dc399071a251a175c28516350ba615082e28407175c1014137882a100c26b8425026d0b8e26b833085070a8467e4147888e142201fc38d0f1d00ce0a3803f007601ea018c031006500ae141802a85c3124462b415b865e056a0b6c16d17d104b6222812c809f13c402742d983da0fca068c401024a0342061cb5b01862b92166c11f161901160878115008a120a0c9c15703250b1661586188057169c01541938afe09020b5c113110501be175806e82171004092810b083900de1998037067505962b9859a82c305841e683cf02362e7a0b0cc9502360f445cd4037806e0b820aec16102ba05940b58bde82cf)) (q (ReplayFast.packedGroup 6 0xa3c33880930542017c1db409f80f2347426580130086240404d87eb07b220ea03cc1ef0026018c22e83ef008601e467a849f08e61a8432b8953107501e606b807903de004c03183ef19ea117402184730d361a84305865705061d7c074807b0136031a03cc1ef0026018c02187e30eae03a403d822501361a6c30580c680e70a0c317843a80bf215443c83ad0172211a010c0f306061dbc0a8887a80270084475801280770ff41c44039853e20aa010c01300e6127c06f807901e200841a4845d0072089401d847480730a1c129825701d20a4c34c86a10c561b7432b80f7014e10ac095809b19fa099414f8183105604c404f402181be03c41438079002601cc24f8253007203dc02f8021035e19443b186dd14e503de102835881e3037c00980730fda1d5c12987db062e092c3e1407981be004c039849f04a603c403c834908ba03cc112821508e903ce34c86a10dba195c67e829f057a20aa03cc01304a601cc06f80f1093e095c01c80790182055432886550dba19ac23a8461074903c63f687570fb61fa41d8829f04020f743f780390fc9037e0098073093e094c12b80df0fba20cc40d883d0ebe03c441a82250d2e1a6466686dd05a2355441f853d0bb612fc2ce40f1802601cc41e87dd08be017c1c9883081bf004c03987dd107a1d7c1f2883881af110c43040a78bb62e5204fc5c51aa9014603d8051002a2d1202fc257037603a414980f308ae2dd4095827704fa02ac083826b0246017c27e81d480f306ec074829301e6115c5ba812b03c209dc13e80a70156120c0e5812280e703a422c807b034a2fd46a4406b90be105c434405189fe17640e78d56807314040dc403785f2217a010c2050571004e0098021006e03c42a9807918b100de0098021052a03a403d812119de2e3413b827d03d224dc0f0847f09fa0754254805f0c4202ac01b852b0a662ee2012c34b0dc9008641d876d004203a4149801300e2009412d86510ca61b7430580391202048404d88f7019214f423683a7075a0ec42de884910f602e442b403980260a4c074802500710086074829300260084012c24515da079c68d401f98ba1db2009c02500a2007c009824510761db412d86550cd6218402ec443035d01460098025023a01ec122834900a201742f58d1d043e179c294827704fa0f8202ec83b04b61954335822510c1014603d824500a20abc2488d1d0aa6087c0f083e904fa00f41b68b4b126d01461a48cf504f6089423b803b87361d92012c013004a00ec1288051045232fc29e883b040a0bf443f4051910220ec414832b10fd0096009811d004a00ec480845300b900ee00982450073127c41d83270ed900963e8801304a208a401d80251202026c01c841900a221fc3f5806985f221e201cc45d007206fa01dc2290bd20094480809b00761064028c76d108e21fc3f580b90dc6215201dc5e908ba00e601c847308ee111c1cd876e80731a6434d86a10dba182c32b8d0f107a1f743af8403073620c45df80b9105d00961148cf508ba127c23986a10cae343c41d4021829a096a009c0e900a203a401c803b00f60f8c0098bbb040e01ac0af4013807201ec1f1827d04ee048c009801f065a0104034803b00420f84368852f0a66147406b81d5095200941f982430f3a08fc256834c807703a401d8051804200e4091807300a2116419684e70869014614981e100a101ce14981e719de01ea01dc0e90072048c009801f020e00ec0da804100f60f8c13b827d09fa01cc5a281d480e712a424e8af906721f2a01dc1230026007c03d832d07c63274368827704fa24dc29785330a3a0cf40ea84a9004a22ca009c0690526004c5ba827703d213f401d40698b4a0a4c0f38ae102fa33bc105403b802604345ba827d089d00e601085e30072078403982e1093a05b40a1803b02dd01460098b7504ee07a4028403980e603a409180690042178c01c890117a6114c07b83c30da209dc10b8937013e01ae24e806b059a2bba035c06b19c22fc2035c169023e301a01cc0210bc603a403980df052601ac093827704fa058c04f84a90072155424e879d197a087204fc23b02cd00e607484a90aaa12741b7821d007203cc61e8b11013d058e0de8cd506a1049e074836081bf058c63f409f8736049a035c93104ee01aa039c09f06fa1ddc0d786a104fe1f22035c93104fa13f4039406981d2048c01085e3013e0a4c0098b7504ee09f40f48051021a01a4035844f06a2146428f8ca7060222ca04fc1e706b6185203ec1e715c205f406f40218852008415780e900f6048c1f1827d03d2074428081e1089e027c0864051802604345ba826b00d23072010c02108520abc2f48b6500a2059c25384a31aad01461be8aed00a1008627f82af08520a4c074807d0246106c13e81e9089e0434234822b04ea14bc299840b094e329c1aa8b4512020d940108846889f09ac68c44298526169c0f38ae102fa037c677807b03ce2b8414985a702fa037c2148cef16ea17a40b7c0f302dd10a60f3840508372f4c1b041d18a020192039c1d10aaa3354039424388ee090c1cd8d2c87e71a8432b881d185a24f206bc33316ee035a1f0c4fd00c90dbe0a18be086cb05ec47e4361852624c210dc3f3025501f627f82af00fa086c1adcbd30aa9086e13e80651202155203ec21d043601f466a814280a3) (ReplayFast.packedGroup 6 0x18c079411f929e06ba082c39b035e11ec23b894f083202e449f40f388f620f2031c75f0d321b7434b8ccd08ae202c41e844716be3554419853d107603ac05c8cbf07ce0fa44178835077e0b1c1d68d5304aa0b9420c869b0c961a5c34183ff04f20c72010c0130112008c41d401380ba008c41c883b177a11e441e83b1107e0dac419844308ea04bc34b87f5199a00841a4832d0c320a9c40d8577002500865de836b1066110c23a86990d2e333441f85a308ae0fbc1e084171aa60aac30c82670ba60cfc12a88330886169441f846b004210fc2af830b079101763af802380ba008c3f5405d80ba041413780f300461fb423d802300ba041413787ed00061f6407980eb0d321a8436e8657060e0bdc29e87db197e31441f483eb0fca1f7c1dd8c3b07361064031800c820b008c3f5802300ba03cc082836b000623a43f787ed08c20a8c2238475035a0eb43f480b90fbd041601187eb00ba008c1b586a10cae1fbc65b87ec80bb008c079810500ba1a8432b86990dba000c3ec87e3050a2d7c05a87ed0fae12243f54105804603cc082805d80ba1f8a082c0f300461a6436e80030fb21f8c3f787eb050a110c5af8461054606b43f680890fd103ce011875681170a6c1c0404d809a089202fc05f0449009622183491aa2089420b83690d320a8c36e8b5f1105008e01180250eda000c40a887f00d611ea02fc6990dba20545af887e804b008c3b6839b0006008c012829b07021db402f8033050e205443080eb017201ec44082a305721954335847701160d2444c836306e60032045c419108d017e1cd8443006f12544404023804a00dc1cd8003004a022401b808b00be012c044845f069203cc223849f01720fac424882b0832008a079c28708ea0edc35082a1053e195c02480f301ef0fac3f940f397161f1a02fc003004a022401b808b08ae117c02f834901e6111c24f80eb19a20cbc29e882b060a04cc3e940f388be0a1c1db832f0409017e044828701e6111c24f888301720a8c424805f057103ce24a84c908e9022e40b844700d101ce1cd8003088601a4143849500e6022c2ed81d3053a0dda045c44308be136c44140738886117c1a483b7082e0a8414f846f100a20ac5c5888280d30a1c22f839b092a0edc40c82a1053e08445c58808806f0224001845f0eb61dbc22380690eca02e40d18475006e1a82034cb5f0dce00de32b80490ea90096012803700d221fa01bc02501ee0a1c0398037069203cc045885f011607cc0e087fa81e7179c5dc80f310ca332442f40f381d622641b6807a806f00dc43c886101d633240f9807b1102200c15780f3032e106442380e505a6341c10780ab08660bb2079c0eb00f60914123882901c215ec59080aa80e700941c7803700e601ae350865700d6096a039c443057501ae12687d0806f000c40a402581ee0e3c143802500d601cc0798147020a169c2348037021b226416f8ad505ae0d0c241410588be11e443e40f390f6218c66483c303e6220c18a880480e70a1c07b802500d60e3c22f834900e6111c0a3847907ba11d443e830f10be1a6407980eb0dba038412a8571014616bc59084cb0a7a02ac167407380060a1c035807310f6218c66480eb03e6220c402810506fa0a1c0248133049a19440cb863b083221246288d070a7a140421981ff029220aa035c36b10be33240f9886509121fea012c00301ee110c0358073021a00945af410d800601cc082c87b07a2040612687d280e7204c17c881680d70e3c00180f7050e110c6a1845700d601cc19682bf10fa12e41e840738536110c143845f069211d41db86990d420994315865704b601cc10980d303ea2222039c53d03ee10841fb406b902601ac0f9807281ef0e3c143876b08be332458087710ede1db413784890eca11543ac40f1849207fa070c10101c1038e19082b881bf204c40c814f0421035e1cd83dc81270a7c049830e818f09540828122813f15c400d409390f221ec20e882680f3107440f407389120842035c8130fb2175440c401b84aa2c84155830b0035018e5ce81fb1955017e32a8419124d00ee1518358805f0b4466282f680430e64277802e802709540ab8240800707bc009806308ba017c0018441088e00ec58b87ed188a127c6298bcf038a212441e8419004100ee0018443088e110402f8013008605ac07185dd007603a403d81a50712026c0988073106500ee1c487e2800701e40f7805f04ae004c031845d0086000c314803b0832105c03588d712020714098809b00e620f4049883880d720cc3b2884310c60a8459c84790a7a10dc42f403b82ea11cc34c86a10c561b7432b8283107a0a3c6aa84030a7a20c45da8457052603a45c9400383de004c03c805f04ae018c22e804300760a4c074806b08e608944758419000620cc432884310c60a845d38b39098a0b02035c6970d321a8466686dd0cae0a0c41e883f1aaa0b4429e8233103500ee03c805f03de004c0318043007603a403d8237034a026c09880731066105c027400387de105c035886510c6000c26984f105520a3c0ed407980be07bc009806308ba010c3ab87dd054201e43f786290fda0a241b481ad082e1fa40e287e280f307bc00980430fba1d5c02f8063025e1fa406a82370fd9017e0f7801300c611740218079013e240404d87eb10fe1db441d8175088e)))) (q (q (ReplayFast.packedGroup 6 0x195c5d085af03f2096a09dc179055e04ea0a1c07f10c104fe14b8179055e00641a4804d08ba253403f8d0912920f544aa813b89fe075c0324137907621fc009801906920134190886100fe1db423e8854826b252c03f894e806b117401a4131864a004a077c0bb01820ee45bc82190ed503960e288330b421a5c3af80bb04620d044f6840e815719e415284270709002e26283b300160b4c072833300c202ac27c80ef1a41049e5dc83bb06ce00f42b684c30b35047e1d883a710a504660eb86e8821b15bc2cd41058dba028a079c863044a21b2078c8011aca1fe2071c84d1aca217a067c35d095d02f619b8812815f13441238b288143169c234810c80bb130c02e407d84a201f2039c19d071101a6225848e80bf0e6c259403b80020632018c5dd07f500860bf8012803f033c0f64015820604240f640138026005441d4013802a1f7400a80130042007c01f8137013a1d7a00fc01f002a20f200fc021088a0054009800300620d241c880410076177431681b101fa117c26584bf009614f412a803d0136017402f839f05aa11d448b88a312561a6431d801e80bf1e344948941122a228400f824f095901762b98118807b047403d403b80260054010803b088a20e441f84d50a2100c6010801500620ff431684cb088a1d7c419809d044a1a643208b888063117414d8021002a00c4075854d047201ec1f484cb01360b1c222875f10720e9c05e8394807712242eb81dd091900c60018021002a202c3af88331072027411284d50d3218ac0c387c8804300540098830803f0a2c09980f0802b00543f5845f002a004c3f08757074e000c3ec8285088a11d4350865705ee02d43ed87d709021fbc2448b8b0fda35943f44015804200c400f8003002a0084018881505361164222803d013a0e9c24a803b00ba194432a86410cd611d42128357099634042ec827080bb0a1c02480e306ea1f5201dc021007a0e9c0018031102a00cc00983ab007500f60018021006220543aa8051009100c60108031007a0144024875518ba1f4a01ec015004200c401e825b00a319543358234807b091412680fd00771d5423387ce80631114001875b08ce01a4409402d849a091c44f40218006004c00a8031188a203442b8763004232fc016853d05e60ca440f402184ba008201bc5d7041100c600a801310aa1d8c018802d072213a2018c3f104061fe42768190805b1d8c42c839b0929005600a807300be007e00f887e804b0a844024015806e0d2422e80eb00f6026c039844500be0f2c01280130006205401680a1002a17645dc84cb07b200ec1d38758805b16a4111840501261a8432b805c802b0abc03d8015015e026c0018033014214142ec805117722eec60d8b4508fe00b4265853d07da129412c8aed190205741318031007a31e409f869481430a1c04986990d4218ac32b8cfd05ee09943ae83d7104d024e22e8c3910f101ce009885500bf0d24012803704de004c622828708ba017c039809318ba0ba43ac40938ede20141d384ae80e7000c012803708ba017c039826f0026024c5c580a118ba08f420a40a1988a0a1c01183cf1055024e04983d518ba1daa049c87b08ce1dba039c26f0142205a02fc45d004a00dc1378013188a0a1c42b805f06462c3c1b48331076e214c20c84cb0716176c42084c503b214e202fc025006e09bc009885708ba1d8c23c885317160f4c06b40378692000c0098025006e215467a84e908ba11cc34c86a10dba195c010807300be218a039c003102a0bdc02ec2830eda200c4148cfd08ce0ea404940378026009400180370692004c274800308ba017403983a70eb601e63b2804d0edd01ce23a84150d321dbc43186dd08ce01cc1a3406390f6217c026881280bb117400984e90bae2ee4265848906f600ee1438475076e1a6413282a10c56062404e8758806f2034427884d00ba0894350865705060bdc03c87f8804b00ec0098349004a018c01b82a319fa19543358514806f2164222803680c7018c1518cfd0c9e194c32a8ccd0bee19ac1688d47095a089c2af881f108209540798c450932215a079c29b07fa15342b488530b320ec4243406390b23174233888307fa21f2012c03b0026000c1a48d5109d2018c42c8025006f0e9c01b406389d20a1c151849506d20e9c584402589d20d246a8828710b22064432809d08ce0e9c112802510fa0edc34c862d04ca17fa01dcd5100c6004c3b1877105461db401d83fd05c61dba01dc76b007630e2031c3491aa20a1c03140b984aa177425f8b5280c7004c69687710eca0a8c18f405d901a2134026885680470e3442b402188060c1c260880c8027008c3ee80130046000c0318021011602e4093811f00b902e600980210116018c011834901e602e4082845d0f2a1e34223841908e503ce1a482250116253c0d7879080c7004c01180030d321b74010808b01e6018a093c08b197e063c2ab40f3901620f41458b5f088e16bc66d883280c70d24009802101161a6436e80230006202c41e828b009a111c2d78833107614f42a080eb0172176c1f4882f187610646028ba3026604d409d402180460174010845f00c50086010801300460cb415f883a8043008c1a4845d00ba0084031c83908f220f2010c05d0046004c41d84890bae077405d823116b9004e01187dd0046000c009875f0042) (q (ReplayFast.packedGroup 6 0x1dc4012876f088e1db414b8225082e013434c8c290eb61b742b380e904ae1d7459a82730ebd0096046876c803f0e9c24040038032007c00182c2800b004c192817300c5000e001813f0009000e0988005003e009400180430062009c24f812e8063010c00c8865044a1a8432b802d0072220a012c01f004a00c424f812f0422201402687fa8063007c00280250026009e1d881a90a7a044c3fd84390425009622e8019100e219440c8443082e009c0274005804a006409b8d51003e014442c88070062111461c86a10cae011c00c8005105a1f54616883e80a3015409780511889015610887f9088a009c3fa405188a200640e384cb053608e416540318032206442c8445004e20fa012c019026e354400f84e9072a1a5c3508ccd0cae0094021812f0062011e0e68039880e20fa018c019003e13a409b8d51072a1a5c66686a10cae0094021812f005b000c00c819d1101009600c80df09d2009c0128b370fe9009e00c831b069d009600c8807107e0a1405a401f826200646a7876b0eb21dc459b86f10cd608943b2812d027e1d8a00cc02700060a440128019055e13fc0bc81d70232019428384a70296086a00cc027000605cc01680190512111c00f82110542009c001832508ba008c1db4019803e084401682a1004e000c192845d0032009401884bd038a215c6228d4d10c603cc1b483c10d2e098412f83da806312ec43f402d804e000c0b9802700060c9422e8025005a111c41d81c5029220c4419841701c900b60138003004a20ec25e883c804f00c40168013004a06cc013832508ba007c136829702760fe468484cb125a12142398699020a205a01ac2970802339a016c013004e0c9400f8211006200d400f82a1005900d600f875a805b035c40b40278976009601a80270b4e009401c8003055e3124028832508ba209c0168173018211d42228447130100d601c80030c52009c2d38025055e31240288325104e00b40b98035088a25fa016c6a10cae20e461687ce804f00b401380250072011c2d38003055e3124028832508ba05e4148817301d20304280805508ea1104496812b11ae065403240558d321a8436e865700aa0a7c61683dd0fa5015640f80d91055009e01680470b4e009401c8003055e3124028832502e611742728c39004e00d2016c039000618a402385a7004a0abc624805100060c940b984e500590146148825102fa01f40f38b1315c204f2023c03900060c9422e829102e6011c09a82fb08ea1a5c34c8641107a168441884d11aca0d045e0825f081e026c6854047807218a441d4039803e204c0098039006200940bc8297003e0c9422e803f11ce02b4073875b102e0ec41448bff099605140d3403f901a0f3440b4039804a122400f88148063007c4054025803e00940098325006200e40b9801f004a08440098325006200fc150811f07ba07cc43d403f88ba0a843b7844705120e3c1db4031803e004c01880250422175c062862901de07cc3ad403984220a843ad881705fe204a018c01f004a08443b681f310f100b60498854804f111c4c24025804a04c422e8027003e004c09a88390ebe0ec423a86970cf208441408830804f01ac41d4025803e202c0b9801280470e6c11e401f80260094223801f007e0a1402a81b3064a1174011839b08ea1a8432b82f7016a03da011c02300fe015400f803f0ec60fac3ae805105ed0096009801f00aa008c137803f050a01fc0d98325004a1174622876f008e215a00fc01300aa008c01f828503de006414b807f01ea0d2422e80c1004e111c23a86990d421b7432b85af0a7a02d468480f1014a2db4204809f003d009e011829700320d2422e807f01ea0154137803f050a21ec622876f019e06b468488050072029404f4023826e004c02a803f004e176c1a48031036602ec01188e7015a047408d8075005a01343b28821048e22ea016c76f005a22ea011c055036600c422e8285125a008c026805f08ea1a8432b80b50ff5008e02a8031125a06cc1428023004a0eda013c3490202004c026844700aa038c093845d007e0a140f7829711ce02b407380dd023a043c0318765071e06b40f98bff053e1fec26580271041040602a834901c6049c01f887b0ede3534080819681c7117401f8285029e050c02680e2828703040f7806308ba24b423a8697050a1dbc42b8863035a0d041338142829f0ee406080550bae12240e1403f82a2053c02a826f002603ac03f803f036620e201fc45f007e004c09a84750d321b7402a81ef017620e43af85db046220f4597828d0b5e14f40fd83e916c22cfa0a8c45f029e0154137801300fe20f41ea8830829f0154035814e804f339c2b880270481053e09b8349107a05360268832829304dc1a4822508ea1e441d3894280d701ac093c0c5002501ae24480bb0bae00fc3af823116f205340934055829204fc02a883b002612ec035844510a901ae09b834900d600d20a4c14900aa022c09888790732004c0d488e70a7a034c1098860829301540a48013097621e20a6c4bb0025052609b8349099e141401a86970d42195c41d8285099e0ae4133826910aa0614430414384d2103a09fc07f002504de00c801280ab004c00c834910fe0134430876d002621fc14680190692013409b813f02860a5c22380eb1a1204ec2f4803500aa1a6435083b90dba) (ReplayFast.packedGroup 6 0xcbc0118117022a040c2008895004a13142ed810c804b077c56e8018804710440c58371078e013a009c0050692006c0cf857307220afc209818b002603e4011817905de1284254848b01a20e1a011c08d077602a400fc0070031004e00283490036067c2b98312801700043c2879305d61ef2004c0010049001e00087ff10a2036c43b40058002008c00088110002002c00d800300260a340028019000e00241368ccb104a1f9c12380570086107c42e853d10ee03ac5d58433014d00260288001036600bc43b4007800216a400281ab072e007c66580310e2e21c441287e703ca091c17b84d300ae010c327865300a6217429e85430a82189c2fb817701d62db46288433108a14041d780090a26157c258822f045a001c07d83348063000400f807f11ce034c412803110b9007e000828d199621c4412801f10a1002e000801b04aa00140018013051a0fbc0268b8b0c12011c13688770f9a07ac232824d00ae0ad442e864f001605046668bef16fa0fd42af8beb16420bc2023c0050036000c0268013003201440008b8b0c120a340eb804710a21f3442e844d049a1514595404782f20a5c1558046809b000400d8255000a000c009804d0032015443887e709a601245af864710ba14f407583e9187600fa024c6e70cae000402487cc80ab00042d4839700fe239c204885d01a6078c2a2844b068a09343e6404d8002006c12a80050006004c2d48019072e0ab42b88b2107720134028c0010fce1b8c428404d800216a414b84011a1221c4428885d073a1134268846306820f04300855b0a8a2a92021c28d056a016c211818080730ca43c5402d828a141a009c013000200e4001802d005f00bc4124039800200b4001801b007202e43f385d510e100fe00087e703c22d9c3e640398002001401680030546006c14c88710c321bcc32b81a10f9900b6000801b10ea0004002848910ed00960418028800b001401280278002008e0118768804b0004408402380020242010c00105420a343dc87a50f16007e22680ae800b000400d801f0ffe000c3b48021000a0a342d080230fce05d45d288510016211431b80010ed20fac41282f7016602ac327402380021ffc3b4829700fe3424428809b080e194c3058ad68043000c002801f000217243ff88710002101c110865110a201fc3f381f10565007e0018005000217246ae885c8037000443940058002007c00d80050006243c2e4890d011218b404689050996238c04e8081111d007e00087810037000443a8001000a000c00c801b10e602240468ce48037000443b84bb011617643f3885117720274265863d0c62193443983fd10ba11245c4401980021da2002c0050027000443a4005800a00043ff40058002000c142800508ca0d4c4384005800221dc3b480290bae21ca001c8370003006c0018013005a009c000813f02e609b4287849f000a0ec40128147102d0006013813100420064622801f0002008c2828039074e035442b40398a0a0a8c3cb856701aa20aa011cc450546117408f879708ea159c34c882b103e209c36e80d88003007c01381310006004c00c845d02f20a5c0108001102e00fc06a401f804e04c40098019188a00bc011801f103d008e15180030086008c0db84ed0071010e08f84808033004c0218019009a11142748d37101901360098019011a01340218027054601441d388548033013402180270546004c00c811f00a21114274880d00e6054a028c01302621e5c2b38829033a2022026c0430b4a009c0018013052e0f7c406844506be02f2021c1ef00260a5c001835f004e0a1408f8481088a33244294027802604c40268043027e05cc013883c800303a41288b1300020de2023c0eb1a1203840238400809b004c001850f0087000c0098055009a20c41d3804300a1013608f804c80ab111441840518262117400c84750d2e33346a9404d8262117441c8831046a111434b8699199a19e41c1402d8006004c0988019005a216409f81730a1e219440c804d110500b6098845d0006004c00d8019088a0e9c23a86990d421b7432b883f005a220c05180d9099621f40eb80ff00a220641ef882d185a1f52028c0030026006417b8043105900b600c8131088a117400d83a708ea20fc3508657005a096c25c8818809f01640088098808713f401cc2ab02ae046200dc76d0006004c098801b008600e43af82a30eb61dbc0b98253088e1d742b380230f2d010e009801b033a1d6a00dc039008604c43af82a3005e013c09f8cf10eba004c14b8d09014a03d4075813f08a6000c0bc82ab01c2006c02c855f018e1e5c0e5808503ae032a027c0790261011e0e580c6808707bc0018013052e04c414c84590a1e00e43af802f008615340758d0901ea08e41f480a516da304c0cd82dd078a130c043805902b2031c08887728087004c001850f1a5a00e414280c11a8500e600c87708063091c034402588c20a8c1a74003804a000c402821100260c9402687fb0eb20064403813f0fea00c43fc400380260094001808d100500c61d38146804f05344054025804e044c0124027804a006400983250062219409f8859107e0e9c18d83dd004d00c600983250032089435086570072009e00980030a0a006426c8880804b00643b882a9000600943b2813f00321dc43af833b0ec5009600983250032))) (q (q (ReplayFast.packedGroup 5 0x182c4bc80c8801f00141a483bd000200dc30482b9065e000401480410c9e3334007801709960fdc2c68011058a25aa00bc6510c8200043f3885d108a21c4428809d01d9000e0038033000a0d2400d8019002e000c00f81210039007e000800300520ee419e8593003b000401f8810802f000400b87928033177402e401780021e943bd80370f720dfc3de4015848e010a009c00100a221d2008c309056e0044188830d1931004618c8d38801f000443b400d800204e2005c00111da1e4c48c88a5128a04cc1d1800c8013000449d80151149001e0028349003615cc0078007001200141a4800b052e33545a2802c8013000400d8007001e00141a4800b0012011c0bc8297000a0d2415781b30372005c04b8095039200d417a84e308ae00aa004c0050692006c003800b001e05e4058829708b2067c04684890a1e104c00b8b45025600f400880090026126c25581ed0b660072009c19f0325004600087930f7a1e943dc860905cd003e05d80068017041c0334007803600141a485730002002c00980050692006c00f8019072e001c0eb800f022e04540818401006a2b4c291852702c9003e2068412800f0004009800b000a0d2400d8007003e0cbc00c8397052e0ac40078117022a043c0818401025610bc04c8011112a2b7421882971a12040c0f6817b00760112007c0050692007c0c5803111ce003a00fc0050692041c05f400f803e002e0038013000a0d2400d829708d215bc005800f00460454087810311ce1004095842d0096008409481b880430ef406680010f0a1e043c980210f75003e00283490036012c007401580ee0c22007c0050692006c005856f08d2083408384130822344c204801900c2003c00383bb002a04940664015800200a41dd88e702460b6c2c981df01860adc422400b8ade11a408482f5184601b40114007803600141a485730002002c0038013000a0d2400d829702e2005408b81150206100400c839703ae13141fc8ad30a4e166a00ac001000a0d240b8800b000e05e4009829703160dc4018812b01a209dc00c839703ae24da005c007000a0d2400d8297016e11a42b78171002a008a003c0050692006c2b980050692002c084801b022e0a5c0098025005e043c081840102561104473804d12e214f4001800700021e1401c87ba801700141a4801b004a00bc00585770562006402788e7000d013e14b80e701ba00c421e82d8809b0004023c3970ed1002e000800506920a5c00d8025005e008c0c5837108b600c4473812b0216225400380010f021ef427b800a8063039c06e8098805f041c042815b00dd009600080050692006c234856f02e2) (ReplayFast.packedGroup 3 0xcb415f80090f0a1e4c3dc808f0f790026000801b000a0d24001832d057e02240fe40038002006c00380050692000c1c880088007000400180070013004c3b44003800200141a4801b000e010400180090f261e643d7800b036203f42c88121076a0042005c0010f321e94164877b077a00dc3dc87bd074213540cc8c971926323c32985b30bee05842438010801300040208003000a0d2400d8007001606c407e862d00961644090803d076a132c004801101361824478891d010222ba005c0010082000c0038033077a0034005893a801b001c00d8041000600340078001023601ec04d8071001a00dc30482b90ca6)) (q (ReplayFast.packedGroup 1 0x24001801b000e00141a4800b197e028429e8609065e1f9c4088875002a2092005c0010012204443a885d00922d7a004c001000600141a4801b0112) (ReplayFast.packedGroup 0 0x9c00088370002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25440 : (runProg 6 (evenMask 217) (s25440,get4 s25440 0) p25440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108 h115
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u51 := (R u115 Z2575 115)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s25440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5231 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1330,Z6192,Z1330,Z1330⟩,⟨Z2211,Z7544,Z2211,Z2211⟩,Z3357⟩,⟨⟨(R Z166 u12 12),(R (R (R Z5311 u15 15) u60 60) u79 79),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1497 93),Z6548,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2502 49),(R Z7722 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3712⟩,⟨⟨(R u76 Z541 76),(R Z5502 u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1825,(R Z6855 u64 64),Z1825,Z1825⟩,(R u115 Z2831 115),(R (R Z4039 u60 60) u72 72)⟩,⟨⟨Z1102,Z5812,Z1102,Z1102⟩,⟨(R u39 Z1996 39),Z7175,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z3048 u121 121),(R (R Z4821 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5251 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1359,Z6264,Z1359,Z1359⟩,⟨(R u45 Z2299 45),(R Z7587 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3500⟩,⟨⟨Z270,(R (R Z5363 u84 84) u96 96),Z270,Z270⟩,⟨(R u29 Z1555 29),Z6612,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u115 (R u113 Z2613 113) 115),(R Z7775 u64 64),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3764⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5635 u60 60),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1847,(R Z6991 u64 64),Z1847,Z1847⟩,Z2877,(R (R Z4251 u15 15) u79 79)⟩,⟨⟨Z1143,Z5890,Z1143,Z1143⟩,⟨Z2042,(R Z7271 u64 64),Z2042,Z2042⟩,(R u45 (R u29 Z3115 29) 45),(R Z4867 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5268 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1410,Z6436,Z1410,Z1410⟩,⟨Z2329,Z7606,Z2329,Z2329⟩,Z3572⟩,⟨⟨Z357,(R Z5388 u84 84),Z357,Z357⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6668,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u115 Z2660 115),(R Z7848 u64 64),(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3826⟩,⟨⟨(R (R (R Z931 u81 81) u84 84) u114 114),(R Z5716 u96 96),(R (R (R Z931 u81 81) u84 84) u114 114),(R (R (R Z931 u81 81) u84 84) u114 114)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7095 u24 24),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2953,Z4651⟩,⟨⟨Z1182,(R Z6028 u64 64),Z1182,Z1182⟩,⟨(R u45 Z2084 45),(R Z7334 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3234 u64 64),(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5295 u15 15) u60 60) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1472 29),Z6500,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),(R Z7655 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3637⟩,⟨⟨(R u76 Z489 76),(R Z5417 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6818 u24 24),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,Z2780,Z3876⟩,⟨⟨Z993,Z5770,Z993,Z993⟩,⟨Z1962,Z7120,Z1962,Z1962⟩,Z3011,(R (R (R Z4774 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z6108,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z2182,(R Z7501 u24 24),Z2182,Z2182⟩,(R Z3312 u96 96),(R (R Z5213 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5235 u15 15) u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1343,(R Z6208 u108 108),Z1343,Z1343⟩,⟨Z2234,Z7559,Z2234,Z2234⟩,Z3378⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5322 u84 84) u112 112),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1504 29),Z6564,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),(R Z7734 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3729⟩,⟨⟨(R u76 Z548 76),(R Z5567 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1829,(R Z6863 u108 108),Z1829,Z1829⟩,Z2843,(R (R Z4203 u15 15) u79 79)⟩,⟨⟨(R Z1119 u24 24),Z5816,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z2001 39),(R Z7215 u24 24),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3083,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5255 u15 15) u60 60) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1370,Z6280,Z1370,Z1370⟩,⟨(R u45 Z2312 45),Z7591,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3512⟩,⟨⟨(R u78 Z290 78),(R Z5373 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1568 29),Z6624,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u115 (R u113 Z2617 113) 115),(R Z7797 u108 108),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3774⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5653 u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1854,Z7029,Z1854,Z1854⟩,Z2881,(R Z4299 u84 84)⟩,⟨⟨Z1147,Z5980,Z1147,Z1147⟩,⟨Z2046,Z7312,Z2046,Z2046⟩,Z3158,(R (R Z4873 u60 60) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5275 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1415,(R Z6452 u24 24),Z1415,Z1415⟩,⟨(R u45 Z2334 45),Z7610,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3589⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5400 u60 60) u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1723,Z6684,Z1723,Z1723⟩,(R u49 Z2682 49),Z3843⟩,⟨⟨Z936,(R (R Z5722 u60 60) u96 96),Z936,Z936⟩,⟨Z1936,(R Z7100 u108 108),Z1936,Z1936⟩,(R Z2970 u60 60),(R Z4675 u112 112)⟩,⟨⟨Z1193,(R Z6056 u24 24),Z1193,Z1193⟩,⟨(R (R Z2133 u97 97) u121 121),Z7362,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3246,(R (R (R (R Z5197 u15 15) u79 79) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5299 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1476 29),Z6516,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2420 109),(R Z7663 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3647⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z5441,(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u115 Z1799 115),(R (R Z6828 u24 24) u64 64),(R u115 Z1799 115),(R u115 Z1799 115)⟩,(R (R Z2785 u114 114) u117 117),Z3880⟩,⟨⟨Z1003,(R Z5776 u60 60),Z1003,Z1003⟩,⟨Z1967,Z7128,Z1967,Z1967⟩,(R (R Z3020 u51 51) u60 60),(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112)⟩,⟨⟨(R u93 Z1286 93),Z6132,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),(R (R Z7511 u24 24) u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3316 u96 96) u112 112),(R (R Z5218 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5242 u15 15) u79 79) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1349,Z6224,Z1349,Z1349⟩,⟨(R Z2238 u108 108),(R Z7570 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3422⟩,⟨⟨(R u65 Z221 65),(R Z5342 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1531 93),Z6580,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),Z7742,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3739⟩,⟨⟨(R u76 Z593 76),(R Z5580 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1833,(R Z6889 u24 24),Z1833,Z1833⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4219 u15 15) u79 79)⟩,⟨⟨Z1127,(R Z5851 u60 60),Z1127,Z1127⟩,⟨(R u39 Z2034 39),Z7221,(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3093,(R (R Z4852 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5259 u15 15) u79 79) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1388,(R Z6404 u24 24),Z1388,Z1388⟩,⟨(R u109 Z2316 109),Z7597,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3533⟩,⟨⟨Z300,(R Z5378 u84 84),Z300,Z300⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6636 u108 108),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2647,Z7810,Z2647,Z2647⟩,Z3797⟩,⟨⟨Z883,(R Z5675 u112 112),Z883,Z883⟩,⟨Z1863,Z7055,Z1863,Z1863⟩,Z2885,(R Z4519 u96 96)⟩,⟨⟨(R Z1170 u24 24),Z5996,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2050,Z7324,Z2050,Z2050⟩,(R Z3182 u64 64),(R (R Z4886 u60 60) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5280 u15 15) u79 79) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u76 Z1442 76),(R (R Z6468 u24 24) u108 108),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2361 109),Z7625,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3615⟩,⟨⟨(R Z455 u77 77),(R Z5407 u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1736,(R Z6708 u64 64),Z1736,Z1736⟩,Z2748,Z3855⟩,⟨⟨(R Z960 u51 51),(R (R Z5738 u96 96) u112 112),(R Z960 u51 51),(R Z960 u51 51)⟩,⟨Z1945,Z7105,Z1945,Z1945⟩,Z2988,(R Z4707 u112 112)⟩,⟨⟨Z1198,Z6072,Z1198,Z1198⟩,⟨Z2152,(R Z7489 u24 24),Z2152,Z2152⟩,Z3260,(R (R (R (R Z5205 u15 15) u60 60) u79 79) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5303 u15 15) u79 79) u112 112),Z141,Z141⟩,⟨(R u93 Z1485 93),(R Z6529 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7672 u24 24) u64 64) u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3672⟩,⟨⟨(R u76 Z501 76),(R Z5468 u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6839,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2796,Z3885⟩,⟨⟨(R Z1011 u24 24),(R Z5797 u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1972,Z7140,Z1972,Z1972⟩,Z3032,(R (R (R Z4783 u15 15) u72 72) u79 79)⟩,⟨⟨Z1309,Z6152,Z1309,Z1309⟩,⟨Z2191,(R Z7521 u64 64),Z2191,Z2191⟩,Z3322,(R (R Z5222 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5246 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1354,(R Z6248 u24 24),Z1354,Z1354⟩,⟨Z2247,Z7578,Z2247,Z2247⟩,Z3493⟩,⟨⟨(R Z244 u77 77),(R (R Z5358 u84 84) u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1535 93),Z6596,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z7748 u108 108),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3759⟩,⟨⟨(R u76 Z599 76),(R (R Z5603 u96 96) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1837,(R (R Z6975 u24 24) u108 108),Z1837,Z1837⟩,Z2873,(R (R (R Z4235 u15 15) u79 79) u112 112)⟩,⟨⟨Z1135,(R Z5857 u60 60),Z1135,Z1135⟩,⟨(R u39 Z2038 39),(R Z7247 u64 64),(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R Z3102 u108 108),(R (R Z4863 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5264 u15 15) u79 79) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1403,Z6420,Z1403,Z1403⟩,⟨(R u109 Z2322 109),Z7601,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3543⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5383 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6652 u64 64) u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2652 u51 51) u60 60),(R (R Z7831 u64 64) u108 108),(R (R Z2652 u51 51) u60 60),(R (R Z2652 u51 51) u60 60)⟩,Z3813⟩,⟨⟨Z906,(R Z5700 u112 112),Z906,Z906⟩,⟨(R Z1868 u108 108),(R Z7083 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2892,Z4595⟩,⟨⟨Z1177,Z6012,Z1177,Z1177⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z7328,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,Z3208,(R (R Z4894 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5284 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z6484 u24 24),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7643 u24 24),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3620⟩,⟨⟨(R Z483 u12 12),(R (R Z5412 u60 60) u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6798,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2757,Z3868⟩,⟨⟨(R u115 Z981 115),Z5754,(R u115 Z981 115),(R u115 Z981 115)⟩,⟨Z1950,(R Z7110 u24 24),Z1950,Z1950⟩,(R (R Z2996 u114 114) u121 121),(R (R (R Z4770 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z6088,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2159,Z7493,Z2159,Z2159⟩,Z3292,(R (R Z5209 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5307 u15 15) u60 60) u79 79),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1490 93),Z6540,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7696 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3680⟩,⟨⟨Z512,Z5490,Z512,Z512⟩,⟨Z1821,(R Z6847 u64 64),Z1821,Z1821⟩,(R Z2809 u51 51),(R Z4015 u72 72)⟩,⟨⟨(R u93 Z1070 93),(R Z5807 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,(R Z7151 u64 64),Z1976,Z1976⟩,(R u115 Z3042 115),(R Z4804 u72 72)⟩,⟨⟨Z1323,(R Z6168 u64 64),Z1323,Z1323⟩,⟨Z2199,Z7540,Z2199,Z2199⟩,Z3339,(R (R Z5226 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5232 u15 15) u60 60) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1335,Z6196,Z1335,Z1335⟩,⟨Z2230,(R Z7545 u64 64),Z2230,Z2230⟩,Z3359⟩,⟨⟨(R Z167 u12 12),(R (R Z5312 u15 15) u79 79),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6552,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R u49 Z2505 49) u51 51),Z7725,(R (R u49 Z2505 49) u51 51),(R (R u49 Z2505 49) u51 51)⟩,Z3716⟩,⟨⟨(R u76 Z542 76),(R Z5527 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1826,(R Z6856 u108 108),Z1826,Z1826⟩,(R (R Z2837 u103 103) u117 117),(R Z4047 u72 72)⟩,⟨⟨(R Z1116 u24 24),Z5813,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1998 39),(R Z7176 u24 24),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3079,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5252 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1360,(R Z6268 u108 108),Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z7588,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3503⟩,⟨⟨(R Z272 u14 14),(R (R Z5366 u84 84) u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u29 Z1557 29),Z6616,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z7776 u108 108),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3765⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5638 u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1848,(R Z7009 u108 108),Z1848,Z1848⟩,Z2878,(R Z4277 u84 84)⟩,⟨⟨Z1144,Z5956,Z1144,Z1144⟩,⟨Z2043,(R (R Z7277 u64 64) u108 108),Z2043,Z2043⟩,(R u45 (R u29 Z3121 29) 45),(R Z4869 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5270 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1411,Z6440,Z1411,Z1411⟩,⟨(R u45 Z2330 45),Z7607,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3581⟩,⟨⟨Z360,(R Z5389 u84 84),Z360,Z360⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6672 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u115 Z2662 115),Z3827⟩,⟨⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R Z5718 u96 96),(R (R (R Z932 u81 81) u84 84) u114 114),(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R u109 Z1906 109),Z7097,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2964,(R Z4655 u112 112)⟩,⟨⟨Z1184,Z6032,Z1184,Z1184⟩,⟨(R u109 Z2110 109),(R Z7335 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3235 u64 64),(R (R (R Z5193 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5296 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1473 29),Z6504,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7656 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3641⟩,⟨⟨(R u78 Z491 78),(R Z5426 u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1765,(R Z6821 u24 24),Z1765,Z1765⟩,(R (R Z2781 u114 114) u117 117),Z3877⟩,⟨⟨Z997,(R Z5771 u60 60),Z997,Z997⟩,⟨Z1963,(R Z7121 u108 108),Z1963,Z1963⟩,Z3012,(R (R (R Z4775 u15 15) u72 72) u79 79)⟩,⟨⟨Z1254,Z6120,Z1254,Z1254⟩,⟨(R Z2183 u108 108),(R Z7503 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3313 u96 96) u112 112),(R (R Z5215 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5236 u15 15) u79 79) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1344,Z6212,Z1344,Z1344⟩,⟨Z2235,(R Z7567 u24 24),Z2235,Z2235⟩,Z3395⟩,⟨⟨Z194,(R (R Z5324 u60 60) u84 84),Z194,Z194⟩,⟨(R u29 Z1505 29),(R Z6568 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z7735,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3732⟩,⟨⟨Z554,(R Z5577 u112 112),Z554,Z554⟩,⟨Z1830,(R (R Z6868 u64 64) u108 108),Z1830,Z1830⟩,Z2846,(R (R Z4207 u15 15) u79 79)⟩,⟨⟨(R Z1121 u24 24),(R Z5840 u60 60),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2030,Z7217,Z2030,Z2030⟩,Z3085,(R (R Z4844 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5256 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1380,Z6284,Z1380,Z1380⟩,⟨(R u109 Z2313 109),Z7592,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3528⟩,⟨⟨(R u78 Z291 78),(R Z5375 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1590 93),(R Z6625 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,(R Z7800 u108 108),Z2628,Z2628⟩,Z3793⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5656 u96 96),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1856,Z7040,Z1856,Z1856⟩,Z2882,(R (R Z4303 u60 60) u84 84)⟩,⟨⟨Z1148,(R Z5984 u24 24),Z1148,Z1148⟩,⟨Z2047,(R Z7320 u24 24),Z2047,Z2047⟩,(R Z3179 u64 64),(R Z4874 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5276 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1418,(R Z6456 u24 24),Z1418,Z1418⟩,⟨(R u45 Z2335 45),(R Z7612 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3591⟩,⟨⟨(R u1 Z408 1),(R Z5401 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1733,Z6692,Z1733,Z1733⟩,Z2734,Z3845⟩,⟨⟨Z941,(R Z5723 u96 96),Z941,Z941⟩,⟨Z1937,Z7101,Z1937,Z1937⟩,(R Z2972 u60 60),(R Z4683 u60 60)⟩,⟨⟨Z1195,Z6060,Z1195,Z1195⟩,⟨Z2136,(R Z7369 u64 64),Z2136,Z2136⟩,Z3255,(R (R (R Z5198 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5300 u15 15) u60 60) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1477 29),Z6520,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R Z7666 u24 24) u64 64),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3649⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z5449 u112 112),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1800,Z6831,Z1800,Z1800⟩,(R Z2786 u114 114),Z3881⟩,⟨⟨Z1004,(R Z5779 u112 112),Z1004,Z1004⟩,⟨Z1968,Z7137,Z1968,Z1968⟩,(R (R Z3023 u51 51) u60 60),(R (R (R Z4780 u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1292 93),Z6136,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,Z7513,Z2187,Z2187⟩,Z3318,(R (R (R Z5219 u15 15) u60 60) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5243 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1350,Z6228,Z1350,Z1350⟩,⟨(R Z2239 u108 108),(R (R Z7571 u24 24) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3427⟩,⟨⟨(R u65 Z227 65),(R Z5345 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6584,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2531 49),Z7743,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3741⟩,⟨⟨(R u76 Z594 76),(R Z5593 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1834,Z6951,Z1834,Z1834⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4227 u15 15) u79 79)⟩,⟨⟨Z1132,(R Z5853 u112 112),Z1132,Z1132⟩,⟨(R u39 Z2035 39),(R Z7229 u24 24),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3096,(R (R (R Z4854 u72 72) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5261 u15 15) u79 79) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1391,Z6408,Z1391,Z1391⟩,⟨(R u109 Z2318 109),(R Z7598 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3534⟩,⟨⟨(R u39 Z310 39),(R (R Z5379 u60 60) u84 84),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6640 u108 108),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2649 u51 51) u60 60),(R Z7811 u64 64),(R (R Z2649 u51 51) u60 60),(R (R Z2649 u51 51) u60 60)⟩,Z3799⟩,⟨⟨Z894,(R Z5688 u112 112),Z894,Z894⟩,⟨(R Z1865 u108 108),(R Z7056 u24 24),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2886,(R (R Z4535 u96 96) u112 112)⟩,⟨⟨(R Z1172 u24 24),Z6000,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2068,(R Z7325 u108 108),Z2068,Z2068⟩,Z3195,(R Z4887 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5281 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1443,(R Z6472 u24 24),Z1443,Z1443⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7634 u24 24),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3617⟩,⟨⟨Z459,(R (R Z5408 u84 84) u112 112),Z459,Z459⟩,⟨Z1749,(R Z6719 u24 24),Z1749,Z1749⟩,Z2749,Z3857⟩,⟨⟨(R Z962 u51 51),(R (R (R Z5744 u60 60) u96 96) u112 112),(R Z962 u51 51),(R Z962 u51 51)⟩,⟨Z1946,(R Z7106 u64 64),Z1946,Z1946⟩,Z2991,Z4719⟩,⟨⟨Z1199,(R Z6076 u108 108),Z1199,Z1199⟩,⟨Z2156,Z7490,Z2156,Z2156⟩,Z3261,(R (R (R Z5206 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨Z147,(R (R (R (R Z5304 u15 15) u60 60) u79 79) u112 112),Z147,Z147⟩,⟨(R u93 Z1486 93),(R Z6531 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7677 u24 24) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3675⟩,⟨⟨(R u78 Z502 78),Z5474,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1818,Z6840,Z1818,Z1818⟩,(R u39 Z2797 39),Z3886⟩,⟨⟨Z1042,(R Z5799 u60 60),Z1042,Z1042⟩,⟨Z1973,Z7141,Z1973,Z1973⟩,(R u115 Z3033 115),(R (R Z4787 u72 72) u84 84)⟩,⟨⟨Z1316,Z6156,Z1316,Z1316⟩,⟨Z2194,Z7523,Z2194,Z2194⟩,Z3324,(R (R Z5223 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z5247 u15 15) u79 79) u96 96),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1356,Z6252,Z1356,Z1356⟩,⟨Z2253,Z7579,Z2253,Z2253⟩,Z3495⟩,⟨⟨Z247,(R Z5359 u84 84),Z247,Z247⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z6600 u64 64),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R Z7753 u64 64) u108 108),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3761⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5605 u60 60) u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1838,(R (R Z6981 u24 24) u64 64),Z1838,Z1838⟩,Z2874,(R (R Z4239 u15 15) u79 79)⟩,⟨⟨Z1137,(R Z5860 u60 60),Z1137,Z1137⟩,⟨(R u39 Z2039 39),Z7249,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R Z3103 u108 108),(R Z4864 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5265 u15 15) u60 60) u79 79) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1407,(R Z6424 u108 108),Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z7602,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3564⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z5385 u84 84) u112 112),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6656,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2653 u51 51) u60 60),Z7835,(R (R Z2653 u51 51) u60 60),(R (R Z2653 u51 51) u60 60)⟩,Z3814⟩,⟨⟨Z907,(R (R Z5712 u96 96) u112 112),Z907,Z907⟩,⟨(R Z1869 u108 108),Z7086,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u49 Z2895 49),(R Z4603 u112 112)⟩,⟨⟨Z1179,Z6016,Z1179,Z1179⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z7329,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z3209,(R (R Z4896 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5292 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1468 29),(R Z6488 u24 24),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R Z7652 u24 24),Z2382,Z2382⟩,Z3632⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z5413 u84 84),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R Z1760 u97 97),(R Z6805 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2774,Z3873⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5757,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1951,(R (R Z7111 u24 24) u108 108),Z1951,Z1951⟩,(R (R Z2997 u114 114) u121 121),(R (R (R Z4771 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),Z6092,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2171,(R Z7494 u108 108),Z2171,Z2171⟩,Z3295,(R (R Z5210 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5308 u15 15) u79 79),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1492 93),(R Z6541 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2492 49),(R Z7704 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3684⟩,⟨⟨Z532,(R Z5496 u60 60),Z532,Z532⟩,⟨Z1822,Z6848,Z1822,Z1822⟩,(R u115 Z2818 115),(R Z4023 u72 72)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5808 u60 60) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1983 39),(R (R Z7157 u64 64) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u115 Z3043 115),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z1327,Z6172,Z1327,Z1327⟩,⟨Z2203,Z7541,Z2203,Z2203⟩,Z3351,(R (R Z5228 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5233 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1341,Z6200,Z1341,Z1341⟩,⟨Z2231,(R (R Z7551 u64 64) u108 108),Z2231,Z2231⟩,Z3373⟩,⟨⟨(R u76 Z176 76),(R Z5317 u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1501 29),Z6556,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R Z7731 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3725⟩,⟨⟨(R u76 Z546 76),(R Z5554 u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1827,Z6857,Z1827,Z1827⟩,Z2840,(R (R Z4195 u15 15) u79 79)⟩,⟨⟨(R Z1117 u24 24),(R Z5814 u60 60),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1999 39),Z7202,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z3080,(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1368,Z6272,Z1368,Z1368⟩,⟨(R u45 Z2303 45),Z7589,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3505⟩,⟨⟨(R u78 Z281 78),(R (R (R Z5368 u84 84) u96 96) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1564 29),Z6617,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R Z7781 u64 64) u108 108),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3767⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5640 u60 60),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1850,(R Z7015 u64 64),Z1850,Z1850⟩,Z2879,(R Z4289 u84 84)⟩,⟨⟨Z1145,Z5960,Z1145,Z1145⟩,⟨Z2044,Z7285,Z2044,Z2044⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4871 u72 72) u112 112)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5272 u15 15) u79 79) u112 112),Z87,Z87⟩,⟨Z1413,Z6444,Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z7608,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3582⟩,⟨⟨Z366,(R Z5397 u84 84),Z366,Z366⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6676,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2671,Z3829⟩,⟨⟨(R (R (R Z933 u81 81) u84 84) u114 114),(R (R Z5720 u96 96) u112 112),(R (R (R Z933 u81 81) u84 84) u114 114),(R (R (R Z933 u81 81) u84 84) u114 114)⟩,⟨(R (R (R Z1920 u97 97) u103 103) u117 117),Z7098,(R (R (R Z1920 u97 97) u103 103) u117 117),(R (R (R Z1920 u97 97) u103 103) u117 117)⟩,Z2965,(R Z4663 u60 60)⟩,⟨⟨Z1186,Z6036,Z1186,Z1186⟩,⟨(R u109 Z2116 109),(R (R Z7336 u24 24) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3242,(R (R (R Z5194 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5297 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1474 29),(R Z6508 u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),(R Z7658 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3642⟩,⟨⟨(R u78 Z492 78),Z5437,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u39 Z1770 39),(R (R Z6822 u24 24) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2782 u114 114) u117 117),Z3878⟩,⟨⟨Z998,Z5772,Z998,Z998⟩,⟨Z1964,Z7124,Z1964,Z1964⟩,Z3015,(R (R (R Z4777 u15 15) u72 72) u79 79)⟩,⟨⟨(R u29 Z1255 29),(R Z6124 u24 24),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u108 108),(R Z7504 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3314 u96 96) u112 112),(R (R Z5216 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5238 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1347,Z6216,Z1347,Z1347⟩,⟨(R Z2236 u108 108),(R Z7568 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3413⟩,⟨⟨(R u1 Z195 1),(R Z5330 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1507 29),Z6572,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2527 49),(R Z7740 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3733⟩,⟨⟨(R Z564 u79 79),(R (R Z5578 u60 60) u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1831,(R Z6873 u64 64),Z1831,Z1831⟩,Z2852,(R (R (R Z4211 u15 15) u79 79) u96 96)⟩,⟨⟨Z1122,Z5842,Z1122,Z1122⟩,⟨(R u39 Z2032 39),Z7218,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3089,(R (R Z4849 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5257 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1382,Z6288,Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z7593,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3530⟩,⟨⟨(R u78 Z293 78),(R Z5376 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1592 93),(R Z6628 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2640,(R Z7801 u108 108),Z2640,Z2640⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5658 u96 96) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1857,Z7044,Z1857,Z1857⟩,Z2883,Z4443⟩,⟨⟨Z1167,Z5988,Z1167,Z1167⟩,⟨Z2048,Z7322,Z2048,Z2048⟩,(R Z3180 u64 64),(R Z4875 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5278 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1424,(R Z6460 u24 24),Z1424,Z1424⟩,⟨(R u45 Z2337 45),(R (R Z7617 u64 64) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3613⟩,⟨⟨(R u65 Z440 65),(R Z5402 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1734,Z6696,Z1734,Z1734⟩,Z2736,Z3847⟩,⟨⟨Z957,(R (R Z5735 u60 60) u96 96),Z957,Z957⟩,⟨Z1940,Z7102,Z1940,Z1940⟩,Z2984,(R Z4695 u112 112)⟩,⟨⟨Z1196,Z6064,Z1196,Z1196⟩,⟨Z2150,(R Z7370 u108 108),Z2150,Z2150⟩,Z3258,(R (R (R (R Z5203 u15 15) u79 79) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5301 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1483 29),Z6524,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2446,(R (R Z7667 u24 24) u108 108),Z2446,Z2446⟩,Z3651⟩,⟨⟨(R u76 Z499 76),(R (R Z5459 u96 96) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u115 Z1801 115),(R Z6832 u108 108),(R u115 Z1801 115),(R u115 Z1801 115)⟩,Z2787,Z3882⟩,⟨⟨Z1005,(R Z5782 u112 112),Z1005,Z1005⟩,⟨Z1969,(R Z7138 u108 108),Z1969,Z1969⟩,(R u115 Z3030 115),(R (R (R (R Z4781 u15 15) u60 60) u72 72) u79 79)⟩,⟨⟨(R (R Z1304 u81 81) u121 121),(R Z6141 u108 108),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R Z2188 u108 108),Z7514,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3319,(R (R Z5220 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5244 u15 15) u60 60) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1351,(R Z6232 u64 64),Z1351,Z1351⟩,⟨(R Z2240 u108 108),(R Z7572 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3488⟩,⟨⟨(R u65 Z232 65),(R (R Z5347 u84 84) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1533 93),Z6588,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),Z7745,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3756⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5598 u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1835,(R Z6971 u24 24),Z1835,Z1835⟩,Z2868,(R (R Z4231 u15 15) u79 79)⟩,⟨⟨Z1133,(R (R Z5854 u60 60) u112 112),Z1133,Z1133⟩,⟨(R u39 Z2036 39),(R Z7230 u24 24),(R u39 Z2036 39),(R u39 Z2036 39)⟩,(R Z3099 u108 108),(R (R Z4857 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5262 u15 15) u79 79) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1394,Z6412,Z1394,Z1394⟩,⟨(R u109 Z2319 109),Z7599,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3536⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5380 u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6644 u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2650 u51 51) u60 60),(R (R Z7822 u64 64) u108 108),(R (R Z2650 u51 51) u60 60),(R (R Z2650 u51 51) u60 60)⟩,Z3800⟩,⟨⟨Z900,(R Z5698 u112 112),Z900,Z900⟩,⟨(R Z1866 u108 108),Z7059,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2889,Z4561⟩,⟨⟨(R Z1173 u24 24),(R Z6004 u108 108),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z7326,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z3206,(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5282 u15 15) u60 60) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u76 Z1449 76),(R Z6476 u24 24),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2363 109),(R Z7637 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3618⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R (R Z5409 u60 60) u84 84) u112 112),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1753,(R Z6736 u24 24),Z1753,Z1753⟩,Z2750,Z3861⟩,⟨⟨Z979,(R (R Z5747 u60 60) u96 96),Z979,Z979⟩,⟨Z1947,(R Z7107 u24 24),Z1947,Z1947⟩,(R (R Z2993 u114 114) u121 121),(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84)⟩,⟨⟨Z1200,Z6080,Z1200,Z1200⟩,⟨Z2157,Z7491,Z2157,Z2157⟩,Z3263,(R (R (R Z5207 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨Z148,(R (R (R Z5305 u15 15) u79 79) u112 112),Z148,Z148⟩,⟨(R u93 Z1488 93),(R Z6532 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7680 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3677⟩,⟨⟨(R u78 Z503 78),Z5475,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1819,(R Z6841 u108 108),Z1819,Z1819⟩,(R u39 Z2801 39),(R (R (R Z3983 u15 15) u72 72) u79 79)⟩,⟨⟨(R u29 Z1044 29),Z5800,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,Z7143,Z1974,Z1974⟩,(R u115 Z3034 115),(R (R Z4795 u72 72) u84 84)⟩,⟨⟨Z1321,Z6160,Z1321,Z1321⟩,⟨Z2197,Z7531,Z2197,Z2197⟩,Z3328,(R (R (R Z5224 u15 15) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5248 u15 15) u79 79),Z35,Z35⟩,⟨Z1357,Z6256,Z1357,Z1357⟩,⟨(R (R Z2266 u12 12) u60 60),Z7580,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3496⟩,⟨⟨Z263,(R (R Z5360 u60 60) u84 84),Z263,Z263⟩,⟨Z1553,(R Z6604 u108 108),Z1553,Z1553⟩,⟨(R u115 (R u113 Z2605 113) 115),Z7761,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3762⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5612 u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1839,Z6984,Z1839,Z1839⟩,Z2875,(R (R (R Z4243 u15 15) u60 60) u79 79)⟩,⟨⟨Z1140,(R (R Z5863 u60 60) u112 112),Z1140,Z1140⟩,⟨(R u39 Z2040 39),(R Z7265 u108 108),(R u39 Z2040 39),(R u39 Z2040 39)⟩,(R Z3104 u108 108),(R (R Z4865 u60 60) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5266 u15 15) u79 79) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1408,Z6428,Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z7603,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3566⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z5386 u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6660,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2654 u60 60),Z7844,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3818⟩,⟨⟨Z926,(R (R Z5714 u60 60) u96 96),Z926,Z926⟩,⟨(R Z1870 u108 108),Z7087,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2946,Z4607⟩,⟨⟨Z1180,Z6020,Z1180,Z1180⟩,⟨(R (R Z2082 u72 72) u112 112),Z7330,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,Z3211,(R (R Z4897 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5293 u15 15) u79 79) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1470 29),(R (R Z6492 u24 24) u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),(R (R Z7653 u24 24) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3633⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R Z5415 u60 60) u84 84),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6806 u24 24),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z2775,Z3874⟩,⟨⟨Z991,(R Z5758 u60 60),Z991,Z991⟩,⟨Z1957,(R (R Z7117 u24 24) u64 64),Z1957,Z1957⟩,(R Z2998 u114 114),(R (R (R Z4772 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R Z1251 u72 72) u96 96),Z6096,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2179,Z7495,Z2179,Z2179⟩,Z3301,(R (R (R Z5211 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z5309 u15 15) u79 79),Z164,Z164⟩,⟨(R u93 Z1493 93),(R Z6543 u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2493 49),(R Z7711 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3688⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z5499 u112 112),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1823,(R Z6849 u108 108),Z1823,Z1823⟩,(R u115 Z2820 115),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u93 Z1082 93),(R Z5810 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1984 39),Z7165,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3044,(R Z4809 u72 72)⟩,⟨⟨Z1328,Z6184,Z1328,Z1328⟩,⟨Z2209,Z7542,Z2209,Z2209⟩,Z3352,(R (R Z5229 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5234 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1342,Z6204,Z1342,Z1342⟩,⟨Z2233,(R Z7556 u64 64),Z2233,Z2233⟩,Z3375⟩,⟨⟨(R u76 Z182 76),(R Z5318 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1502 29),Z6560,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),Z7733,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3726⟩,⟨⟨(R u76 Z547 76),Z5555,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1828,(R Z6862 u64 64),Z1828,Z1828⟩,Z2841,(R (R Z4199 u15 15) u79 79)⟩,⟨⟨(R Z1118 u24 24),(R Z5815 u60 60),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z2000 39),Z7207,(R u39 Z2000 39),(R u39 Z2000 39)⟩,Z3082,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5254 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1369,Z6276,Z1369,Z1369⟩,⟨(R u45 Z2310 45),(R Z7590 u108 108),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3506⟩,⟨⟨(R u78 Z282 78),(R (R (R Z5370 u60 60) u84 84) u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1566 29),Z6620,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7789,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3769⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5644 u60 60) u112 112),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1851,(R (R Z7021 u64 64) u108 108),Z1851,Z1851⟩,Z2880,(R Z4297 u84 84)⟩,⟨⟨Z1146,Z5964,Z1146,Z1146⟩,⟨Z2045,Z7307,Z2045,Z2045⟩,(R u109 (R u93 Z3147 93) 109),(R Z4872 u72 72)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5274 u15 15) u60 60) u79 79),Z88,Z88⟩,⟨Z1414,(R Z6448 u64 64),Z1414,Z1414⟩,⟨(R u45 Z2332 45),Z7609,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3585⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5399 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1712,Z6680,Z1712,Z1712⟩,(R (R Z2680 u84 84) u114 114),Z3830⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z5721 u96 96),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1924,Z7099,Z1924,Z1924⟩,(R Z2969 u60 60),Z4671⟩,⟨⟨Z1191,Z6052,Z1191,Z1191⟩,⟨(R u109 Z2122 109),(R Z7337 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3244,(R (R (R Z5196 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5298 u15 15) u79 79) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1475 29),Z6512,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7660 u24 24) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3644⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z5438 u112 112),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R Z1789 u51 51),(R Z6823 u24 24),(R Z1789 u51 51),(R Z1789 u51 51)⟩,(R (R Z2783 u114 114) u117 117),Z3879⟩,⟨⟨Z999,Z5773,Z999,Z999⟩,⟨Z1966,(R Z7127 u64 64),Z1966,Z1966⟩,Z3018,(R (R (R Z4778 u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1281 93),Z6128,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2185 u108 108),(R Z7506 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3315 u96 96) u112 112),(R (R (R Z5217 u15 15) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5241 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1348,Z6220,Z1348,Z1348⟩,⟨(R Z2237 u108 108),(R Z7569 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3417⟩,⟨⟨(R u1 Z200 1),(R (R Z5335 u84 84) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1509 29),(R Z6576 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),(R Z7741 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5579 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1832,Z6876,Z1832,Z1832⟩,(R (R Z2862 u24 24) u64 64),(R (R Z4215 u15 15) u79 79)⟩,⟨⟨Z1124,(R Z5843 u112 112),Z1124,Z1124⟩,⟨(R u39 Z2033 39),Z7219,(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z3091,(R (R Z4850 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1383,(R Z6292 u64 64),Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z7595,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3531⟩,⟨⟨(R Z296 u72 72),(R (R Z5377 u84 84) u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1594 93),(R Z6632 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2644,(R (R Z7802 u64 64) u108 108),Z2644,Z2644⟩,Z3795⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5669 u60 60),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1860,(R Z7052 u64 64),Z1860,Z1860⟩,Z2884,Z4487⟩,⟨⟨(R Z1169 u24 24),Z5992,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2049,Z7323,Z2049,Z2049⟩,(R Z3181 u64 64),(R (R Z4884 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5279 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z6464 u24 24),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2360 109),(R Z7622 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3614⟩,⟨⟨(R u65 Z452 65),(R (R Z5405 u60 60) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1735,(R Z6700 u64 64),Z1735,Z1735⟩,Z2742,Z3854⟩,⟨⟨(R Z959 u51 51),(R Z5736 u96 96),(R Z959 u51 51),(R Z959 u51 51)⟩,⟨Z1943,Z7103,Z1943,Z1943⟩,Z2985,(R (R Z4699 u60 60) u112 112)⟩,⟨⟨Z1197,Z6068,Z1197,Z1197⟩,⟨Z2151,Z7390,Z2151,Z2151⟩,Z3259,(R (R (R Z5204 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨Z139,(R (R Z5302 u15 15) u79 79),Z139,Z139⟩,⟨(R u93 Z1484 93),Z6528,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2456 u64 64),(R (R Z7670 u24 24) u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3656⟩,⟨⟨(R u76 Z500 76),Z5466,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u115 Z1811 115),(R Z6838 u64 64),(R u115 Z1811 115),(R u115 Z1811 115)⟩,(R u39 Z2795 39),Z3884⟩,⟨⟨Z1009,(R Z5787 u60 60),Z1009,Z1009⟩,⟨Z1971,Z7139,Z1971,Z1971⟩,Z3031,(R (R (R Z4782 u15 15) u72 72) u79 79)⟩,⟨⟨Z1307,Z6148,Z1307,Z1307⟩,⟨Z2189,(R Z7515 u108 108),Z2189,Z2189⟩,Z3320,(R (R Z5221 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5245 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1353,Z6244,Z1353,Z1353⟩,⟨Z2243,(R (R Z7577 u24 24) u64 64),Z2243,Z2243⟩,Z3489⟩,⟨⟨(R u65 Z233 65),(R Z5353 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6592,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z7747 u64 64),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3758⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5601 u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1836,(R Z6974 u24 24),Z1836,Z1836⟩,Z2869,(R (R (R Z4233 u15 15) u79 79) u112 112)⟩,⟨⟨Z1134,(R Z5856 u112 112),Z1134,Z1134⟩,⟨(R u39 Z2037 39),(R Z7232 u24 24),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R Z3101 u108 108),(R Z4859 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1400,Z6416,Z1400,Z1400⟩,⟨(R u109 Z2320 109),Z7600,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3540⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z5381 u84 84),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6648 u108 108),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2651 u51 51),(R Z7825 u108 108),(R Z2651 u51 51),(R Z2651 u51 51)⟩,Z3811⟩,⟨⟨Z904,(R (R Z5699 u60 60) u112 112),Z904,Z904⟩,⟨Z1867,Z7060,Z1867,Z1867⟩,Z2890,Z4575⟩,⟨⟨Z1175,Z6008,Z1175,Z1175⟩,⟨(R (R Z2079 u72 72) u103 103),Z7327,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z3207,(R (R Z4891 u60 60) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5283 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u76 Z1455 76),(R Z6480 u24 24),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7642 u24 24) u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3619⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z5411 u84 84) u112 112),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1756,(R Z6794 u24 24),Z1756,Z1756⟩,Z2754,Z3866⟩,⟨⟨(R u115 Z980 115),(R (R Z5750 u60 60) u96 96),(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1948,(R Z7109 u24 24),Z1948,Z1948⟩,(R (R Z2994 u114 114) u121 121),(R (R (R Z4769 u15 15) u72 72) u79 79)⟩,⟨⟨Z1231,Z6084,Z1231,Z1231⟩,⟨Z2158,Z7492,Z2158,Z2158⟩,Z3291,(R (R Z5208 u15 15) u79 79)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5306 u15 15) u79 79) u112 112),Z160,Z160⟩,⟨(R u93 Z1489 93),Z6536,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7689,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3679⟩,⟨⟨(R u78 Z504 78),(R Z5489 u112 112),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1820,Z6842,Z1820,Z1820⟩,(R u39 Z2807 39),(R Z4011 u72 72)⟩,⟨⟨(R u29 Z1051 29),(R Z5804 u60 60),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1975,(R Z7145 u108 108),Z1975,Z1975⟩,Z3035,(R (R (R Z4796 u60 60) u72 72) u84 84)⟩,⟨⟨Z1322,Z6164,Z1322,Z1322⟩,⟨Z2198,(R Z7539 u108 108),Z2198,Z2198⟩,Z3335,(R (R Z5225 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5249 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,Z6260,Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z7582,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3498⟩,⟨⟨(R Z268 u14 14),(R Z5361 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u29 Z1554 29),Z6608,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z7769 u108 108),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3763⟩,⟨⟨(R u76 Z605 76),(R Z5614 u60 60),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1845,(R Z6985 u108 108),Z1845,Z1845⟩,Z2876,(R (R Z4247 u15 15) u79 79)⟩,⟨⟨Z1142,(R Z5865 u112 112),Z1142,Z1142⟩,⟨Z2041,Z7269,Z2041,Z2041⟩,Z3105,(R Z4866 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5267 u15 15) u79 79) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1409,Z6432,Z1409,Z1409⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7605 u108 108),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3570⟩,⟨⟨Z354,(R (R Z5387 u60 60) u84 84),Z354,Z354⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6664,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u115 Z2659 115),Z7846,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3823⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z5715 u96 96),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1871,(R Z7094 u64 64),Z1871,Z1871⟩,Z2952,Z4619⟩,⟨⟨Z1181,Z6024,Z1181,Z1181⟩,⟨Z2083,(R Z7331 u64 64),Z2083,Z2083⟩,(R Z3232 u64 64),(R Z4899 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5294 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1471 29),Z6496,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7654 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3635⟩,⟨⟨(R u76 Z488 76),(R (R Z5416 u60 60) u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6817 u64 64),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z2776,Z3875⟩,⟨⟨Z992,Z5768,Z992,Z992⟩,⟨Z1961,Z7119,Z1961,Z1961⟩,Z2999,(R (R (R (R Z4773 u15 15) u72 72) u79 79) u96 96)⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z6100 u64 64),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨Z2180,(R Z7500 u64 64),Z2180,Z2180⟩,(R Z3311 u112 112),(R (R Z5212 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5310 u15 15) u60 60) u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1495 93),(R Z6544 u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2494 49),(R (R Z7717 u64 64) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3708⟩,⟨⟨(R Z536 u12 12),(R (R Z5500 u60 60) u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1824,Z6850,Z1824,Z1824⟩,Z2822,(R Z4035 u72 72)⟩,⟨⟨Z1095,(R Z5811 u60 60),Z1095,Z1095⟩,⟨(R u39 Z1987 39),Z7168,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u115 Z3045 115),(R Z4811 u72 72)⟩,⟨⟨Z1329,(R Z6188 u24 24),Z1329,Z1329⟩,⟨Z2210,Z7543,Z2210,Z2210⟩,Z3355,(R (R (R Z5230 u15 15) u79 79) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25440 ok25440)
