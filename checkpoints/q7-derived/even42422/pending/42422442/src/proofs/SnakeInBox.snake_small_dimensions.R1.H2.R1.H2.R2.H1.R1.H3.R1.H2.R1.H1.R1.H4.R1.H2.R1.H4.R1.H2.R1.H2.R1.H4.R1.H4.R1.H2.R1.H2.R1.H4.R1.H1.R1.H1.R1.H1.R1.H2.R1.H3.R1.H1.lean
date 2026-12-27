import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s35177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 57349) (lf 57349)) (node (lf 8486322024707362447522) (lf 107213927055404) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115941660810297348) (lf 17046683724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 16845668388) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 3211591) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049810471) (lf 1144031966183538774) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040845455) (lf 7822194198753371848744) (lf 16040845455) (lf 16040845455)) (node (lf 1941613) (lf 138005084799046) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3391869) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 810727105817378832) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 819750794793762862) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 91268994875406) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 14228676692) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 11543347244) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 1144031961552978006) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543862660726840) (lf 882796791798988838) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1335435) (lf 3440925) (lf 1335435) (lf 1335435)) (node (lf 10920940896786378424328) (lf 1080962874132160564) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120453701) (lf 16107110512) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1130522264866586662) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033287691) (lf 3359063) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 9297978760649094119464) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135039063399416036) (lf 675614715594063880) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 9664225296) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1080943082922934288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 7822320306140008218676) (lf 66526963769429) (lf 66526963769429)) (node (lf 134706483601589) (lf 90170020102166) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12953313425) (lf 1597560) (lf 12953313425) (lf 12953313425)) (node (lf 16980091061) (lf 131953073193006) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 1130537656016338952) (lf 14967038111) (lf 14967038111)) (node (lf 16980549853) (lf 14496235590) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962452104) (lf 1080969474624847936) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333810761) (lf 8264916051025648255006) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642343) (lf 16846094424) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5167751181) (lf 3473761) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864341) (lf 139647641436176) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 8265105207707556298792) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 74772159971336) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981059645083369476) (lf 10603749406) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 95668115193886) (lf 66524816023593) (lf 66524816023593)) (node (lf 778323) (lf 963870383869182006) (lf 778323) (lf 778323)) (node (lf 69826975260759) (lf 7969741127546529169444) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1400995) (lf 900806791725080606) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 109963377180726) (lf 12953575583) (lf 12953575583)) (node (lf 1843421) (lf 1044920335097200652) (lf 1843421) (lf 1843421)) (node (lf 17114734817) (lf 135255768875116) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1543626759) (lf 3506491) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 131954482479180) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7181279307) (lf 9371756724247253647390) (lf 7181279307) (lf 7181279307)) (node (lf 128108474212521) (lf 1130538758749208632) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961376916589078724614) (lf 3408241) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 6936804533563976614036) (lf 8855211853688846254096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 9297969755648862617644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 9076536751577721241612) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546408279781031942) (lf 12214255651) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 417835) (lf 100066832859176) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1135023662652096588) (lf 1728667) (lf 1728667)) (node (lf 1144050111280234678) (lf 9076680879959936892964) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8412526040113556504708) (lf 819747502097350696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575609) (lf 138551351017536) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 1130538756333289492) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 118753162035270) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3408145) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 1135001675037114412) (lf 1384489) (lf 1384489)) (node (lf 1026937276696404162) (lf 14228062292) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241477) (lf 1130534359360454692) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499207) (lf 3342663) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594852390) (lf 131949449314371) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130856783528078) (lf 6641611585233067819048) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722662989) (lf 138003205521488) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669491) (lf 819734302119346192) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917878962176150) (lf 819750797746552878) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2007157) (lf 675621313334919188) (lf 2007157) (lf 2007157))) (node (node (lf 156136825651212) (lf 14362894422) (lf 156136825651212) (lf 156136825651212)) (node (lf 532541) (lf 131952938975276) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 1269883) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 12348686392) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 1144013272338382900) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852103) (lf 17046683768) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927719) (lf 1130534359494672422) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3178841) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 95667175669776) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 8265042157312772997160) (lf 1728595) (lf 1728595)) (node (lf 1135037413930598572) (lf 101164197019656) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3422740499) (lf 878296495001272336) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 954842293893496848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987481672) (lf 1080962874132234292) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 134705544077493) (lf 91269531746326) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12886196368) (lf 16913031292) (lf 12886196368) (lf 12886196368)) (node (lf 4362592311) (lf 100067638165556) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 698140415009931276) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 15838576720) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 963880284506996808) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485877828) (lf 9371720695450234617886) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 16846258284) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 774698310208405636) (lf 3195235) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740181) (lf 711647914015047696) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 8855446054063609479208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194287) (lf 8560262102494514708488) (lf 16175194287) (lf 16175194287))) (node (node (lf 116558232961156) (lf 13087604776) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288719529) (lf 109961766567966) (lf 106115288719529) (lf 106115288719529)) (node (lf 12765696389844770111562) (lf 1008906380142968886) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 113039213253971786519461942) (lf 101166076067876) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 88255274378863047984037892) (lf 954849988058832926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325175) (lf 123157516910646) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 1130485979371716622) (lf 942183) (lf 942183)) (node (lf 16980517057) (lf 972878680488017976) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 4764917767) (lf 4764917767)) (node (lf 95119232770189) (lf 138551552344140) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 9298059819944828796958) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855486620552901755048) (lf 138001863278660) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87420906365067) (lf 3195253) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857884217955877012) (lf 6641611572038928285712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 900814488574951468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792662171728) (lf 127552744914956) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 100615985488007) (lf 12886237248) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 116559507521576) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1144031961552699468) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 9076770951952484466724) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 56628540203047) (lf 954855490918711336) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581241) (lf 117661166649416) (lf 1581241) (lf 1581241)) (node (lf 1990819) (lf 16845553686) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 1108004263508508752) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 95662612439086) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026937276495052932) (lf 131955757547606) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 11141079078) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111941) (lf 3457357) (lf 110512261111941) (lf 110512261111941)) (node (lf 131404458746023) (lf 1144046255204073539) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843418185) (lf 9297942731852075089960) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792429645) (lf 138005219033168) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1225023080250851340) (lf 3408255) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135802102669479) (lf 9371765723749927010320) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1144009971320061998) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727597867093) (lf 9002758786880050085908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1288081172555022350) (lf 15033983072) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8389107765) (lf 98967723868206) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 1130504670667014152) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 130854232637496) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 1080963977066709046) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964745) (lf 7379454321087469649950) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 16845832248) (lf 16040927463) (lf 16040927463))) (node (node (lf 42332338626571) (lf 3391835) (lf 42332338626571) (lf 42332338626571)) (node (lf 16308953267) (lf 109960827043856) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 9371846801737359360040) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897071) (lf 118756383326216) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 107212048007184) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 9298167898639304491024) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622493385) (lf 900819986133090358) (lf 123709622493385) (lf 123709622493385)) (node (lf 1103514964915290292) (lf 118757322850326) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15033958544) (lf 17047249022) (lf 15033958544) (lf 15033958544)) (node (lf 4228309039) (lf 116560312827956) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 1130494775330652172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 127557845188696) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 109964249989192) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 783713201681711134) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751456828358694338600) (lf 16846323828) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 94567463469188) (lf 3178857) (lf 94567463469188) (lf 94567463469188)) (node (lf 103916265447589) (lf 6715371526736136437776) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237829) (lf 9298239969427482083368) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114718439) (lf 6051207673089068548108) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 13087637548) (lf 1237015) (lf 1237015)) (node (lf 105565532897448) (lf 123155906297886) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056413) (lf 1135017065582264392) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 118758262374436) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905692598437) (lf 1080971123556745246) (lf 125905692598437) (lf 125905692598437)) (node (lf 9371810785588483047582) (lf 139650191573046) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925349) (lf 1130493676355878932) (lf 1925349) (lf 1925349)) (node (lf 139654890127552) (lf 107757508804676) (lf 139654890127552) (lf 139654890127552)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 116559172272212) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 9371909846634584522782) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 1130533261996294212) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 3277175) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772698647) (lf 7822203192758487072784) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 9371846803936382615596) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175194349) (lf 1062926485121794060) (lf 16175194349) (lf 16175194349))) (node (node (lf 819742003734659206) (lf 13422362691) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564843) (lf 11275272232) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 1144046255204073548) (lf 794717) (lf 794717)) (node (lf 66528440164409) (lf 11140726822) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 96218610196615) (lf 1135014319756378152) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 138551887888456) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 137998776188950) (lf 7315726437) (lf 7315726437)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 1135014320159031342) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736542807803314182) (lf 131956428636256) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 91269867552806) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900812293645844612) (lf 3244369) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071952929991475342) (lf 139648916504696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418129) (lf 7822230227550390878248) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127639725) (lf 1130538762775740532) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956877) (lf 3539327) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418967) (lf 900799098364952592) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 1008901982096457774) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329169461) (lf 828743700665794580) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12819095703) (lf 16107724912) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 11677564974) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 85221278613512) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050675216444) (lf 13153992772) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 1144014371850010678) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 9371702681051725103134) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 2056262) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167521805) (lf 3318163) (lf 5167521805) (lf 5167521805)) (node (lf 29140480991253) (lf 123154966773776) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 92367030419496) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143666995246) (lf 882780298453483528) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5704425491) (lf 1080971122617221136) (lf 5704425491) (lf 5704425491)) (node (lf 66524279136297) (lf 1143993478646005776) (lf 66524279136297) (lf 66524279136297)) (node (lf 123159866671304) (lf 963870381587398710) (lf 123159866671304) (lf 123159866671304)) (node (lf 66528440377399) (lf 8560262110191096102934) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 352291) (lf 878297595452440606) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 12080578612) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323098192) (lf 1130511268005314572) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9408965512754617893054) (lf 129757942218856) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3178809) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 116561319460940) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044953874296242312) (lf 9297942726354516951070) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789404841) (lf 138001057890360) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 25839664226311) (lf 3244397) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702591025317) (lf 756683910288834576) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 8264925065921484406828) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762366017710) (lf 7231862344203410636812) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447049751) (lf 13087653934) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 139648580960286) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 9372026963314640552008) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 134151425392676) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229502117) (lf 1135014319085289502) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 117660629778496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1130504671472320532) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1044942872669454404) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674252) (lf 117658683899990) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827885064449117683724) (lf 9372026940224896368670) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 118757658394694) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 3539321) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258023) (lf 9371729694952907980816) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 8855446056262632734764) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913395) (lf 738668408912248846) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851398) (lf 622659) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466523) (lf 98967589650476) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 8855446079352376918102) (lf 8389369933) (lf 8389369933)) (node (lf 66527500640313) (lf 130853024677926) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 127004935774343) (lf 864785697394393132) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 15033172044) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1107970730551590934) (lf 7852630117) (lf 7852630117)) (lf 3211529))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 963864889196724268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 117661971955796) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1130504672546062372) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152083120300038) (lf 3227975) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 61026049810447) (lf 1080987066810892384) (lf 61026049810447) (lf 61026049810447)) (node (lf 15973728458) (lf 774711502937882664) (lf 15973728458) (lf 15973728458)) (node (lf 62129722712141) (lf 135250333057094) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745353871) (lf 3416479) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 9297969740255699828752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 7822239238048180518958) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880243) (lf 101164599672846) (lf 16577880243) (lf 16577880243))) (node (node (lf 156134677839884) (lf 14362001443) (lf 156134677839884) (lf 156134677839884)) (node (lf 9224227824150015983770) (lf 116559775957036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 1080987063925211232) (lf 16980353237) (lf 16980353237)) (node (lf 13872496542763149099064) (lf 972868784883367974) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597579) (lf 3473693) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 98966986227764) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 138554572243056) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 1044926383417786406) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3408215) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 86871082516496) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632368042000) (lf 9371765736944066543656) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298240007368016167084) (lf 90169080578056) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1543675923) (lf 13087408144) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 79172890886160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 7896107282434980642868) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104664461525) (lf 7231862349700968775702) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15100797073) (lf 16912449571) (lf 15100797073) (lf 15100797073)) (node (lf 16980091053) (lf 11677925422) (lf 16980091053) (lf 16980091053)) (node (lf 2089183) (lf 1130538755527983112) (lf 2089183) (lf 2089183)) (node (lf 16980549821) (lf 15570108486) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 10000343173) (lf 3424553) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1135012670153392192) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 8855211861385427648542) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642341) (lf 15570526312) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 6641539514444890226704) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 963862687287787560) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192058031) (lf 972852292208869384) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 13087522846) (lf 117110136283283) (lf 117110136283283)) (node (lf 11511308765289750364200) (lf 98966650126366) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778315) (lf 9298122883533751631926) (lf 778315) (lf 778315)) (node (lf 69826975260727) (lf 8560036937906308562980) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1466531) (lf 900827138461597726) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 12214435894) (lf 17114341567) (lf 17114341567)) (node (lf 1843417) (lf 1130531059214909452) (lf 1843417) (lf 1843417)) (node (lf 17114734785) (lf 135255903092846) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (node (lf 11068532857727317475340) (lf 8053686339) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1925323) (lf 8264961087021922041886) (lf 1925323) (lf 1925323)) (node (lf 132506789159081) (lf 107762541969476) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961448974183116652550) (lf 3457393) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 774698308798349328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 7379517379178834346028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 101164465455116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615985488019) (lf 12215148598) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104751533025017898) (lf 105564391079976) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056395) (lf 1008923970718318668) (lf 2056395) (lf 2056395)) (node (lf 1112522164304265398) (lf 972867685371658276) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368103) (lf 864783498371137576) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 139650862661696) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 1130493676490096662) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 127550328799302) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1135014320024813612) (lf 31338833174565) (lf 31338833174565)) (node (lf 954873085387358340) (lf 138552693194836) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241445) (lf 1130537657895387172) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111943) (lf 3424585) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142328850567594852366) (lf 131954482544752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15973728398) (lf 7084333443002902364200) (lf 15973728398) (lf 15973728398)) (node (lf 68727060930637) (lf 127553751547984) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898509) (lf 3539325) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015777091735) (lf 7822239221555506102288) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 9297978763947629002798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727597867123) (lf 90169885884436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1279072875734794252) (lf 15033172003) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389140541) (lf 11543707692) (lf 8389140541) (lf 8389140541)) (node (lf 8523620447) (lf 1130494775062216712) (lf 8523620447) (lf 8523620447)) (node (lf 1007723) (lf 118759604551736) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1089541) (lf 3408159) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 900827140072210486) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874311) (lf 139654889193596) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 1130537658029604902) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3211609) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 98965710602256) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 8855337967672552390696) (lf 5839167571) (lf 5839167571)) (node (lf 1135039063399366828) (lf 107761266884616) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10134659219) (lf 878297594512916496) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9298113855443775946768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 963869284357554228) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513980628) (lf 747680006213517334) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15033680016) (lf 17046683683) (lf 15033680016) (lf 15033680016)) (node (lf 4362592303) (lf 105565196386356) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018385) (lf 1130485979237498892) (lf 53332690018385) (lf 53332690018385)) (node (lf 2089087) (lf 15972810832) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3522861) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 1080973869248479299) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 6641611579735509680158) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 15973179502) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79174300680324) (lf 3228003) (lf 79174300680324) (lf 79174300680324)) (node (lf 99517816152213) (lf 9297870661063897497616) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771155) (lf 1008898683561574440) (lf 134704738771155) (lf 134704738771155)) (node (lf 17114718443) (lf 78074720927756) (lf 17114718443) (lf 17114718443))) (node (node (lf 116560313360530) (lf 11543085091) (lf 116560313360530) (lf 116560313360530)) (node (lf 106115288703145) (lf 10603823134) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 9371954895824997842998) (lf 1827037) (lf 1827037)) (node (lf 113038991888536552793096246) (lf 107763145932836) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274414891845003001860) (lf 963877533244899358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 131953610063926) (lf 12819226783) (lf 12819226783)) (node (lf 942187) (lf 10403037198) (lf 942187) (lf 942187)) (node (lf 16980385985) (lf 1044936275599687736) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125925) (lf 139646433067075) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710733) (lf 1134993975838081054) (lf 59928551710733) (lf 59928551710733)) (node (lf 1049465172316979368) (lf 972885282054144068) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956875) (lf 3342709) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424645268) (lf 6715398548333900709904) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 8265042159511796252716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1657386792662138960) (lf 129751768203276) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118208171532423) (lf 12885450816) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 117659019165736) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1144037459110920268) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393785) (lf 9076843009546522525732) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88859811084653856798556166) (lf 1008913530189774888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 123158724870216) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 1130504671606538262) (lf 1597603) (lf 1597603)) (node (lf 3416479) (lf 1108013059601662032) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 107214061273134) (lf 57728185999399) (lf 57728185999399)) (node (lf 56630687899719) (lf 14362280022) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443547845) (lf 16845684774) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261177481) (lf 3490125) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384938639) (lf 1144046259834699888) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388905489) (lf 9371729708147047514152) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792233005) (lf 1130538760896692312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023080250851336) (lf 3441023) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802102669463) (lf 900799095412162576) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 8265096203806836424750) (lf 1777753) (lf 1777753)) (node (lf 68727597867061) (lf 118757188632596) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1288081174635470870) (lf 16107044899) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 499757) (lf 100067235512366) (lf 499757) (lf 499757)) (node (lf 8523603999) (lf 882790748243132424) (lf 8523603999) (lf 8523603999)) (node (lf 2056427) (lf 134152767569976) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 100066497855542) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 8855193846986918133790) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 13154607172) (lf 16577798375) (lf 16577798375))) (node (node (lf 3020005387) (lf 3440987) (lf 3020005387) (lf 3020005387)) (node (lf 16308920467) (lf 9664299024) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 954855485617045544) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574767) (lf 127552476479496) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 963859940119330832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 1080943083460100112) (lf 66524279136309) (lf 66524279136309)) (node (lf 123159866687700) (lf 7822320307239519846454) (lf 123159866687700) (lf 123159866687700)) (node (lf 9298262528114529304756) (lf 135249997512726) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1335331) (lf 756694358199435294) (lf 1335331) (lf 1335331)) (node (lf 4228309023) (lf 117659824472116) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 10403020812) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 130856380121176) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1144024269602144328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557845983428) (lf 8264925058224903012382) (lf 127557845983428) (lf 127557845983428)) (node (lf 108807751488355205487591464) (lf 16510050422) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 94567664820356) (lf 3211625) (lf 94567664820356) (lf 94567664820356)) (node (lf 103916265447573) (lf 7379454313390888255504) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007239381) (lf 1144006672785539112) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203773452463) (lf 6125057699778824273932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650327059) (lf 11677319203) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565532881064) (lf 131951999451166) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810587) (lf 963880279473832008) (lf 1810587) (lf 1810587)) (node (lf 135805995245751) (lf 127554355527716) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517145063557) (lf 89620801847326) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1130494775867523092) (lf 1990885) (lf 1990885)) (node (lf 139654889996480) (lf 972885277557702724) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 1135023665269669972) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 8855446048566051340318) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261412394) (lf 1130538759554515012) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10671497359) (lf 3342711) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508519) (lf 8855220860888101011472) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 1008900880974053420) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194345) (lf 6125057700878335901710) (lf 16175194345) (lf 16175194345))) (node (node (lf 963857191810515078) (lf 13423370312) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564827) (lf 138549740404776) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 1144052852273938508) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077785) (lf 118758396592166) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 127005338443943) (lf 1144006675268616232) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 139651399532616) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 137998776270870) (lf 7852597349) (lf 7852597349)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3326231) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 1144021519413788718) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 15033368672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 137999849930790) (lf 1892455) (lf 1892455))) (node (node (lf 900812294115631238) (lf 3391829) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071961176664260750) (lf 139651063988344) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192777) (lf 7379517376979811090472) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 76974940848136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956873) (lf 1335363) (lf 9731956873) (lf 9731956873)) (node (lf 105015642742935) (lf 9298059812248247402512) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 9371954891426951331886) (lf 66526963769431) (lf 66526963769431)) (node (lf 112434528969722038816768052) (lf 81369229738004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14966579351) (lf 983075) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 116559910174766) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 137997836746760) (lf 15101321375) (lf 15101321375)) (node (lf 14020088513050138345532) (lf 118760409858116) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 1144021519950659638) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745221) (lf 6420241643651337650206) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 1269840) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 3375457) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412501) (lf 131951059927056) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309182611) (lf 1134999473396219944) (lf 16309182611) (lf 16309182611)) (node (lf 16175194347) (lf 882780299124572168) (lf 16175194347) (lf 16175194347))) (node (node (lf 3556941829) (lf 1135014318145765392) (lf 3556941829) (lf 3556941829)) (node (lf 35737953542185) (lf 9372080975723843518480) (lf 35737953542185) (lf 35737953542185)) (node (lf 778333) (lf 1008906378532192310) (lf 778333) (lf 778333)) (node (lf 69827109511255) (lf 91270471270436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 417827) (lf 819744752982736926) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 138550545711156) (lf 8523341855) (lf 8523341855)) (node (lf 15101321433) (lf 85221546967052) (lf 15101321433) (lf 15101321433)) (node (lf 17114833137) (lf 130857453863016) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 1543577607) (lf 1543577607)) (node (lf 33538124849165) (lf 117658683621452) (lf 33538124849165) (lf 33538124849165)) (node (lf 127557845983368) (lf 9371729702649489375262) (lf 127557845983368) (lf 127557845983368)) (node (lf 128108608430249) (lf 138001057972280) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603766799) (lf 3244399) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025301) (lf 9371702673355143708688) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 9297942734051098345516) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 738667309400621068) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044239291965458) (lf 12080021539) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1007677) (lf 94569274638376) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 1135017065582624840) (lf 1826971) (lf 1826971)) (node (lf 135805189939383) (lf 135250937036836) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125905692565637) (lf 1144003926154002462) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028284) (lf 123158187999296) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 137998641971220) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 1098986069003206724) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709974640019669132) (lf 117660831383638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 1144001175227400222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 138003205521478) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3187075) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 6715425569931664982032) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 9371954890327439704108) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896979) (lf 7969732108252646506510) (lf 7986896979) (lf 7986896979))) (node (node (lf 7896026205551422750854) (lf 1597516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 100067101294636) (lf 2056371) (lf 2056371)) (node (lf 761933) (lf 1080981566367072342) (lf 761933) (lf 761933)) (node (lf 13872496543863466164312) (lf 134151559610406) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 100617059360903) (lf 900827139401121836) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 16107044940) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1130538756467507222) (lf 7315693637) (lf 7315693637)) (lf 3293449))))) (node (node (node (node (node (lf 90119) (lf 3211535) (lf 90119) (lf 90119)) (node (lf 8486322021408760414342) (lf 1080971124496269356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 123159530176596) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 90170355925028) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205152083120300036) (lf 3260743) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 61026049777679) (lf 1080987068958376032) (lf 61026049777679) (lf 61026049777679)) (node (lf 14899822734) (lf 9297933724652820332584) (lf 14899822734) (lf 14899822734)) (node (lf 68726792478797) (lf 138005219033158) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730988573316399126) (lf 9371756716550672252944) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 7896026214343152943150) (lf 135804250415255) (lf 135804250415255)) (node (lf 16309182643) (lf 9530114062) (lf 16309182643) (lf 16309182643))) (node (node (lf 156136825323532) (lf 14362632278) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362575925) (lf 117659287601196) (lf 4362575925) (lf 4362575925)) (node (lf 138553499295956) (lf 9372026976508780085344) (lf 138553499295956) (lf 138553499295956)) (node (lf 2056315) (lf 107764488110136) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335443) (lf 3490077) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 98964100112436) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 139654083887216) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 1130533259983028262) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 7717953587) (lf 92368640737296) (lf 7717953587) (lf 7717953587)) (node (lf 12396716465226405969936) (lf 900812289551695912) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1080994218402152620) (lf 91268592222216) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3422724115) (lf 878288798419763216) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 1143993478645645328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 900818889574252596) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104664461493) (lf 738672806958759958) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15101075615) (lf 16912769148) (lf 15101075615) (lf 15101075615)) (node (lf 1135012671898681516) (lf 138550143057966) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1826975) (lf 698139315498287116) (lf 1826975) (lf 1826975)) (node (lf 16980484317) (lf 14496235600) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 109964249628744) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 774706005379743774) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 16846225512) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337364) (lf 6715326490739862650896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 9298122875837170237480) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114734831) (lf 972852292208951304) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136283269) (lf 11275624488) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719541) (lf 100066161770526) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007711) (lf 9371909859828724056118) (lf 1007711) (lf 1007711)) (node (lf 69826975031351) (lf 9002758795676143108132) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 86866519416862) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 116560447045686) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 1130538755796418572) (lf 843877) (lf 843877)) (node (lf 17114603713) (lf 882806687403638840) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 13087211596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663115) (lf 7822320294045380313118) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461640) (lf 138001863196740) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879765196810) (lf 3482023) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9002857885867424759956) (lf 9297933711458680799248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 9297978762848117375020) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 9395896332) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118208171532435) (lf 12214362166) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 109962437656616) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1080981565829988428) (lf 1663131) (lf 1663131)) (node (lf 1144050110474928310) (lf 1044925280483328036) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 30239724216359) (lf 900812295390167080) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559225) (lf 13422395464) (lf 12953559225) (lf 12953559225)) (node (lf 1925283) (lf 1130494776001740822) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 1044953867785797702) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 1144008874291871788) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026930679425286276) (lf 139652204838996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 1130538757407031332) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454789) (lf 3457353) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971431) (lf 1135039055815114819) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783528078) (lf 783718699239850024) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727060930605) (lf 138004682096720) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505339063) (lf 8855256889685120040976) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108004270019068054) (lf 9371765740242601426990) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 66528306159669) (lf 9076536755975767752724) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1302559) (lf 15033720928) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 138550008840236) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 10402988040) (lf 6510338079) (lf 6510338079)) (node (lf 2072827) (lf 127555697705016) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3440927) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 963870386754863158) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453641) (lf 6641584558137745408030) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 1130538757541249062) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 100065222246416) (lf 16308936883) (lf 16308936883)) (node (lf 7718232147) (lf 900812292504485928) (lf 7718232147) (lf 7718232147)) (node (lf 1957999) (lf 9127378952) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 900827137522073616) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9371900831738748370960) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 9371909858729212428340) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513980596) (lf 101165136543766) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 15033958558) (lf 17046986878) (lf 15033958558) (lf 15033958558)) (node (lf 4362592287) (lf 109963242962996) (lf 4362592287) (lf 4362592287)) (node (lf 53332555800657) (lf 738667312957390860) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902529118) (lf 16375513168) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 1080973874818842696) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 6715398556030482104350) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 16846274670) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 774698310208405636) (lf 3309923) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573477) (lf 6346436645261274316816) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530389) (lf 9298167911833444024360) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773485231) (lf 6051198665889813790732) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087049461892) (lf 11544059948) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 116558836432926) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 1135012667535753280) (lf 1810643) (lf 1810643)) (node (lf 113039213253971785714155574) (lf 11006427172) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 99517413531813) (lf 1008913529518686238) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 12214796342) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 16845488142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16175079617) (lf 1062950674377605176) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 139651063988300) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 1144001175227039774) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110232232) (lf 1130522266879852612) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 87420906365063) (lf 3162487) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 7379481334988652527632) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 900814491527741484) (lf 1761367) (lf 1761367)) (node (lf 1657386792527921232) (lf 134149814779916) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118209782210711) (lf 13087801408) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 123156577386536) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 131949449314380) (lf 6510321741) (lf 6510321741)) (node (lf 66528440295513) (lf 9076897052742051069988) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88859811120682653817520134) (lf 92369916461096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 131954818023496) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1130511268676403222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 1008913530592428078) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504451858498) (lf 138552827412566) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 1130504672680280102) (lf 16443547813) (lf 16443547813))) (node (node (lf 756683911430455428) (lf 3178833) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 855780147877691534) (lf 138549404860536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192781) (lf 7379508369780556333096) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 1130533264412213352) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1225023080250834952) (lf 3473791) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 100617327796375) (lf 7822320286348798918672) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 963865985822670894) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306044981) (lf 129752305074196) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1288081174635470862) (lf 16107462768) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8389107757) (lf 105564793733166) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 1130511267736879112) (lf 15101321431) (lf 15101321431)) (node (lf 2072701) (lf 135252279214136) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 107214598504502) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852101) (lf 756691606870229022) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 16845930564) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167489035) (lf 3490139) (lf 5167489035) (lf 5167489035)) (node (lf 8929043885775664726162) (lf 116557896908816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 1008898681950797864) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324271) (lf 130851011411976) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 963877532305375248) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 9372026932528314974224) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311374647496) (lf 900819989085880374) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041811574325428) (lf 9076626829067826954262) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 303139) (lf 774708756708950046) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 123157382692916) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 16845471756) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 115457101795695841518534718) (lf 134154915053656) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 116559171977292) (lf 1417261) (lf 1417261)) (node (lf 118760746287240) (lf 8855220868584682405918) (lf 118760746287240) (lf 118760746287240)) (node (lf 108807751488355205353373736) (lf 16846340214) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 134702859493557) (lf 756683907336044560) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510599237781) (lf 9372080988917983051816) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040911023) (lf 90169349013516) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371475) (lf 11678277678) (lf 47830836371475) (lf 47830836371475)) (node (lf 516157) (lf 10604183582) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 8855446071655795523656) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 129753378816036) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229469349) (lf 107212987891742) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 12885524544) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 10403086356) (lf 1876163) (lf 1876163)) (node (lf 139654084690112) (lf 1044942872669372484) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 1080981565829988419) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 1008893186003435550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 10402529350) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 3424633) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508503) (lf 783705508053106704) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 1135001672419475500) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177961) (lf 90169483231246) (lf 16175177961) (lf 16175177961))) (node (node (lf 963870386419851410) (lf 622627) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056383) (lf 139649252048936) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 8855446078252865290324) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 127554489745446) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100616656707719) (lf 810742501865848876) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 14227767372) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1130522263792844822) (lf 7047258181) (lf 7047258181)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 954862087988478004) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736550504384708614) (lf 138553498501216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 91269867634726) (lf 7449944167) (lf 7449944167))) (node (node (lf 900812294115631236) (lf 3424597) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1071961176664227982) (lf 1144052854756982908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750363153) (lf 819747496258879528) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091565) (lf 78074452492296) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731940489) (lf 9663963152) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 9371846788543219826704) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882121) (lf 7379517383576880857140) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664576213) (lf 1098959680724058132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12819095695) (lf 1335416) (lf 12819095695) (lf 12819095695)) (node (lf 16980123837) (lf 117659421818926) (lf 16980123837) (lf 16980123837)) (node (lf 1827031) (lf 1130522262853320712) (lf 1827031) (lf 1827031)) (node (lf 114852565098911132447113276) (lf 127556503011396) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 4630683653) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 900827140743299136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 6715389548831227346974) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365787996326) (lf 2056272) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5167489029) (lf 3408225) (lf 5167489029) (lf 5167489029)) (node (lf 31339638464533) (lf 9664659472) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1144006672785178664) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 7969876220142187741192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5704425477) (lf 1144003925214478352) (lf 5704425477) (lf 5704425477)) (node (lf 66524816023605) (lf 92369580261406) (lf 66524816023605) (lf 66524816023605)) (node (lf 761931) (lf 1080963973643862070) (lf 761931) (lf 761931)) (node (lf 69827109511223) (lf 6789149506826970382372) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351843) (lf 878301993499017246) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 139650057355316) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 85221547048972) (lf 1843423) (lf 1843423)) (node (lf 17114833121) (lf 134155988795496) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 117653516156995) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296242312) (lf 7379508364282998194206) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789388489) (lf 1130522266074546232) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750411) (lf 3285391) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460757) (lf 6420241635954756255760) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206549) (lf 810742496027377708) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946281) (lf 7969732107153134878732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777044238822162438) (lf 12080930868) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516139) (lf 95668786282536) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1144024264971583560) (lf 1728715) (lf 1728715)) (node (lf 1144050111280365782) (lf 882795691616272420) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 8412490009117514285188) (lf 1144021518340046878) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028280) (lf 131954281152576) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 137998642053140) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 8560262135479863541828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 3342661) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062952877763625100) (lf 1135024764781297750) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114897932) (lf 9372080983420424912926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 127553751547974) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 810727102864588816) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 1135001672419835948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 9002749776382260445198) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 14228414548) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 105564659515436) (lf 1400987) (lf 1400987)) (node (lf 1024093) (lf 9372026971011221946454) (lf 1024093) (lf 1024093)) (node (lf 13872496543863466164280) (lf 135251071254566) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 127005875364007) (lf 94568939356204) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 983116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 1130494776941264932) (lf 7315693605) (lf 7315693605)) (lf 3326217))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 94566053601324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 131955623329876) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 137999715713060) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454791) (lf 3293511) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142112669538808283150) (lf 1144037463741677664) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15973564558) (lf 9371720700947792756776) (lf 15973564558) (lf 15973564558)) (node (lf 68726792478765) (lf 118757658394704) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 7379517363785671557136) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568621101266) (lf 8264961095818015064110) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9224480056519836713138) (lf 118756785979406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 156136825651220) (lf 14362001475) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1144037459111116896) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 12348604472) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597587) (lf 3522845) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 1135006073083625524) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 16912449656) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 1071947981182058534) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3490135) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 94567664025616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716473473078722576) (lf 7896107275837910876200) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1135039063399415980) (lf 747672309632122888) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5570207763) (lf 756694357259911184) (lf 5570207763) (lf 5570207763)) (node (lf 9076626847213796245654) (lf 8855391997673941401616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048137830297584173128) (lf 9371846808334429126708) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 139104664330421) (lf 9076536757075279380502) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15101075601) (lf 16912449603) (lf 15101075601) (lf 15101075601)) (node (lf 1564735) (lf 139649654702126) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 1130484879725854732) (lf 17114587295) (lf 17114587295)) (node (lf 16980484285) (lf 15570108496) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 13221568645) (lf 13221568645)) (node (lf 7181033515) (lf 954873083104755784) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745161) (lf 9297933719155262193694) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642281) (lf 15838961772) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740197) (lf 7822131135164449013776) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 9371909852132142661672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735727) (lf 1044909887320621064) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 98966046916740) (lf 11274838056) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107974313) (lf 105563719991326) (lf 101717107974313) (lf 101717107974313)) (node (lf 680011) (lf 8855446061760190873654) (lf 680011) (lf 680011)) (node (lf 113039213253971786519593014) (lf 9076545771971115532324) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 29140078370853) (lf 107212987531294) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 117659958689846) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 1130484879860072462) (lf 942181) (lf 942181)) (node (lf 16980517089) (lf 101160439038008) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856010252) (lf 138546787221571) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162635) (lf 900806794946347038) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080992019110461608) (lf 107762542051396) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9961448981879765196806) (lf 3539313) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 9002839869819446395028) (lf 9371720687753653223440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 9371765739143089799212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792662171752) (lf 118756651761676) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118209782145171) (lf 12885426211) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 11274911784) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 117655797940300) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372058511608756486326) (lf 8560262117887677497380) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30239724199943) (lf 107213658619944) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581245) (lf 116561655005256) (lf 1581245) (lf 1581245)) (node (lf 1990851) (lf 10403102742) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 1044953867785797712) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 900827139535339566) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 123159664394326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 11141341222) (lf 15906676933) (lf 15906676933))) (node (node (lf 110510650499205) (lf 3391821) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971407) (lf 1135039060579942512) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 783718702192640040) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722466349) (lf 138005084799056) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361882121) (lf 3383707) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107859607) (lf 9297978747454954586128) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621101206) (lf 963865983540887598) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727329415221) (lf 747678907372978196) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1288063580368977934) (lf 15033172035) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 499765) (lf 139649520484396) (lf 499765) (lf 499765)) (node (lf 8523604055) (lf 16845438984) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 129754720993336) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 963877534855512118) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745223) (lf 6715371534432717832222) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 12349300792) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 105562780467216) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 9298059825442386935848) (lf 5839151123) (lf 5839151123)) (node (lf 62129856929839) (lf 9127460872) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161191059) (lf 79169938022416) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 963849493148254224) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 1080962874669400116) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513849524) (lf 10066984982) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 123158188507280) (lf 17046683715) (lf 123158188507280) (lf 123158188507280)) (node (lf 8523358271) (lf 12080218164) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 747682759690207244) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529086) (lf 16509747280) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 109962102505544) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 7379481342685233922078) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 16375832692) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 94567664820362) (lf 3342691) (lf 94567664820362) (lf 94567664820362)) (node (lf 134702322573461) (lf 6420223621556246741008) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 9371954888128416448552) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040943791) (lf 81373255860236) (lf 16040943791) (lf 16040943791))) (node (node (lf 116560313360516) (lf 11543273516) (lf 116560313360516) (lf 116560313360516)) (node (lf 101717040857256) (lf 117658348077086) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810635) (lf 1080973869248512072) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 11006509092) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 95119098552453) (lf 1080950779504255006) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325151) (lf 138550679928886) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 1130485979774369812) (lf 1892581) (lf 1892581)) (node (lf 139654890127584) (lf 1107986671322398776) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 1080980466318344259) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 8265096195010743402526) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992018976014504) (lf 1044942876092203076) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9731956871) (lf 3252619) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508531) (lf 783705505100316688) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254355) (lf 9298059827641410191404) (lf 65426915254355) (lf 65426915254355)) (node (lf 132507192107241) (lf 135249326424076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145159) (lf 13423108168) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 131952670539816) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1135039055815114828) (lf 8389402717) (lf 8389402717)) (node (lf 66528440295481) (lf 101166210285606) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 100617059377319) (lf 1134999476013858856) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 13422755912) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 85222218055702) (lf 1876069) (lf 1876069)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3211543) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 95665565229102) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027664485213765386246) (lf 139652339056726) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 1130511269750145062) (lf 15369543845) (lf 15369543845))) (node (node (lf 900799099506311300) (lf 3211601) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176664260774) (lf 138551552344184) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395921) (lf 810740297004122152) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057873069) (lf 1130538761970434152) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724190736521) (lf 3506559) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418983) (lf 8855337954478412857360) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882133) (lf 9371909855430677545006) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305913909) (lf 134150351650836) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671546511) (lf 16107044931) (lf 10671546511) (lf 10671546511)) (node (lf 1024061) (lf 109962840309806) (lf 1024061) (lf 1024061)) (node (lf 1843423) (lf 137997836664840) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347548) (lf 13153910852) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 1135007172595253302) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 9297915704756752678942) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1269830) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020038157) (lf 3539291) (lf 3020038157) (lf 3020038157)) (node (lf 1482805) (lf 117657408552976) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 1080956277062467624) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291503) (lf 134149546344456) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3556941843) (lf 1080943082922860560) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023607) (lf 1134986279257047056) (lf 66524816023607) (lf 66524816023607)) (node (lf 123159866687688) (lf 9298059833138968330294) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 972859988790345750) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 878296495940796446) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 131953475846196) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457315920) (lf 882790748511567884) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114783983) (lf 135254426697816) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 116553870311491) (lf 24741897609229) (lf 24741897609229)) (node (lf 127556839309448) (lf 783713204634501150) (lf 127556839309448) (lf 127556839309448)) (node (lf 132506789404873) (lf 1130511270958104632) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25839664226315) (lf 3359083) (lf 25839664226315) (lf 25839664226315)) (node (lf 101716973625493) (lf 8855193839290336739344) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 7379481350381815316524) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718383) (lf 6789140486433576091660) (lf 17114718383) (lf 17114718383))) (node (node (lf 47830836371463) (lf 11677491246) (lf 47830836371463) (lf 47830836371463)) (node (lf 499763) (lf 138549069316126) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 1008916275747618888) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 130852890460196) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517413499013) (lf 1134996726899245086) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 116561118134336) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 16845537300) (lf 1876131) (lf 1876131)) (node (lf 138554573062336) (lf 972885277557784644) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 1080981571400237142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 9371954882630858309662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 16844980294) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 3449251) (lf 96217938911371) (lf 96217938911371)) (node (lf 30239992635415) (lf 9297942718657935556624) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 1144008871808434220) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124990184) (lf 6789140487533087719438) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870385950048390) (lf 1335372) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 95669054717996) (lf 1466539) (lf 1466539)) (node (lf 761941) (lf 9371954912317672259668) (lf 761941) (lf 761941)) (node (lf 66528305946681) (lf 129753513033766) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 127005875314855) (lf 819749701120606252) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 14362001484) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1130537656955863062) (lf 7047258149) (lf 7047258149)) (lf 3178761)))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 1204363) (lf 1204363)) (node (lf 10920940896786378440712) (lf 963869287243235380) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1646665) (lf 139653010145376) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 137999850012710) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 3539285) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1144052852273938499) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843385361) (lf 819747499211669544) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127590573) (lf 6124994647185017716744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724123619464) (lf 10939924496) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 954842291477512208) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 7896026217641687826484) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576181) (lf 9002983966861419020308) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140077751713934) (lf 983107) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 123156980039726) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1130531058946473992) (lf 17114587351) (lf 17114587351)) (node (lf 16980549869) (lf 655430) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 107215269232704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259970569) (lf 7379472335485979164702) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 14496784472) (lf 1908841) (lf 1908841))) (node (node (lf 42334217674757) (lf 3440993) (lf 42334217674757) (lf 42334217674757)) (node (lf 64325255864357) (lf 138548129792016) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 8265096200508301541416) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735783) (lf 8560172030501967134728) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704687637) (lf 10940039198) (lf 5704687637) (lf 5704687637)) (node (lf 66524279119913) (lf 94568603549726) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007709) (lf 8855401025763917086774) (lf 1007709) (lf 1007709)) (node (lf 66528440148023) (lf 7231871364596804927524) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1368227) (lf 864780749256523806) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 105565330604086) (lf 12953575599) (lf 12953575599)) (node (lf 15101305049) (lf 972862741059141644) (lf 15101305049) (lf 15101305049)) (node (lf 17114833089) (lf 135255500439656) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 4764803079) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 123158389325900) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663051) (lf 9297969747952281223198) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 1130537659237564472) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 25840603750407) (lf 3375473) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322458773) (lf 7822194185559232315408) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 7822230229749414133804) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946257) (lf 8560027917512914272268) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10256777044239291965446) (lf 12080144436) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1007679) (lf 98967321215016) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 1080980466318344268) (lf 2056403) (lf 2056403)) (node (lf 1144050111280365750) (lf 7969876235535350530084) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8412526037914533249156) (lf 774711505823563816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223011896) (lf 12885884992) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892515) (lf 1130537656821645332) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 9003074065242245660740) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 1144031964036055126) (lf 1433647) (lf 1433647)) (node (lf 16040681615) (lf 774711499985092648) (lf 16040681615) (lf 16040681615)) (node (lf 9224444023324234301610) (lf 138004547862598) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480967) (lf 3375485) (lf 10671480967) (lf 10671480967)) (node (lf 93694038668630720082395158) (lf 7822230214356251344912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 9372080991117006307372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 9076536752677232869390) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 14227767363) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 109962706092076) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1135024762164019286) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466033208) (lf 828753595599355942) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6715398561535624495238) (lf 94563100811308) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 16912449612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 11007123492) (lf 7852564549) (lf 7852564549)) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p35177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23428a2c6a322871784395514187d617fc25f8400a27f1ff4287c8651112106220bc3ed082d143628685550a1d44f6258850aa2771bf430985eca273130420051378c26135c858501187e6404289ac033010144ce02490e2a2630bf488c512f89ea2fa2896c62b09f6106a895c19b220144a6886805f11aa449e04087fb91721fea194c06f01310c9e193836f06514496020811721ed21660da8858a2471cac15686a6a23306dc88c51218f3e1a8288fc1b705e6084c0f690c70ca5201e4778806a23b00440068170a23700340b951198c46019c0f65117836e048c17881ed222b057441e881991ba2062175c1d3028a0b9e175836705cd23b63c4858b07761ec4397cffd032505e62ce850682eb05e400c817486770cec39747478c3e17cc37c864d11a223ec47687468e6b0eb42c6853c8e5f2ee41a08baa8d5704ac0a346a78e6a174c39745d18d56174435351138f0e15e405d90a10d260994888c90710932394424510f8916120c0558104909721cc425510d8c421942885c31f062608e2884c6fd0c261cb2186c16302620ba41a64309861a0c241c15107968e2d0c1978b44a20b0f1419051038bd200a2880c12b02e543fe2e790fd8ba21b6243fc8fb10fe10620e4c1b5006e09740e450fb8dfa43a287cc0a3020943de05180cca1eb1e3c3c687d28ecb1bf439847618ec2176c3b250f39f523eac36e8fa6a1e306fc103c63b040d43be1df90609f5b3eb47d387731f4943b648c886386c621cc431485791ee215a875c73f0e762f42874c6370f6e1d7a873c27504fa092c06550e58ebe1d7418f8508a1c7028c06550e18302032a86fc4b30e0d42660a384e491d3220447e88e89f5f3ebc7d34fbfa1323efa86ec1c1049600a286dc7b70db1430e02f90c2a1b30bcc0f650d7803617b286ac62f08330fb420c50d387da01ac20d50d185520e0a867c1bf0c7217b2866c1ed2197403c3fb50c9845218e4038820296074324581871115fd432638987171655431e80788d0a18b42bc44a50c387da1064860c07f217f21fc47d87f6a17b39443b48e54a17711142158d96a173092414a50b79cbe0af46ef50b5898e241444ec8f711393ebe7d687691f5d42ce36b8105090942c61f9844d008e103a480c44b0cc923d6318866687af0eac1eb47eb92021fac45e85b28fdb1fb447a47978ade1e5a1ffc3eb07fd42be47d887ea15b06d40e450ab80de025a3cbc7870f2d1bfe3c886fea1530fac2fa843707fd1bfe37f856690b30af42fb803b039520ee2fa843b0ca10d0e1a1883b11f62162853c24901520412069c12b0291033e067800f01a514f629e85b29fcf0eac7f350a58e461c742f650a38f121cec3d650a1872a1a4c3cd48a58b6a14f61ed847d91862314437447988f214f423e482d89fe2294416414f8b66130c0c3414b829600440a7409d837a011430a82d9045e077a04dc09d001a026a84fc05108151f763fc87db80161f743ed509d8b6a1ecc84dcffb11753efe7d88f8d0ee23efa84cd0991f161dbc7db50998ef21db47ca5097879a1ee284ac609081119a630582270cd1424e0df830f04560812409c5f703911f963f28812a123043c02f8f9ea11f0c7c83e508d85620e0a7f5c2a906453f9e1c583da9f9f3f9c7e48fcb0eda3f3a7f3d08d1fce1dc47f5508d8ef21dbc7f4508b825605da3dcc78f0f7142261f981bd00a600a2843c60f082142161248272a10720cc46950818c2e014c206487b917221ea83fc19702e2007c082483391fa20ca83ec6fd0ec541ee15b834c907304b41c147e98fd220e2056c181015922b646e88aca0cf073c0144829a0ce20a283cc6ad05351fd641487f5117616d283bc6110d4941d63c782070c7218ec3dc50738c760812838c1bf040d41be0988170a0db04ac0b8506b8dae41a6081829aa0cf243c45d5065839e09ca831c10320c3092414d505fa0aa16d2400c8ef1001204646e881091b323bc46c505d8dfa1caa82dc8fd10ed416645d88a1921e228282bc81f1179415680288bc914f231445348a58fda2292829c87b117220da429c39b207d208642988f71041414643b88fd11a5413e3238fbaa09b1c4c1c88798a097237c374504984920a5a337c6330cc919b633685cf0cdd411e3f88908921b02bc340903e91c718dc3af48df921a243c46f47ef8fde238a811c393204541167fd88fea0770e3c81d5043896a00a2820c1c103860e0a81fc24904f140f632386eaa02b1e1c80a503b8f0e15f43898798a0730ea480b503790d2207e481881ea06b406c1eb5033839a40c61cf8272a05f0fd41fb8566a05b145c25584c8a05712ac27f5029858e407a813c1350e121392812c68d04c9408e2be868d0f354086154901f84920e7c1c1501d8afa061a80dd00510d1406639f901785460c0a80ac57d0f31404e3038664a023184c207500f91f620ea806cff307b9402e48c887187ae1fce3f98870909f2394427484d921e2132804c12b0051401e25884e4a00b240c4805003875a0f6c0ca900190ce3ffe48788289ffb245c417c8c5105d3fee487890c9ff302bc13c4ff7873e09d27fac3db1fe724344878866904b0eac404c38907b602dc43781890fe31fc441243df816e0624088881f120620221eec3df06aa0f727f8c5710712061a2dcc58d075a064a2dbc5b90a7616da7f7c67f06fa159a7f6c4630905) (ReplayFast.packedGroup 6 0x3d8c1968239090e3d3489d831f040e1b5c3b0513b9eca2fa289cd101034614da7b1d15f1ec544be2aa855d090944b62158f529ec73d3c7b18f5d225318242064f678dde19927b2d1291ea13d8e7b28f6308563d9a894c4f31eb5447e44491cb03d5444e7a982131e75439631c82029ebb3d747b184211ebd3d7621a84291eb943362a590cc918b199429a8537118a181c2bf84e8902320440054f65888210a47b250cd8a9e1212851c06b22cd0c36095830c829f15c40a750a187e6465a83fc63b21c941d603b91dca09b188c88f5039886644a2812c21121990f7e1c983de908301ac42050238c6e46127f7c62722c9243e218912e920701ac8c94901872a444a3a3c7690e8d23ee039907e91ef06fc83a48f18f263fba477c3952049239603b91c691bb10bc8db462d85e618b21a1c05d0685235e1f9913a919f01ac8bd481387da44b219dc3d3067506d60da8812919b1e1c85048cb8b1e428a462c60912011e763c3879c839706d40e543fd87d60ff2461c32f2071106e1f6841a83d706dc0f547af8f121eba3dac7890f691ec63c487b08f5b1e243d648b98f0e408a45bc78720991e663c38798883b0fb420e479b8f0e1e6a3d9c7890f6521ce21d9138904f21cc413480d90e6203242fc8c510bd224e46288c290cb231444947e790ca1f9a3fec8650ff91f8e45c87e2910f22e4443489191ca2242446c8e511192116472884490172394405488b91ee222a421c8f710852176481885c8fc3240c3f0488f9206223a339c90f0ce52186487886090ab243c42a48b591ba23c244cc8ef11311f6647d87d88ce7235c33945cd919e1732459c8cd0b9922c646585cc8a9322dc2a448af91661522430c8af0a91217e45a854890bb22c42a4436390c20d8a428c85f06c51f8642e8362854f2144153400b8fc2002a3efc7df00151f663ec800a8fc71f8c00547e78fce002a8a2c79f0c1a45128b5c06f2311437e035916a863b10c418e50c9837e43222fec79121bd07262fe81c8a1ab01ac86a48598432216284fc3f3213d421e1f99086a12b0fcc84a46698c6a19a2099c17f02651c1e3c8870684a707041294203837e080a100c1bf040107860de81e083bf06f40ef41dd837a07720ffc1bf03fd102e1f9840a88230fcc208467f8f2619fa15ac1c30569067e0be819e8f531e343d45015872e4052206c3f3081910261f98408a0e701dc83950978b46425a849c077212542061f9908090830fb4317916b1082219444490d50a3a10728f0c06500d63bca8efc37706e20c8a8eec1bf03fe05b4082514d8052177410144158c420fb48a68414a3b712c42834803900621d213ec60d224109de13b836904f947662a78488a3af027c0715139807a44e28eac04708a5474e3079182a0430f1481051d18236121a8e3c12b238d473e15b814ca39b01c41148310a397219442051c98f6e1d828bac21322e9471e18f817690371be427d82fd103546f631b91bca18f431c32751c58c6e1edc8c2450f8c42143a88cc6750bd923ce1099118903705743a588f3103541ce0df831f20e5451e8a3864ea387157428851c184fe038a188c1bf0621226e481889aa2730fac2fa9138a37f40dc1ea51b187da46c28c2d1510eb910061f5840083db06dc0f65175836e188c8c25165836e45d41429164a27f188489f51bd8f6e1d728ddc10900fd081e03b81bf063e081a8dcc621083146de2f98773221946d60178080a36703ec01451b189ea106a8d7c0a70acd46b62e18532a35718848a443118c760c428d4d0512219425e36b9096899b13342b3511780ce445a8cbc051081918b6108805d0c5a1dac8cb509d8b1642728d3c51f1811122e1de832486870b043b58342890f121c2ab848a8687084417983430105200e47d880291b723bc46d511580be048c17e84fb222a45aa8d2c043013123ae420871b10ca23aa8d1c19702e5216e487885b06c5468637e875ca32713d48c9519f8c0a467633a86ef0d49466e2e28418a3270fb4108862f23260bc48b551998086025a8cbc0830df21d2c4798840a32b136c29c44eb80860252273c4e70a9a13aa8c7c09f231d1a560358694881f0fcc207518fa31e45828c9d1570835464620c918f81c646364038882a1b318cc33348fd8aba155c283487790ee23f403590d8a31708248c4c041023a02528c3c041023a025a8b7c44f22dd205647d8814a30b0bc40f6518387e6013420642c985a60b241c14695a2c2455c041c1b7010519c63388694a3031824333517f824605728bec5dd0bbe00a28bdc3ed05fa44b48b59157a2ae221a8bcc59d0acd45de31386b8a2eb189c20c51738092032a287c50f10810c7602f9160862f0c5c18e8382a2e3171486148f390ca23ca464c8fd11921732102c1bf040945be304866aa1b3220486a4085836e0174041c62d21b10006041800101090c461888204a2db0fac01984008e9b450c350474984a20e0a2e4c74d0b921d228b5c1b70c5e07b2849c635212545a631590c2a19b06dc17890cd0105459e1f681b70c5e07b420d82ed09da1d8a8b2c88722ae07aa8b1c04901a545861f6862b09e6106a8afc5c30a6d4466178877505820d0c88c515d847a2d928adc00d0032456626c8148a2af22e441f515590fe21d28a9c6370f6e43a48a8c5e10db1453e2f88650a29b451c328514b8ca2452620c9147a15e)) (q (ReplayFast.packedGroup 6 0x282293cf4d00ca3d3c0b080710332107c22980472276041c7a98f511dee188420c8885215e22b44688efd1eaa183c20884bd012a08242e288dd0942453c2798526a2773d4c7a6819908a601940b08071083e188420c8883100e3d4424386392336024c08e820304fe44ec071519b82c23d3c7a680650332107c3108419215e23440238071012a3bdc10485c511ba453c2798ab69eaf1b847ab517b85520b828bbc63b040545d615885fca2cb1bc4243514b9e463b6403091d69fdf09442f640e78aaa157424440e581ce00140724f6d8eee1dc47b686070df71bcc33345cb9ea63d2c7a486210ede1dd420c914f215e47a22e4c55b0aca12122d6c4df0821028631085f52295000e2d585ad00ca18ac8b084f31102220c442905b100e236c45a80e701c61d2c2e480030142172c2e386fb07760ffc42e8495122245dc3d943e58b4a067a16ac2d507ca0d4a790c67d014a094a77bc7790eda3d248e68f5a82c3058477a44a39842146c60841619e763d3c77b8fef1e9a3d3c0cc841f1dee4594790816108a23d4427a844f1e964354440905b22f6128c8ba8ed4894700e423784a30a420ff28bdcf4d1e9e066420f8ef722ca3c840b084511ea213d46095175823a2ada0b0cf4f1dee05847f7c107232601048c48017019505860cc841f1e9a3d3c86a888923963d4c0328ef722ca3c848ba8f4902c23d442268655023a170c77fc3e9036105860cc841f1e9a3d3c7a98ef722ca3c84289845302c21db43b98f5b23da3d620b0c04709ea107c86a8065215e234444288ad1032220c403862f1dfa3fbc7aa860f1dfe45ec0c680e701c207940048160a2f722248e5917522f63d2277fceff0a4d45ee1f488aaa2cb435444081b700ca0fb4037916b232645ec76a818d013e44040b98f0b02424592862c18d115716a40d648a98c62181437786668ca7194c25244a3a1aa43142514529807a130429488ab1152416c857919b0801448626083fca1b3181c86c4f4787920e0a7a2c5a903553d0603780949e7b207c7f84eff897a104277ec5f10dc6193277dc06722e90b6e16d84e09df3218440e4ef78332107c104808b22421144227865b046a46b477b8f3d1e821ddc3b88f4523da3d1a77bd1e71dee3bec77c87770ee23bf477f86fd23c21d8a8f3cf511e9a3d2434a877723cd46b679d8f4d1ea23d2c7a48695232e16ec7ad8f2105da05dc3b1812b0dfa3c2c27384c1181144867a98199235a44828f6d1e5090d46b6104841f1dea3fbe79d80611e9a233c7f785bb1eb63d5c17691c8a2433bd40cc91211e4246b479d51eb8a362ada8f4c8d1215146b620f91e9011608248f582ed21163d347a88f0b21aa11344408f4b20b617d401e8401097a46b28f5c41f0b763d328f4c2090eda1dcc8f3cf5b00c63d347ac8fef23ca3d5a8a7c6e11eae3d6c8f28f58a243082420f8ef51e76018c3118f4d21aa3fbc8578f5711a21714328914f0db617bc2f98f551eb219d4890514788321b848a351e58dfa46f2401c0e310060ff2792cf251e463b44032809f08de3d767ae80e28cab3d4c7a586551da93bce0a1813297d317cc3ba8650894f00e4253419983323bcc5f451e38bfe10025f4cf4d1e422fa427a915f1ea1478617685baa3bb16941e3819e8fbf1f7c0715129808e44a28e3c6c9090d3bce8af8ef2a36f0aa41714ef39de63d3a8cbc2f10b7546163798664a2ab18cc8d05113a2263d223efc8070fbd195601c84a70c424552329c89910f1171632a85c50ca544b676884f51db9413604f87daa023137c8084f278ede4132779cf4d08523d4276dc5a7033d38167028e070acd231617882f31e4d06667a7806f0332004401580470082231476d8173031a3bcc04d81071e9a3bd4769c06522f63b4c8398635040609fc0738805100e416c44184190b8a18ac7b08ee11e7f11bc1ff4ed380ca3b4c79f912d013e03847aec805100e416c4418f43a3360ffa779c8c5045a0664046820900de00440bb82ed1db601040238f4f1e9a16ec7799193225a2c4a76dc199008e3d3c8af8f5c918b3bd476d809b020e01bc0cc801102e606347a780470082231401584871e8618e4101827f1e9a01947a980e70c42201c44184189e873d34032917b1da63cfc7a1809f094e200c070517b80ca45ec86a4edb9dea3d3c0378199008e01040088173031a23140468edb230a464e0858ed4a30b23140328f530c4210648bdc883100e038489dc09f1da944b6769846f1e7d3b6e76d810b15613d8e82890a8833301bc04c8f63033208d47a44f63833201bc04b8099023a3d8c89682291e9144b61048f4d1e7644b42dd8f0b05da422a89cc51b17d144b68f083ed1dea3cec76a81b721aa16ec04f803511120bb43f3812102ed3d8e7b18f4ea257119424450a98bea193a7b1d12d1e9923167a984371e9516ee86a8535a2ae437a253c46f21510666037809900de3d8c89d822d012e066489c8107090e18c489790cd04123d3c7a6853723c216a42dd81a3090a05d40b983f508c60bb40128535118a1b6c32f84a7081a17b444a84e9201e42bc37e90df083218ac7a34199a25e43348bd812b220244ac0be8199090a034c35583f50ac6119401485d72082428416e84e0a2f744bc8668f5117d22fbc28b8be709ca138c303840ca23f447c86a513ba2be44ea8b3c60f0819459601a87daa277) (q (ReplayFast.packedGroup 6 0x16dc088880d901a231a2abc55d0aae142a937c19504cf20a42d9426384ce0d64131526d9ff63ffc1dd924f032a1ab406a848ca38716748e1848c91db12c42ce852d02f2142439b815111d949ae1c980b7031149a61e083cf0fa93b1e7ec8ec7084e3f8a933c1ef053149960778486a4c7448c17041e18c2a078214ec6d705330a741b88298a4c303d4364829a919b15b48f488cca4bf07bc193525d8e6e0c8a92dcff30f61080631d8200a4b315bc45b5257848a240292ac4b90265494e03a81fea4a31acc927c3bb0b261eca926c6470f05490623280aca3eb04d48fa418b8726062c38c8827121649028a8c5db22a1492e2bc879aa1db1e2439e82a321da1ec2924c30f00ee41b283cc0d520f1491e35987aea48b213414551918b164642921c24504c9490634985790f3948fe2bc88cca47b07c4014523b8d9203d424452398956145c27f52378d021ea291ac46501d602b2919c79f04ed22ce0fd91048fc71f8c45946978d361a5c2f652078b1e481a918c3af0f61478648591b0a0970e4438c879891c3412c374854323c22382914c0c7245148b612480f50dae48b2917c249245b0f3414d522b8d661eca914c0c50051489e0e68236a44b117c43052238c8e3e32910d0350f31487e39b8151064d48760fa8320a437164c8c95219a0361e6a432c86508e9485e3238780a42b078c180521384021b4424352118c720802907cffb0f654836157920b896a04ca904c20d1ee9227e413889e91f31fcc47c52078e761ec2902c273240718440ef52018c8e1bb28ffc3970afa1a043cd51fd839a47e48fdc79f04e947e60e682e2a3ef12c428451f58e120b928f9c1e5060147c619c8f8ca3df04d417351ed80ea00a28f4c909112616ba8f3c73d0605478e07a90eea097412c3d951e1911e11ea627c3b90776313a8ebc51b0b6d473e1dd87b11ffa06526bdc73d0e8a35ea8e0c911200a22da8ddc37704e946d62ba87110f3146c63889014a35b41143cc51a98952217244ec89d098d132e2658566a3371d143d85193876a464639e87b0a31f0a8c42d4477a31e11da0c5c38d0ae6030409f818aa31f224441148a7914e245a432c86512114636483889108f5462e1fc8474a30b09cc12686a0a2f31384795c05122cd3a9e306872d0bc21a82750c1510e6e0c9274fc1ef0529019e795806700d601a474f40679e563a9c0338ea09e57016c02e805f1e5542fe02e84310c5e020485f841aa29f182c02281dc8df7181c37d5053807e18048299140a1431824850514b80e64022266c0750999451e2fb80310ff21fdc419900f036a072c2e3838d048a2142000c00101012146311805d0b8e07b415183b10516213c42846fb8c621bea872c49921c944ee26291e2833301d40cc512d8c461de441d51218096077283dd07b0395439643b83fe9ecb185c7b245cb8c06172a865c7010569432610190210409424603b830f0409420e026840aa023185c02984109edb094c1c1467d8cfa094a7b5c03101013da601680592375000684880009ecb014c2074ed38092458c35584bd056e3b4c2004f638c3a451a7b0c603215a095487b487f90fe20c27afc05120213d7608c90f69eb70b5c0ef4601857e18027abc60307fd180630081ca9e7f180c79f4f4b8c4e00b408790c29e870aa48374f2585520c92791c07f219607aa786c62700be00b408784191dfb42fc03e47ff8fb21ffc0614ef7807a0af40e54ef5807e10940e5908322193b8602280989dbf0e7c81f4edd80e2026276cc60b03b93b5e25891789da300fc3018ed1057a3b4e43e87e903953b4626084009d9b01147a04dad8082025a46ec631230922b602282769107185c0ef48078c2e0772401c0450129195608b80948b9700fc20081cb097a473a2e3c623042a07aa294c05d042a46d2293c03d224113562fa91a9094d133614984178c7241c20ccc29321c905867b184a681cb135426640e3856e052a004c0692361000e77a816100e23d3c293822d2312464c0b08527045a01c48c48635040609fc0cc844f08a2107c7a78f4d00ca000c07280091dba027c23780391eb90026038822d0c6a080c13f918901ca019410282ed0a5244b4768841711062214403881901c600240ae452980ca027c01c80e31e4a201c27a8883082d039603285c72296463420b40039e9a01947a781610a4e08b403891890c6a0814176820304fe06642278451083e424c839848700063b747b4809f0c564642001c0650b96000c880818d01ca3b4c403803911064584770400380ca19546d68ed71d9a3b847b680030a511956032809f0072038c40188070982220c8b08f0c8b97019476c918f1ec1171e7af84f51e45149e0b080710332107c7a78f4d00ca149c11491cd2312171c7b58edf0c56042c04f84191106201c071827f2192121a2e3c52702c201c411491891e9e464c7a78f4d00ca066420f852702c201c411491890b8e113432a45c79e9e019420f86210832220c4038071045246248e685cb00ca188420c90af11a2221445a8883100e01c47a88ef71eca3d6c76a864d013e171c071874b04fe0bb40ff45cb9eae3b54864809f2381149e7a68f4f02c201c40cc841f0a4e11342e58f529007027c2378802912b00e42378894912f16cc42e88bc912b129444b889520b642bc7a145cb80ca22b42e5918b0ca922b67a586552316) (ReplayFast.packedGroup 6 0x1fa43008e2f0b7601fc02e805b100116ee0878e3a898b390c6c6843f1bfe131441b80e381c6072a262c87b1e7d103e7278dff1c660dac2a983790ac2010c6ea84e905d213141618c9919be023405b8afe84b737fc7198e4f06d6154c1bc8561043636340218dd509d20ba426282c3176100de01b8e3e84af05fc0a4416182fe06042f39102806f030c7218d891b6600141be817f06d6060471d85bb005206f40df85d70bca09cc6ff8e0f006e17dc311820f02c2103c442864f11a6234446a8833201e1fec85681cb04b6095c49390b11b1a38dc7a58f6910a1249e26c84d71baa0b0c7274885885638da207c0050186390c0c0817f0b7600a42eb85e506d60df40de8273037e383c3118dff041e05841bc86db0d461e7c7278885083e191420784d91baa0ba41618a22910b38ec72186e1037a37fc0df8e0f041e36cc01b8d89110a363411d810f00ba249c03f811f01aa451a442ce43037a37fc0df8e0f041e05f422689e50472170c1f481ac82c338ec6d98e33086e058436d86a48b7738ec0618e431b6600141be836b07e617542f18e331c6e129c21b846f0c42416c52288d308ae16ec36d86a50d4209cc3cf8e4f110a08241178be91c5d22164f3864714c916ee253905b11a621e444c862108de10dc8548209012a041c25240c39b6600140bf81810c0a030c2938f6700520fcc7198e371c7611bc2108a4514b238fc2288d8d021e017c498811f01aa16ec33188848b7736cc1f98e3308de178c302837d06d61a941398e3f02fa271c1f98e331c6e10842e1866714be0824113858d0ae249bc70783b30b7529661f98e330bc618142a985610a261bd4350879f1c9e138425f8a589ecf0dac1be81bd04e6179400286050dea1a9279fcf3f1c7505ee0df8e0f00d618bc0de8dff02fe05f480790af0012458420d8de71ca613b40bd831305da38bc10590de8a4f05fc0c0917c8187030c10480050a4e33763028afd8dea199a4fec605110b225436d86668a4f15942ad82358c62120a0e4c5d90d51030e002860506fa0dac0e486ef0cea030c6c6804504e61a92061c1c9000a181433a86ef046a030c03c8e3f1c6636cc2a985611c7611bc4fe86a51baa015427181cf098232ca0e4c2351c7e030c719802b1b6607246c6843d1c7611bc4fe8dd5110a149a4fec43d0056013c6ff8f3f110b21f43fe80009003379c9248e0e8393030c71982351c7e010c6ea84c10ac2154c27180451b6638ec23781c9196508d60618e33005636cc1be8373046a186c3188635052e38dc4008d8d008a010c2288e3b08de10840e48ca49003221494b4235818638cc0028db306fa0dac11a8043009e3634139919f1002392a1fec41f1c6e3d2c71d4235818638cc01580050c0a36cc6ea82350dde19d466e841f08a238dc71d8d8d00aa017c087846f0d4a01fc0eb81cf0ff2325c82d813f07f908d60618e331b66392c11a80451b1a200671d84391e9638da11ac0c3000a181402a84510cca1bd400241c99bfe37541be836b06e60de40c0817d011a08b411a82971c5e0b8408282bd1b96042c57e40c3800a18146d9837d06d6014c023805104e637fc6c68dd50186200422589fd039133763028f6693fb37546c6817d0c3618d43198e0f1c6e394c02e91151bce20d4276911d05da437c41f8887083922160c0817d020e04240828dca906b05fc0be81729003011c6c6802b1c7e20d440086350c66383c71b8e5309e642fa41ac0471b1a181420f8e3b1c6e3c348ce8e4a900318140e4c6f50cc9030e1048217041a38bc7078311212618d41028e531bce0bb402d80c31c7e13dc8bf8819110a0c7471b40c3889619aa002c37d06d609e44fe8e471b664a7c7198053008e37fc6c692a5000a082410d820d1c86383c304844b0c6a19aa002c36b06fa09e44fe8e471b664a7c71992a500a637fc12e80471b1a00ac0e48835106e20043fd8cdd1c8638ec238810f088a030c002807e99bb014c028844b1b66391c6ff825d1baa0dac1be827906f238ec84a847109ae393c17482c319b94a960238d8d1c7e4a942218e3aa54b011c6c68e3f00a637fc12e802b0ab6158495382090436085c1068e431c5e383c18890931ca6142c9528de6a54f4a9c0e4529f9b66391c4fe85fb08e64a7c12e8dff008a363401592af07fe21f43fe92aca55f10e471d52ad816e01f4955c05f1c6d4a7e6d98e4706d60df413c929ea55302e467452a7906e1fec00052a589ee2e12951c30f22394a862c6926ea53f11cc5c0529d8c6a080a94ac4451ccd27f61b5837d04f2391c6d992951bfe09744fe84711c754a566d98e4706d60df413c817f030206f4844929d005238cc10484730bf600e471b8a01016e24c494f8a4507fe024c43e8d8d0ffa4a5294fc425084e390c1198d8ca53b05fc0c081dd037a1754014529b875a0f624fec17f030227f450080289b7b36f4238846d1b6d36f66de84731ccd4a66049823aa52f109c861529580be01fa949c0c103114a4628f852116314a3e1fb8508a51b040c8e3528b87520bfc944c3d910ae21aa33dc7930cf6159a943c1c1037e0a52942c16502d600a2941c58b0f1215c442e52818a1a14442588538a4ff12c429684e2a4fb093c14d527b8e3e1c942f652798b16464484d85b2a4ef15c49355191876a464293ac57124d6415c2d952738ae249ac82b85b4a4e3)))) (q (q (ReplayFast.packedGroup 6 0xa4c87c48359ca618ac0bf817d1c1e233c6f3883509da106c0b8888905da472c86f45ff9ca617fc0868dcb00ea01cc70788cf1bcd17fe8b48e5287fb015c16d844b1c6600cc71d8e471c6e08ac02f86050ffa0df41b580010b7636cc00e801b00fe0ff423787f90fee392c82d900f0cea18c48cf83ff0bda27f413985ff0462089c7278e2f1c1e1bf40418e5285b738ec7238e370456015c3fe8e3f098a00042dd8db3005a3d2c16d8e4b1ca636963188afd8aca156c57e810109091316723817b1c6e08ac02f87fd03020c7406890e104aa09c40838dff00fe1fe44199171215908ae2168e3a82f70034000804d1c664abc71b800d000201246ea804b1bfe0134719802b1c8e015c3fe805f098a38bc1158e0f02f618c46d2827f1b5108ae31a822b19b913162629127106d36a6317911e9b4b004c00a86050cea1bbc2f68db70d4113163018ef684b704fc555405780f2391c02b84c5083e474c12d84c500ae391c20f91d31cde10e474544c5898a390a43fc1bd009600a2262c4c500ad21ce8a48be8898b1ff472381811c6e017c3108873063a01fc3fc87fb20b620cc46a887f01a2013402484c51c663754327840122761b6c25e91451c9d21fe3fe8e4704aa09c40da8dfe863b060418e487380be060408388730056032a439c1070302032c08386210ffa012c6ff80cf04aa21fc0da431d80560c72207ce37037e01d4861817f030200ac019802907e638ca18ec0311bfe09c406840578ffa00042e4807500ae103c18e8daf1c32389c7a58e1c863b103c7218df90c4616ec3fe90c31c6d015e72185c9081e00040398057001a16ec3fe8dc1107e1fec443807f063a00b40178dbb1b5236944398621001236fa6e0c7fd081e16ec6e086211bf2430a6e0c7fd0b92103c6e08e47000201cc03a8e191bde44c47418e238c6e2bf26e0c00100ea015c13f8dc11cfa386477e85c69b83000402b85bb1e7e3704711802d0c5e3c8a79fc00100ae3bf42e38e0e9dfb000402b85bb107e1fec03f8df9805a36ca6dbcafd06f215843cf87069b3317d41ff4afd8cea1edc37886d894cb417c3cd47fd9c8e1ff45328d8c8ffb2bf4104840f1c6e390c955821b0c4237fc20c8c7f111216ec6d987fd005a01f26c9ce43043a38ba6c4c07509092bf62b2855b046a2bf263fc04b18fd2bf6302820915f9337e7078dff041a363264cc759065531fe308827103b92bfe08b800094cb2994566c00d00820002532ca590412025408e800094b315942ad89e780da12124f2c37d06d6060406580cf009609d23b2c765016e31fa493c593032919363269051094d240e2be83970f3522160ac87451bf121f680083d8881f103c721487382fe456242cc42d1e9520464088140907705f40d548138862240a400c4f5217d16ee0008db30b76372c0858e3a8b7701b42dd8d8c8fd305fc0c083f3008e00a23b2cad501822b32300c593239d0c7601680331b6d0b6e02f90c10639096e12d843f2529096e6cc84371b2505ee2b2855b0905030e02886aa80b7017c20d403782fe013c0a440058cea433a000c0051b66030c721803700b638bc3bc817b1b1a00b410e844700021fe43fd905b1066235412d83f31c6638dc310883a84b71de412d8e330bea4504896883b01c6393c707861b0c3a394c30686fd037e4464725425b82fe0604844825b1bfe00a42fb81bf0ca2188c707417b8186390c01b805b1c5e1de430082db037a06fc6ff8e0f0bee0864311865111a205ec71b42db8186390c01b805b1c5e180416d851302fe060401483f308a60fcc71980c31c8600dc3008db31c7611bc52242db808e01140218e331bfe375410c8ed080b700dc0bf817d00b605cc0b883130ac2144c2ad850680b700dc0bf818100b60b6c1f98765005206fc70742db8a2605fc2a98561030238cc16d8dd509c613044c0897d00510b6e0bf85530ac2052416d81468ecb030c72181e3006e016c3008db306fa05fc1b5818107e6422401482731bfe083c4b7894d128a02dc11d8093123d18062208e3a80b700dc0618db300b638da071c61f0eda194202dc02b1bce144c721855b0ac2188421784f5001201a428488811112416c3fe805b1b1a01f405c8bf680b7011c0218e3310e6375201bc0c31c8636cc0be803700b638dc31080e31b1a011c0228e331bfe109410c820f1c5e383c71d91cd094e4a8c72988751bce42bc03484fb0835038e104821d086608547178e0f0622394c02f802b02fa16ec9518de71dfa204a02dc0c31c8600dc02d80e31b1a103e2228e3a81c7011c71984371c75016e01b8db300b6011c7198e3b08de2d9c0488be480b7030c7218037098a016c0158e3f1b6600146c692ab0c02103c0718e2e8c0316ec03f44c58bea17dc71980531bfd038e3fc883320b600ac2628e530c021d9471980e3009e375489d8e4f0dfa0b6439840e3805637fc07180548ecb00ac02980511bfe37540e582b705861d9472746019066416c01584bd080238cc0298dff124e072a262c7fb11aa1fe482d802b0c3e193c32886db0ed2393c26284bd09ae100471944c58f3e0df41b591450d4e075c139440f8ff220cc82d825b1c66129c71d425b80a601446ff88591ba9016e01b802b0186390c6d9800506fa0dac0be85ef0c1e18443068e3304e637fc727825b081e363402a843f098a12f4200887d0ffa) (ReplayFast.packedGroup 6 0x407480a9171826a45c2977c04305c149162d383cf24894bb6155812b05c14bae1c58798a5d31d643dc5295a52a306a834c6c920d131be6208de718dd44160fe9104a46f154c91b8056a5cf1ebc3b786eaa48f1cf4923428185021eba13dc39f04f60b82972c1cd04ed4b8e24c8d62a5c31ea493d825184a2467296fd14f0a1119fe23186cb0cfd0a1e7ff80db050e15140ca52dda52e189a96dc7a1205e49ea96cc3cd0da60a5c31d90c0a49302bc0c44d7599f2379c6ba5245a492491486052d78f3e0b9a96ac3890c4d4b4e35692d18e6e4302967c0d5090d36fe1b783771b7d4b363978e0e9d43383c7508192a597071417352c98386466a83cd24f20f2249a963c4731f894b160578834a3471b5c8d152c38f2609341c142879ffe2134143885aa263164c89842f985f20a22960c6ad0ded4afe346824504c14af61cf838305c2075c86e524b81fe492a95dc1cd04710d862be879a86030a8442d428186c20a0418051b3876e0652080c10123654ae60bf82ab203d03f62be83972562061a07bc0fd01ed4ade3ac8324a56b3c0c9298f6ea567036c1db9050a427494c90952b1a08e4052957c84910454ab60eb90e2a5573fb424380f904a54a9e03b8202904b15f441252a58e560b92951cc1b066e2f2294fc377052d4a5e81b83daa52b0d045b65293873e0ddc1658272a49703e40145249840e23dc03a861ea48b133447b8077033d48ae0f28f6ea3f3090c1c151f586ee0da41be8feea3db303c0ac8b50a39f0ddc1b482e281ef03dc01451cd91ca0b928e5c2ad0e0d2a1617182e5009e0772541ca83150a17b28d1c3cd20c54676231867ea3370aac014517f873e407c820917d855a17b217bd24510390a1e14382f7031d1ff61ca857d0ffa3d828b8c70905d11d463ab8750a2d3093c014515983e203f414c514f8aba120a8a3c29722820a6a8a2c24f053d3fbe8208fef0705450603a8204a27740dc1ee5139839a08ea899c2ad070544c606d81948c33100c3948618a25b09ec17451298706410412685eca24f0fd424150c3873e430a88fc07711ed446681790dca22b0134208510380da187a872c07103fd40a6124839f00ae40a413950d786c20a22863c0a904a5430e13a82c7858e0e0a860c5a7079e1ee285fc6d30bd91d463a885eca1471ab4375509d89661382849c0bb0221422e1d49034a0bf405409a870909cd41462c8819492030e2c91f890112160d74825c7f307b540e61e38382a057073456682e0a04b05642c881929ed30e7c0e68acd05d13d9e345924a9ec707541204f618afa49aa7abc8b90afa411c935427b86ee09ea7a5c67907053cfe35d86c10bd93c8e0e682409e1b16742444efd873e076477bc24904e91af635e86c30bd93bd624f90e4912b108444a4edb8f1242722ffc4250bfd3a7e2158f629d17180c77a44d588561352050c42501413a0e02e90249cfb0ee49154aff8b122bfa0f5c5f303d539e6109912c9ceb0e7c8fc4529888e14a2737c42d1e1939ae03991a28f17149489c46738f1619ca153c1bb054d399e1c98e2e9c1f164c7074def876a37ba440c3971101398e01f8f569c9f15d48254e4b807a44ea6e5c5a51b95149e3098526900f014c4034e438466453a71fc44f225138de1dd8fff1ff6164c70781930e6e05442854e338ada12542da4e2f8af64a4a713c57b07b240dc9494e1da102474c1394e1992161fcc7f34e0f87761ec26ffc3970afa207c802818723ea40526fcc1ef220937be2c7919a9bcf15dc9354dd58b263ffc7fd819305ea1ec2313c57b0c4d372e1e58103033d37062c585b29b7f0aac52c4dbb81e6121a6dbc5890ae216ca6d9c16d23b920b6416819285f33fec3d782f910b5204604f8035102136be2c687890b6a427445d86ad1ffe43bc06a81949b5316cc6d2d09b0f612bfe28a902a95fb0f1474f4acd86ee0d9c0e6827494b30a5c14d80a323d927f61cf91bb05c522261c591b4910315f40c4487f8932044241ac1890ffb209c485879a8e9b01d4878462b8fea0652313c0b90311187e1e78eda8623088c18845ff806617d4310808120721fe43fb905b215e100428b805a8b97046489945c780ba171a2d6d05b1066172a293c0510b591316319866a883301bc845440f82fe060443f43fd8c1a1d320f5c61f0ed21942045d0c703d5015e02b8d8d011617240368afe863b0c7473c8e75086a398a18ec31d1cd610a4733431d88461084743408b959a022c16dd0e10001022e16d8acd0ffa022c55290e10b750b6e5668a59012d08ae01f86032159058600e90d680af015c3fe8e471c6e08ac71d82db02c2392c26280011b4a17fa0bdc1190909058672382db02c238ec0bd8e370456017c3fe81810c4e3d2c86184191b66041c086888123a603246e588331c6609c47b08dfe85b700b418e8db282c338ec0bd8e370456015c3fe82db089638cc01981610c6617fc29341618aca156c315816109062bf4723416180ae0b6c31583fd089638cc019817b1c6e08ac02f87fd0aca156c0b0883500fe1fdc80790af2146383c24287fd1c6e08ac41a88891c96189c2074889830205f41498119020920d671d8e3700be15942ad817d020e04346e590f9090609fc1498da91c1d18ae2b2855b09061ff471b805f04560b6c71d8057089638cc01985ff106a394c31583fd218605f4083810d1b96)) (q (ReplayFast.packedGroup 6 0x1efc6f3881d1ff63ffc68c8c531a36164c1dd819302a2383c39b873d1a0e0aa42454c41939a310466c87c919f24cbc3df8cfa8fbb1fc448b40818fba0202904d2b11ec145ce957825ea2c7079419c92b4a23308647ba479d904e1e72878c3b7077231da861c5630156118c7b64fc38b4e40ba781c6311e053cee02490e6905b1cfc25585911059238624c83b90d66238275ac6cb2675364e6c98f5324123aca6c9d223042a086c79d419b833605a40b191189a7701b40388294950f16948174a8386ee0b3413a4a15a52a2f6a4e6d2f31b260e7c0838eb5069607344e683bf049247f48198275055a1a7c3cf82e70b9645cc14d8295004600124e6c39f1b263ad41a581cd0f921e3408390c30f7e34ec1548e7505c247f4393871f0e4a1e843cf837d0382093413b9163263e0c940fb85ed15061d7450a8a87205e0ee42d0930b139934ee6c9839f1d6a0d2c08390c30f7e07343e4878d107641047e1869f0d321e7c73a91cf05ce0ab4819804922e6005c01185ed26463c0487893271a0e352c6a38d3b0d6612647d54fc39b261e341cf81071d6a430c1a5883b20821efc0e687c9159a27f413b82e125861c9c38f87250092052401380190bda4c8c78090f10c6a4c9c6838d4b1a8e35243598f911f861dbc7dd532798322e7c60f8c1b0e7a1acc7e15323847208dc32d8096a1870f040d545538f1a0e7c86182750aa60b643d452478762491a75ac3e91d694bf67a092fd0129488e751820f1d4947c62089011009a09ca75acd930f1a041c75a883b204247c45b64303860605446e551f19b260e7c75a83bf0f7e1f24124878d020e4c8c0e182ad23e2471491182930c72081400e807726b2067c002854b264e09d2911c39f077e1e3495c824921de451c2ee9222a64f0ab41cf81d9059a00143d451f184920a5408191f0a44703dc0eb827304ea172c96b51f184924124993932b23e24c246c392231b094d061cf81d726414cae1cf88f51152076413a5327a64e4c2463a833918c54c9e6c383391a954c8e124839f020e0e0c977c0570b76279634089e49d6b364c3df8eb4a09f005401381489d6b3ad45b65023803205227bcd32b17913ad66c9839f238a05f41e087c9264e0aa49618b9f1d6a4c8c7808c1b183e3064359904e9e0318e436c4eb5a64e2e7c154810706464c7c0cb816d25de3c048118eb51ede0a147c84eb5a0463ad460f8c190d663de2993cb9f17924c9c9a0533b8da249ea991c63526754c5631a8666a61b005c0ff53058b260eec1548323263e4b3639b815125994b6605c8184a33b0e5c31351418d5a493a864c3972039364e6c99322a12318d41204d939b260f048e250698d2e3b2e8ce85ec8e5f0eec2c9872f249d364e6c99322853f040c14f4d93a38a3b2c982906906960d140838d930c724c326c9c17d049242448a08205228e067c00e93592192156433a90c29b1b364c6c651f198e6318c63a864723e14b1636b90970c76451a834d0692389432698a90cea0d330749628ecb260a41a40be82490f1e4b6481090c9228201dc30f4ec1884a3b02982d30523894d660068017073e07649aa530987764c2299fc06d267d4c7e1548320a60b3b2c124931e9d974c147658bdaa20701bc88152f1872e4bc29abc49908f53b2e1f48eca906b0e5c2be88348f3b242c3ce5355819609ca9a9c04101294d4692583e4a38b041c0d54ecb983a4b1408391c503553a7674e8ecb021e3c128ecc54b23b14cee99d8666a6931bcc243533b873e4cea994c82b03254af66c78e31043a391274dce9d1d36042c75751c5a38a4c9c1549329238a0e7c99382a902fa01dc0cb819b02c6080c2ed85dd0b9e18e49a492bd070643740eb8145269f1cac17153498ac612328e2cc1d238a4b160e6839f072e4b1473a82e10e1204d480a904720394b162be839706ee2b34819868125894bee32c85eca38b2e7c0839349183a4d3c0d54eb59d6a4714108821325f63ad61088e9d050a3ad29a7c2a9064205f40b1816d02d20e7c15492c30646306c4c8898d181e37fc488932d183e1e3c3a88383257a076486e82e30092183413b534d8cce3c0e31987b89e033c0474e82111e054d2e85390f904f14d265cf8bc926822db29a3c1e506723dba9a2c59d09054d0e40f8880a68307949958f6ea67f0e7c2759189012a075c170837704e54b7e2ce92dea67b16843b0533b83b2181c17153398c7601d41015337826a0b8299ac6330ebd47861cb901d104e4782999c00f0209127e24f86450dd54cc62c883bb1bde0564397532f876e4c2a996c3b9240d4cae19c8c1aa5df0e7c03792ef01294ca6192863b040601d41f252ef83ae4bba993c1ff24a601dc1f2532580de05da991d30517b54c860208272a63f040c14a47b58e6e1ed298ec073214d4c261248295209203543569309124d4c6e0ec89fca63301bc036819ea62f01c41025069849241a43e753158f2245fa7fecffd1cf94c4e7738eb102123c1a988c24104724c3e03890f0882f01c420b530d820643ba769c03f1da54c2e359913126133ff4927521d82d24872983c73d0f5d3bd6301803f1de94c161e992f2a097412c48553038b1e39f2980c24920d14bfe1e5901e9dfb1a6c77e5069879641a297ec06d07c94bee3798eb2a5f315e4238879aa38701dc8e152f7801a07fa97ad12f0a114bce08381b0a5e3) (q (ReplayFast.packedGroup 6 0x1b3485f448d9ff648c212cc38704c9060e33b848c816f4bcc1f482590f7e02da080c00d029102de0c18259139a040405b428787420a1c3d4467d81a6239a080c2a9020e06ac45983a1077e20ec29f878d208219f446581011bf207bc0cb816d02c63bfc19148cb8742005493d87a185ca013c171467d855207f498f8323032e18dc14c410187420aa44738101050e314a080c2a907421e34393871f0e4a413c06991051fdd02de05b8259020e20ec8a28183077e27340d587a119e60ddc15682ab0cfa1e941d0878d2082040c2d28295053640bc00281d50c0a033c17382410086040233ec107019e19f460c8b8711963baa679c7a104b2060c1df83a1139a0b94171804f243a314e8b480d31b951e8612c8183077e1e7c3d08c5306ee0e843c690410b4a40bc8fc4c5384b21e84392871f07421e340c190410206169481791ef1fdd232e3478bf8816f041c0d589cd04b2314c0c183bf0742232c0838b87016e3b8c67980491ae9487629f82e303aa1a928fcc3a10f521c9438f85bb052e07cc9704dd5876a375440e51ef8b761d228b9c5930776064a8b4c3a10e4e160c3d449278776249a8a2c7c904b144ce32b8456a243239c02282e08a47306c602852317d53de69518bda86274304189861e9dff3bfc2f485df0eb93bfe77f875d0bce45a474e4eff8bba18dc8a280289dab3a742f64d878e1247ba6a4c60b0c0e0b9a68cc59d25e9096612c92f2999b040c6664ccf8d5a035414c4ccd8d920a6212cc3e904b122ce0b488b2998318343514cbfa0161eca146c7b7051932d60e081bf052d31ce2318ed698df167c3dc4c539ef22db2620cf8f1e920974771421b84363aa2473c2e11a960772080c101052a490491e474983e60a6212cd2f304b2307229fc7930e9109668e2817d04b20aa40c183bf073214fc47387cf0f1e1edc1c1828d851a0c8a473cc41238a05f412c82a903060efc1cc89cd18de314a425c84b11cd314e17282e3009e041c05b8d1906fe36d487b829a8a7f060c3648c4104b214fc1048183077e0e648e282a9139a314c38482e505c62a140de804f0baa31ca629cc531881096612c8c1c8b771b3c36a85ec84b309642dd8c4098c704ac17245bb9eae306212ccc1d03061b2462091c50b7631bc1cc87c303060efc4e681072412318c12c8e9b21ed318e10487c302fa361a2ddcc4103060efc4e6810718c632fc05b87fd1dc61a4c7bc8cb484b316ec38483950f0e060c05b8f610ffa3b8c6da87f10d0234641508377055a1bdc14b8659044e1d7c76a8eef04b21dac6a48362997f3a6c6794c738206372c93e89eb82d2058c01448cb86ee1b0e0818dcb040a01dc14a453f8732060c1df87c30552041c41d81ab199a0b94171804f037a482489086ad0d86232c29f81ef1bf20c8c0cb816d01a62bf43ae837f0bce3bfa465c2a9199e27ac6658cbf1bfe050c48880f7119631cc6605121855244844f58cbf028603dc14c927d03f600a2666c709199a07bc6fc9121064605b48f251219bf2065c9334eff877e0e6482082e50706050c8b442fb876a164c70782fb0325361e1df8399250e0a6c14c927d06ee0dfc8e782e5009e2db48ac81f303aa26440148fef025604bc0cf933d0e0d35266c383b51a9132fe65f871119953a763c891329d37012402582e6999b48246664205840a0a6a679d0f70192005c127927d040b0a5431c82048cfb02dc05c8cf2815302a433e41099d363a74084810d1dc9060e0838eff030543c61e7816d256d40e625884e909ca14b48e94ea1914e13f26f3c4b90acd36167f98d77870e0f6a37fc2e51a961bfc3954d759a9644841704d6b8b260eec7ff8ffb1d41352e170861505c9351e39b85109a370f1c1914d078b4a121c241819d21851f8e23184888a7f0f1c90e448b855240e2143c2e30c222a120f4c239048201c48384183a5e607a41d082870fc62e7c3df8c41072602dc12281831a0e0a84154848b10b61e2429f8d8524d6208c42492430d1e35aa68cd1f91a0d33ee7fd8e0e8fc71f240f44301a55e099217cc3b9109a0be212fc3af07b507a608381b1183a2e7c12f8399050e310405b824506020aa468341e783d2079c3f1425f9a3230720c1c393103a211c0c18cfb04bd341e1c982e305ca071409a8d069a332e7c1cc82870f0e0e5c62080b7048a3d8440e88231092097c0e282e305420aa442d87c30915344e0a1924a85030ec47fd88550502216a180c245016e0e4c3c38f61103a208c424825f11de07146a382e307620c02683d173030533ee09a92ca98ef16840cf4287850e4bca17bd01b20290a1e14387bf18dd0a1e63782870e4e27345cf8c77170e1f2417b4cf988da398a66cc3b90d660a2a17bc245180a307c60c8de707721acc17b4c77939a03545c387c9180a307c60d8c191bce20747fd924726062f246d98c0e98eb19143764c738b4205b40cf4c6f9882318e3848c53a4123072620c9cd170d122e1d883b91a950a1e620848b048a1c9c4e690f10f920a1c15483bd18a631dc6378c73103a1acc7fd884d05121ebc0f1925c98a7036c1228393016e314c6c28d770aee379c1ef881d10462134424828b0dbe0992629d1311056207c9978d74850f43c41438c7518ee31bc6398c63103a3fec9234287848a0e4c143881d1bce35d49978d76850f3ffc14391311a95122e62087271a26) (ReplayFast.packedGroup 6 0x49e45684c87990e162c2d988bd200a49d480a8c84990f33549048c869e63162c6d44c9da75632f465c927919393a0e0ee91228c533e947738fb31ee63cc47588f8b0c52043c741512391ce448c173526387d2498c17353f1a5424fbe1dd83b317a14fb61038506a7d70edc604423d837a06fc11e5367873e4d9a9e5c1bd27954fa684082e6a7cf16343fa8190a7cb123c59149e38a4a2af24d9cc5301a11e2e4d9878b13c53bce1558ef2a7c7175c2f286a88393173c0e44fcd82863f32133c58d04ce06429f0c3ad07b54f7e13b827521ce0ddc62953d5a1024f529eecc5301954f6e39482e2a7b300942f653d780ea391a9eac4e305be13829e9c143005147ae007800d0209134e8f58abc8997134c2654d51a4e202e43b242dd8a9e15740be84e309c205140a182dd2082492a58dcb1b092e35429e8c60f0ded4f3e0a28d12a58f0e7c1725129873e44a27e6c72109c9131e44d84c6949f4b1c7e64a47949e14942908a46949f293c28f8a70a76f1b149db8486a79b03cc0d653cb837e08da9e4d13320e1484e40f8e669c8f168c909917707921ee26decdbd1c8d4f1e29382e2a3370e7c13581d723354f163078408a22b183c88a53c381e622aa9dbd3b701e616a43e181ac905320a40c94c098b1a099c0c942d19812146c2908c02858f0b441634f478f1e0aa47a353c1893a123c56a53bf96ca14945b84f75873e0134028912c84f70d4413d4c09982614546044ea5a77e3dbc7ba821d1d494efe9df8eb304263aa29dfc21504223e329dec3a924854eee24b93ab1f5211cc7cc53b980e601d498f53b78f864ed62d481b09a9b15bc2b68d4ca76741048cdd19b07052ca644985b4962b406c1ee4ae3a5222ca42928b1495bf2b8c2908b1f15be48fc59553b198a63a6c891860d0c0e1bda9d7c5db0b9e1caa9a7c1bd03864d3a9d6cb550a422d32825c38b20964baa9d5c49724e14ea674e8696a69f17a42eb934ea74f3e9475893a588723e6a9d1c889071640d29d0cf731f6e3cc417e8b44a73f3ffc9cec8671aed4e6e1db92a0a733271c4db923f13b14e5e24b8ca4a72b4a4456f4d618ade15b42b58d60a7271b142d1806d224e00a29c8cbd70a422f7a9c7cb8b0a362e123c5c58d075a49ba28cc78b182614645f7538d85ca1bf4952520b832e492c155920aa54b352c952538b912616da59bc54f09052b8e59b8b23247e2b8a9c4c49d092e2f929c3c58909f94d9e0e692eca0f33fec7ff8249078a41e263ac49118e9490e73390371aed402e1d7900b240d211e42392429c5f03043478e2e863305f418c819ea56b01dc2844847a56a211a87ec8f50c6243f21b0c397103e40144408361015e4d9a162c7170589411673e90451ecd4e160d08b50a03b0e3c90e901ca70707bc07a8294860f0e0c1838294a7031c4c5da51eda3da2f22801c38b20054dfe30a872c8d631ac49bf85eca66701b4999809686330c641c1537b8c0a08e218cc31926f547e61d491f8a6ff05840118104a6fb070c012801b02e60caa9bdc13123e71c0c15a50d783ca0ce486b91f2a1db0e3c876537980ee41ba898c3b922614dde2d0913ca4bb0f1492e537585460b12003c00710610bfe1e582fea6e7167471b537182da372a966c38b0f3507a62e7861103d137e61e281ef0776164c6fc92cd06454dbe1d18382a3f30cbc8fc536d83a208e297dc65f25f54dae30886a0858b0e3c16291ee8d63008400d81048c831ac432086eaa6d31a6434f8750a6cf1a0413b518f8762463a9b2c13509d11c06380872ca6c7168c2f687510da21ee28a2c39722894d8638284b9056948f61df839b24794d7e39e89cca6bb07bc1e29308997f0ebc65f535b89761c1a945c2a32515358e05c8d62a6b34bd43d9528b865e4a2a99ec79105660e0a99dc01f01954cae7ff8ffb20f14c9e25984e4902b040c57e415f870a4b2a0adc38907b5001e40a815f000e056a96ec38925b94c8e40f91eea61747bc8238e4ea5eb0e5c488891910e30a3c43852e9837a06fc11c42c5827e0b12973c81d10463fec3f792e6a5c3010406542818f121cf414052cb875e0cf41ec521590ce3fec90350ed8e7a43b20f0c23903c208fa876c3b506660a8c2c98e0f0c0243b448980d50486215c90a8294a58b0fa477152b787924ba238ac9111c1d1c3638687150b994ad67fd8e7ca53f03546d94e2fa4864abc717525fa48e2f22146c1ef15fa0a641bb828c9aeb06440a8925f1bf21edc94f428f872e35d2054c28f0151078602281e0a56307bc8ef925f032e2bf217fc85510b6090c6e5810302a20a540f182fe8fcf04dc09d87e6a5471ab439b87aca4cf1844933529583f60a52944c31505294a1e1578382a4fb09d4025860b03bd48be36b922ea4cf01140ef525d9ffe3fec6b5837720f148f6124890d122220ac83c52238c1609da90ec827121640ea8fcd289118547be1c78577027e061a8e0c3a907b124361cb857d103e4014486506b877e41aa83cc3bb20f141ae124906aa28b46748238f66a04b0ecc81251058e26482285fc8ff116d41ae96286d720912436440890d0f353fbe2be91c124353bfe12486c387961b0a775c81f030d220e02988829aeb207c802901d19f70b0480a48218c0e1cb2162c82105891e762be83970f3a2202679c0210026032a629c04b00920b824e6ccfb10cd232e1e5906a8d9b))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc154848b064a41fc28980a112622c6c49440a181421c242b88cf6814302847188e450eea394203dc57101aa0664752931f272e4efc03d8ad09d07116c22b84d909ae0fcc20292c905c927a64f689e913c24eac4f947658b5206ac9da87c907320f8c0be819704ae02a474e917d269e120423f86f3276e16a42c28765047e09040ea84cd1e7e0aa482786fe8ecb03540cc8ea5263e2a943b29397277e01ea3b2c45b0a261d926a8d01108ad0b1e6c982c71c8a363c689c2151c25341e1d78eda993b30d461792791871311603a92908f2f15642b18482898b167489342dd86ee0aa48a342578b52095c0d5426d80220aac0a188e684af06740cb917d01fe040c12b82dd276e16948938c3d25224c7c75286f70d02131428980f902fa035413693970b6e22f44479005276a0e643e4857115a201ec62280af0196314c74d837b0e12132c3cb845f08f632ea622cc8715b205140eb8c4509ae0b9a03dc57100f509b60ce819722fa03fc081825705ba16a49db85a5224e30f4948931f1d4a1bdc262851302fa035429687610c7a06c41cc857115a21d9464e8cf304da4ea264ecc8715b210146224c87837a07041394c45828a075c02a47658ae2354464e84970ec913162d2912705ba45f412b84c5187b4f2c61e8240898b0b740cb819d01fe040c8be92911d4a116c9cb93bf1f490b760cb80ff020616948be8257276e16a437a912722d21f4c1cc82dd190e311426293cb0cb22b640a281d305c208dc1549070988b0e642d29127032e03e40be8c45090618a42ae856304ee3bcc0eb8e82898b13148af4c878bae4f3c6a444c5898a4a02622c5a5224e03fc07c810302fa195c32e8d07190e4b2216ec5a9276e095c37a91690fa60e642d2912701f245f416e862904ee06f40eb8ad88c53032c0eb91bb18a50b762d493b704ae1bd48b487d30732169489380ff020645f416e93cb0cb218a48388237187b074c56ccd13241518a6081817d27c90b7612b86f522d216a49db87d30ae20e642d29127032e067407f80f9020605f48be80d525224c7c3148b371a0e120c96f837b2592157416e85192142014c272870927822b62314d31f0dea45a42d493b70fa60e6420f8657255618a4269938f187a2d745b3925716e530f6108849717322f0c8b18bfc8c53033c3144b19989230f493c8c4493c7278c55844b5896a3bca583cb0724c64fd49ca4b0796322c7493c8b06a55716940be84b102f24aac74e875e891705f424554018fa64ffe34e9168a76324c4247892ca1ef172c1704ae387ee179c2ee875f0a0d095e7a28ae3276a1f241f483e304ae169408180f901fe065c1cf93b128023c8c84f929121ee4ffaa00c6f504ee0764972909f0b5219ac9ff8633250214629d8d3b101954ffe2d48539274d4ff62c585b4a7f70fdc2f385dd0ebe14429e8c38903113f969e88fdd084e3f929fcc1c104e94fde2128ec2a7a310cc21f8fd2a7833e2c75882171ea1028671c8d8f1c8a028471a425f8716097a9cacb25091e2c72050c05f01414aa634080569637399c40f8827117a242c2db923f091e2c6a948d25322ee3c9203dc5b71182202c6a8927102260f7c03d92a8963f15b42b58b1e95bf2b7c9ca929112122c7c3f88e66a29f453c2885397a7824e5c569509fa102102484f861305cd2b8e8be85a9107606c40d583990f920f8c57185a5224e065c07f80f902064fdc32c865f27a241c411b81d32592341a9fbc0ff02061bdc11f81c920e24f961548d06a7a30aa498f8325044e41741714ae3a2fa16a40d883990f9206ac07f810304ae2b8a87bcea5277d2b8e87b93d1277e2b8c9c48f891d5e084410e82030c6a3e9a108cf891d5e08447b853d18b5214e49f285a90a724f429fac48f24f22c229f9c65920e14f969e293a6a28718348a186a8a7a31bdc84a93a6a1ef4ec487b53bb8c0e182c17153a79f4a3e6c9d38eb11dce11bc0878b12a75715ac93c5263a7ca2c628bec3e9276923362c588cc9eeb01441734d73a0aa1e6212bc2570cc6115c9da834b20220902358c0531ee9095e6b9825708ae421c37b42578d621f2412b8d73276e1bd432b865d0b520fa41f181ab073e4d3c2b885a5020603e407f8197224e120c7f692c9040600a42ae85ed263e04cc20890e7026a115416f8513239636a639b917d0b1636a42d983b9076a22f46ff8d0aa2fb30ac60691e118513a0e1cf80ff078243749d94a8799264e6c61c46b184ae0e7c6b98b37276e16a43e9869d0f521c94358841108ad1ac62d493b70fa60e7c34e8b370f521c7c39290f50cae2a0c871839f04f23b7c1b8837d049a44a454386b095070e7c54142579ae616a4741845727a2095a741cd730b52197412b4e278726389a12bc1b107321f241f48e8304ae06ac0a481030556341a6b9d3b71ae60e7c0eb926308ae0134028827306ee0b842d486f70d3a45f2931cd7303ae0e7c2d493b7166e1bd432b827704ea01241bb824d05c2448c8bec3e90fa535ce2d48d7308ae101c028805303620e643e492629ae716a49db86f50cae19748be8103035533de9dd8cf70b1616cc93a88bd1bfe33d267bcd73241233da8bec013002a2cdc8f5817d0b4a120c7f685ed055a448c3e983990782430a891c013002a3ece1d0927b0f51321e009801523d616946838fed22f92cde2a58b3695b3321c568cad915b6) (ReplayFast.packedGroup 6 0x3bc07a81a1073209b400083e3150a167496f84831e86430a542c7c900f615c43cb83e30732121c077800120822cdc37b80eb01ea03540d0826d276e31c428c85b3117a401454286590cbe2b7c11b81d3163231042f393990eba3fac9f84c4198e215c42d988bd103e03542a793b3218e1784952875d026a477c9f8904f167d2c669ea83f720852b7e113907105520e0c17182e122aa46ca542c5190ae203541cc929d14aa4c7c3b093f127412956735812b00220aac47349bf826a06123c5c01f029109b62d4807b090e1e2c13693cd0dea3d8c07580ef07321f2411e89bf1d0614dc2ce84b103922c62136c26d00f64f0c243426d8f161bd403d848701d603bc2d483990f9209b24e9c571098b4f1c5438c9d077649ba136c9bf1d0609b42628536937f14e456f845684db2cdc1368e830a6e16742588fed27c61aa40148729136b05148a3478b80f6121c07a80f301aa144c9db85a90dee2a143e983a122d22cdc29c85331f7e198c32b865d0b3a4d1438f91271fda15942a785ed21860e9c4da81190f1526d62b6856b14a91e2e0de878b2542274c4df89b506823102542c07b0dee121c07580ef0b522a1432c93cb0cc6197c29c85370b3a12c458cd127166e3fb42f68721228e0bac9e94a8580f6121c08c839900f61bdc24380ef01ea16a400083e3150a14e429986570cba16749a2912725b52a1603d879707320f8c82087c90ae22cdc07a80ef253a03ac07980d50a264edc2d4826d27d22a142f383f5224e3b5c2c38e6b0eba16cc79288bd27e240149cc4a8584da15c42898029028a35242a7866b150a14b4384915518e23fac2d993f1117a2c6440f9005202a399c63553e98cae18cc29b8feb0b3a05c494053e5835a169424493df88ca03429e7c7291d354ea61d087650d761b049d453c78b16163461c53ab993a16cc84d924e93e300741018ea5110227c29d4d27b15a54e9e00b800d01a145360df914ca37f46fc0c45395a6921a7437b52db8a9e430a956ceaf041a3dc2638c58b0b1a162463852ab8a72115c8089263a78e0b8203dc07b1e89482e06d939aa3770aa419291e505c9411e823923ea3670dc48ef8f25230701dc8805179903e2204057839f04f20ddc6ff4ff99bfe22041bb8ff8a287036c8d94f75a33a33fa76ad3cb0cd53b2e2ce8508963720a42da4adf8c1e404420891431ee9153e0e1854e8eeb1394271872923051bfe74e8f3e8c5330a42928bf28a9f0ddc1568eca80f701ec9db85a90a9e1bfc37887750c522b7c9ff9179073e1d942d287d307820f9429b84851daa0fd423291ba95bf18a43ba85a90a7118a63ba86ff0de61bc42a785a500f64edc2d4862927fe1f4c1f4848508ae0fd426b84d915a518a637f86f30a9e16a49db807b0c521bc422b90111da92b4e1cf876513fa0b940ec8ade8c530e7c37887650d761b042d2817d0c511dd637f86f3241601ec36486c10a9e3c8c58d8ea50eea4efc569520b8dfe153c1cf86f10eca1aec36085a502fa01ec9db85a90c530fa43144f9d9f3a109c7d14fb19f623ac410e8f8aa3bb1ac420550698bda093483451bb83ae4a128bcc3e9280214e276ac39f27bd27a67f289e89d93162c1d78ad1871222924f4cebd27ee3b222a7c07b276e16a44f48ed515a21bfc37891690d761b242d2817d0fa60e641e083e907ca14dc24283f50ac61194820928504a6051474e854f0e523cfa2a7c55d0a9e451a8b1ceb31d5610947565147a7d213a2568c07b0b4a27a476a9147276e16a43e9839907d21bfc37986c90d821aec866912f090a15c406793d50ac6119412082531636122c75293bf26262b428a3d1690e4e160c37884890aba45e48504ed593d201ec2d48ed4a14315742a784e49dab16940be81b107320f0424386f30d921b0435d848508ae0fd42b18465080641041298ed493d301ec8b289e8a09f0e4c0c34fbf87421ea2594cb29122d36966d285b49de31a4c7784f07a41e22ea779c58b246133de83991dd040130f6232848495a73e947d88eb11e0e11140868ad29637484410183c702d20f9256fc2ad1e7d27a68be817d00f64edc2d489e927961bfc37986c90d821aec11f824103a62b641cc87c907820f94103807701a641c41548db3254a14cc1688e9d1e424c4c7df8abc95b316940be86298fa643d48668628948f162c6154629874218a24f4d17d0b4a05f403d85a90dfe1bcc36486bb13d20e643e483c1269e0f9452385390a66121422b816b02ca0fd4232825300523a742038f3e948f116c067909f274e042456f49e98dfe1aec36086f322fa16940be807b276e16a43e990f5074243343d489e925b6144c3ba8a4693d316a43e983a121ea05f481787a90e4a1c7c96d90cf03823a9424589e88eeb1bfc379845a8dff01ec2434629a5b61ea212bc58b075e2292097c47d07b901ee2d481ab04ae1bc4097807b073e120437993b70b5203e407f93b5078245f47918e830332065c752931f277e065c07c839f0eca18a413b81d721022b649d393fb0a6d04be12b86f100f64ed43e483e9090211fc2d481ab0b5205f407c839f01421614314837706fe159c37f8277009e04bc0a44765837a4fe2050c39f04ea4ab413c407b8eca45f412b86f30de24edc8b485a90fa60f8c7a2839922d202a424080d502fa03e407f81971d3a3a0c03d8209047e090461e84cd2102)) (q (ReplayFast.packedGroup 6 0xeb42c688a49cd70e5434680a4829f053c80a4dbf866e47026d7c22526a536a603791a49b4b0bb480790de9a9318bc8694cf7a52e3fc266ac5151b6d33361d7858f24b6097a64ed03721912ca62c58b292461322e2bf84e0990f3aac631c4231d5931062c685b52136383a618c81f21912c866188b17091e2c82618c49d092e353a589c58b1b49040624d84a11625006600c8100963315fc295900695b30e7c0e6912c95a715f42d7905520292a16975876b07b1299615685bb1b7d29661c5868d243235da52ac6e90fde230250dd38b10dd27f684d85b693e30eec90349d58b12146c2d949d3871e061a4dfc075253926f699c8cf690a30ee4798481b9f3a10fc2198f968fc70d2495847758af64b622ffc3cb20c5149e02f85fe85670acc9ad42518d9e09421b5c37d00ae1a041b582788a33085442844c5877636ba25dccb514b111762ce84848617164c93642df873e47f2133c06b103502962b78a6480f701ec2d4826708ba046405285a904ce4edc0d682df0de21b0435d839f0eca2b6216fc5a9276e099c05293950fa5074e18585568153101425a8028814b01ec16f80f30b4a16a4133845d01524edc3e990f50742074c1e3848b07ca02941878ccd04a63c843f141d38b52099c9db87d300f60b7c07985a508ba02a41a881d30de61bd432c848923b24f94231912283a701ec16f80f322ca099c2d493b70fa601ec16f80f308ba1bdc36086bb03a512061c491be85bf16a40d6826787d202a20b0c17f267902a613386f100f602a42d481610f924ffc22e80c705be007400c814927510b7e05482670de63c8c36086c904063a943ba80a904ce1bcc3648f230d82080c75281610f9215c435693b709022dd20b0d3b70b521f4c054807b04ce1bcc791839f0de21d9435d86c10d921ab49db85a9034212ec063857105be03bc1f181611d4a1dd49e389bf0b663fac45d88bd0e6e3fec8bc87ad19a9058600c86f31e461b0436486f1073e4a9c90890cd225e3c940b08d1908b646ec8f2814927aa27f20b0c2a90d761b041cf92ab098a05840ec872913f9131600e87210ea62b4c29b915b08ad0b7e0d08f2304063a943ba86ad1e46080c75293c70ae2031406380af073e0f8c2d988bd103e27c491492c9137e3fac98f82df02ce1d7225dc1a11e460e7c3b286ad023e09dc13c80d501de06641f181d703b23a942b8877506ee0e7c37f89d30bda0b7c86e426780f602a413385a90f924e5408c845c84cf4edc2d482670fa511769e6811e84cf01ec054848708ba1bd4133811925c9099e03d8487023201ec054845d0dea15c41cf827906ee0f8c13b848701de03d494e80eb01aa06849db851904ce0fcc1fa8027224e11549a285870a2605cc2d9931f11764fc47fd89d5137a464c4ee426788ba195c03d8b370ae202a40eb839f0dea1d940e4848701d603bc07a80d503424edc014906909760b7c133851308aa3f3420842df9fd64c7c37e8c6284cf12ec1cf826705ca472c09a81431b51099e25d82df0266054413384c48a332cdc2b881d7253a0e7c3b281c90cd6176c31983230a4e144c28c8b190a1a41b49524527a7e213165aa8b5924f22d1222ec07b090e046403d80a90dee1a0402b869b1e4603ac07780f501aa0e7c64383e308ba1314752894900f602a475283e30dee1a0402b8f23276e00a496481a1073e1e5c9d9919b239e4bb4170931f0a4e274c22b93be898b0e7c101914d25221e5c2ee919b25d9117603d80a91e4606841cf93b70b52075c1398377239e0b840a28051255641749d7845d04063a948ef93bf15090726303931a815302a43e4807b0b524f3405487c903921aec36086f100f616a40e9811e890330c454341d3a19a448c52a40a983921bcc262823f1ec6074c054807b01e616a40d684cd0552120403d80ef01e6035435d86c90de61ab49db8399077a046400083831d3a157c86783f30ae2115c37f85130a3241fc28346ff8dfe286c9cd89dc8dff2a1c1dd83b9137108f670c923e83a7072403d811f098a1bcc12081d31ec608f49db85a90fa61b24790839907c6034401181810dfd13162d493b7098a1f4a618c3af0772322a543c58b1e0e16ca52ac1ad0b4a4f7c24247758a26116c9df44c580f606841cc81c90d921bcc9db85a9098a1dd406a80ef01d60664741845b1d4a4aac28982a913a51dd626283e300f60e640e486f30de216a408f86c91e42116c22b83f3009a201c06880210302119474e84851e7e167430c8532898b0f8c03d81a10732072436486f3276e1dd406a81991d4a4efc2b893c7150e13142d982a9260a22f46ff8c36937f4f1c9d58b748eeb0724364807b023e3c8405783e303420e6436086f30d5a4edc2d48571274e080c75293bf278e16cc45d88bd1ff6207c4f88a550eea427c4f48c31249e32c23bad12f219a02bc4df877494ab14e429b859d090a15942b184651d3a4ecc82093cf1e7d153e1d783ab07523432136d3b70fa5072603d848701e622ac03d854f0dea121c07780f503421f241cc826d276e0f8c3cb845b0d02015c06a8571039208fc52a8ea50b3a4efc24184c50552430a52ac23f01aa14647d88a55263e13120e4c1c90d02015c10190711ec60aa47a586a895bf14948d34a85a782274a2a7c6f7073209b454286630cae197422a83f3100e153c9314a8580f6121c08c807b090e) (q (ReplayFast.packedGroup 6 0x42c44a462f8f261e349b54615877215bc79845c5822e200a29ac065237114a6318879687ff0ffc71a450f8de61e5a20dd0cf0f2d0ffe20d8e3c807300e41ff441b883611b4237803309b336d463f8e48883700cc5b342d99c26084c718404f809e3d6a16bce731f8211cc6e24069883e01a484082d705b210b42138e6885b3366c2108d9485af01a420f90811b2e106c73241eba176366c2198e7680d301a403680838ab2158c2424069883e00cc770405b80b601a473d84211d1101a621a84231ced016e7328e69085239b201ecbf117ca1a4c5bf40339c7200f46c78033044e391401982090f261e44310843300b60fcc30b9043219e18ec034881317d207ac3bc876f1d26020c74c41eba13e1712090c6e11c9901a601982231c61016e0908e351ca2017c10487910f1a185403487f920b61cac25e805a829b1e443c7863b063e1d9a090c4330c42017c0198223041204844398e568243082401982230866188402f852722920482058c7910f1e02c2090c62121522fa436d8768816318ec3ae40339c2600f40198d8e80cf366c2208d9c8067019c0198e3908660174287405b8bea10fc8b6403380ce00cc2228e3c8067082402d806709b2188c02e81ed05da171c0db87910f1e38d416c8e51006607ac72a875f0a5238e2019c5f500660fac46988d520b61fec6cc916d1c9601fc25e8dd7009e0b5c0a681210fb6035c0588dcd0b9636d216cc7910f1a0b6226cc06700b6082426b42d985b24dfa26bc4d92086017471c85291ca244fc26b45298be607ac72a86371c9a3a7c71e44d78c2e1e443c682d90e66137c26b8dd70a52390226cc05d11a242bc8dc8e3884631fdc8578d4909da1d820bac3e921e9019e02d82311c89016e01e823f00ce15641ba837b0abe016c32c8633064614d43c6878f0f9e1f440d2817480b706f430588f31c62019c01e87930f22410c2f6805b1c71106e21c8e7680b7016c213841b1caa0dec1ba832304121e3c26c862f0cc6294c528873d145518be3c7862f107e2a6c3b888b51c4120fe2ac855f0e8a1cf429a8a7a8c5f0dec1ba83230ab21e3c2af88eb0a6b22d428344d985e628ec51a873b0109106e02d84270f221e3c3ae850508aa25ca042c5351a91016e10487910f1e385c31780851ce61d743af84ed0a0a0bb426c90df22ae016a042ce170c5e08241ba837b0e6e02141798323107e221c3c78a3b00be28d439d841b085a39a2479c03d1b1d204e219805f2355020e30b87910f1a020a3b4c8b51cb90ffe23983fe8107135c3954069887e44d2033c37b06ea0c8401e82090ab2157c11f82670ed2186c32c86310a22019c6d18e611c5a37ec7428813116a3a4a033c06706ea0dec1908e311c720dfc1ba82970f1e01a46f28e2905ea13ec4008d450d6634fa034c083107e221c0348de890033424682873b1a191da60de837b06ea0c8401e823f0c16099c3c98791208617b411f88010ab2157c288837b06ea0c844798769145e35046d18e85084e39ca6a0c78f11d60bcc17e8dea945f362c70d84271c2d23ce33188b491d728ec517873b146922d63c6878f0b861f3a41ece151bd639644678e6090030dec1ba8321041220f46c88e151bd6397472c88011cad20f62ac855f0a2220f46f28e1b1c4238b427982f5145d20f626c85590abe144441e8dfb1bea1a546f8483d8f1e0bc451d8a2f146a1cec6d18e851ce63a4c400c03310011da62ac855f0a220dec1ba83210f1e28ac5248a530e971d147308e2d05e237ea26cc4d91b3a39ec2138e6c89b313646ca84311cc91366211843d1b2d099e3c8878f266900f61048225045e00f48918ddd04ce453420f8e1f1eca387c26c900706f60dd4190878f0ec213b47098e311bae445c6f4470f89b61caa133cddd224600f420f822f044a08246a08e1f0ab2157c2888f65226e12f426c82671cc238b46fd8de111e63a62133c36d06f60b94803837506421c3c70a8deb1cb2376472f81230ed2099a387d0070e1e379470d8dd31c560bd427d82c11a3d1c3e3b782f30e1e37dc6e78df10be60b0437c88eb21bd1c3e3b78efb107a22d438784fb1d0223cc6ed470f85e61e3488b8d431a3e1d2c3878dde9a8315642af851106f60dd419091551cf6396470d8df11d0a396c17884f71a813a3e7478e6d086e3a22747c43b088239a272dc76d0ef239826eed123007a08bc1128209229a107c8a38e1f1eca141426c8ddc9c3f387c21584371cc9387e73b84251cd13776803841f1eca44dc25e8e3908563a448968e5b218e387c6ee8e8f05e61dbc37c81ed058223aa8a3d147229b45348aac42f08563a228a6ce7b088239da8a3c41f22bd44b62f98e8ea24708cc722403d807a089473c50d381262f4a863ce1f00d639da861c11b11f5413e3b7876d1cb939e670990af21aa38e201ec22f044a08cc104878d037a21d44688e451c2638c43118be91ca218548278e551cf2390489b8e3520ba17d425e840109b600f46eb4e798c462fa472887931cf21de471a85c511ae18dc84fce4d20c71b8471e504f8c462fa4728876f0ca217d471a91371c821a5471c50438f261e440de83f30c2e17b2803c6210c46386a7e6c4950d1602927cec6310c7208ea20ec6230ca101a603484fb0839022e311808a9ec70ddc9444f4b8a4215ac6e04f4387563c861ed835905153c1e3598eda9d07) (ReplayFast.packedGroup 6 0x10bc75f423184620fcc2138ebd1d861084762442787e64e941f98fd7084e3f822f3c58d07662c6a22eca8f094224ea18ec597224d0b1e163843907ea0fcc1fb85c30b8216f402d831d0acd10e61f9843908ba0b1c7cf84351f2d117616383f30852108c7cc423184620fcc6434439858e11742f3843908423ab421b84210c963e8a2f3c45d0bce264221fc43f1d81179e2db88bd0be225ea22ec3f31f320fcc7cb82c70c7a10ac216841f07e6195475f85e702360b1c20f83f508ba14da32ac2c7085a192c1f98eaa8c9b053c07a80d5138e4e6c509464b8baa107c2ee86650c93179c08d93488c7b0fcc7cd4231887a08c2317d0471ccd179e00e8015012d13060dc81bb0fc110062be886512050b1e2f38991004f170c01385c10c5e100426082c7130118be7448e870b2e40ba2fac4550a52114a200c9730bea14c420045fb823611522fac9910bcf25ec26085e7117a17c640f9005110211cc48145e7804e25cc2be85dd0baa0fcc2db85b50a26161c2c685890b1617c42f985e708aa17ec22945f387ea11322f8c5f51501179e4cc9145124511de05c84768983009c1f98f98804f25cc4bd85c5004d053e1fa85a50bcd009e01384c10be222f401385c3029d17c629789908983009c289857d12f612542e288bd0b66162c26045e781e61212260c999276e26c20a7c0270a2615f44c885f10b65009e01384c112f5009e1f98453029e009c2f387950baa100439586630dea1f043e689a10be6260230bc3af07b117ce2be83f30e223f7c4bd8949136225b423883af06821202013c0271321053e01389910f2a178c2ea86a113320e5c0a7882712163d9c4bd414f910202bc4bd84c10b2e0fcc6de85f308e239c40a745f387e636e40a745eb8b7a053e2e0902e804f009c0a788bd0b8a25ea013c3f308aa161c2c6858b0be217cc2fa85eb004e00541fa8023272612122fad28f15c605b44ee45f38b0e17c42c683f308a611542ee85d50be617d42fdc0930ccd17d694783f5124a065c24245f3894226622f8c58b0b1216342c383f513962a0424184850d8a03cc53b84a11269053e0a7857d0b6606464d0851b1311053e2be85b3029e06444c08521134117161cb84d7903e401497c888083230fcc2e2882b07e611544bd83f507ee1674765848502a203540c883f50b3a121424b84950bd6009c00a8023124603cc4d8939316a5053e1f9814f1302135c2e2c81f200a417c86445298cc602520a7c4d7072e207c802814e89af244426b44d9924a125c4e344d787ea0fdc0bc92a326891306237846d10691136362848288030fcc1fb857f0802138c20dc709026a03f2200c3f307ee322a1c0c78f0b3240ba163c4bf098203f2118c3f3088610c47e842158cea19e414d410d8b9e1764352407f80b20434222807e842717dc32741759036458a087c3950d1a15bc3cd40539f4e08647c4404f884221dc67c40398072332c6c186491aad00e601c8cc90c8a32a201cc6470c963552019c03f080100b671e80390066014c2b18559005a013c226810e809f00e4821804f0c6e1e5a04ed04f1cb63a4a027c04f0f2d01a61cb90351205013e02781750072410c034863904263902027c04f005a00e430b80330aa2157c04e8380809f00e430b83f30f261e4420d804e80d738e472a84f31c81013e3cb80390c2e00b48588e410072185c821863702ea00cc034806b0462375c027821280d700e401690430c6e05d40198883056e01a410a806a846300b40ba80690986394410ac09d042738e47188e1304263952035ce510be61dcc71c8e131caa01ac37c916111d21c6a0bac02d007205d42278e4482eb00e4016803300a6158c2ac810f93ce0262016ce390f2600e41f987910c2e106c01640658b8605d2016c02d0db601943178e4880bf16a43e7402d80ca00e48218033005a017c7248e4518fe18c46da8e6f1c99017e2948d9e805b08546c7863f0072410c31e80650066220c034878f00be0b1c26b8231021e01fc01684d8821f0194019810f09b108c63fb8da50461135e03280331c4a38a463f88591b6108566c78e13006600e4441863f058e017c821863700d2395479384d71c61019610a8d8f006600e4403868106fe0db413c80390066014c2b1855900ca1212252c4971ad90ffe28487608427084c34a4215842a01e401c90430a52116c84080388703013c27242158072410c3cb8639042a112c30d8033110601a41c086e30be20b1c3278e7911a10e0601c821508963912163c07906fe0e041ba82c7257908568af80392102045e296901080cb01b432a40399c7238f471a80330f26158c3c885590f1e06f43cb80390c1618c42f680151db2019437986d9090a06640818e4906ea1e3c2368a6d2612271a085c11726a501963c9878d0dde1a8201cce35006600e4236846f00ca3a5463f8dc280cb1e5c71a803908de085201cce45007218bc3cb8e3500d200cc041819900ca129c43a8879215e22641ff80790216435425286e31c490ffe72484570dc6353a01cce450f2e00e410ac5630ab21214032c033033236d470983ff006608546c7806d0b8900e63cb8e3507fe193436d806500d200cc3c88e491c8a37342fd80390bea066443a8e13215e08541098d491b1e38c4276809d237a42f2326c6f10f2d17d631085f50c99042e01981071b1e01b4401406580ca)))) (q (q (ReplayFast.packedGroup 6 0x5406687c9003a009c4c8876f14c1033601185290851008e01380230f92033421c8a0a819b009c01187c9019a10e453440cd80461f2434989a8804700542ee85d50cc900764fd8a450d1e293200ac5e30baa00541f9801d01a21a9416384570ee63d3c0ee80931f5203340118fa6819b06447d54023802a008c06686dd14c2281449c80bb1dc91dce163801d1f4e00740c88fab0ee60fcc163845701a200740c886dd140a09747729125090d1dce2f185d501a21a9400e8fa8858f034400e82c707e611547218f4f0bc6175435285dd002a008c3338093019a3b944a8825d1f510b1e1638513002a008c066801d004e26442db88bd103e1dcc4988e6712511dce013899124ee007450086a981723b922fdc58b24e90b1e228851301a2007401389910bf6068406a85b7117622f47ff881f058e1efc35442c78ae210a43fc858d25420d5405289a881a3007429487c90dea005401180d112f6254416389a88d93271c24a89d0803b064424380d507ea120c2d285a30b0e00742898027132215c42d988bb117a3ffc40f86a99362249c4e38e67136d192e0c883f50906169401381aa8bf7005401180d1023d14a60c885e30baa1bdc3e486a8803b0fcc22a8453004e264400e80150bf614a432545fb8322121c1f985fa8beb1fac3cd45f386fe233a217d2ad1e9d0e067b7820f1f1906460c882db9322009e2e180268323064421742c781823bc20c8c191058e17cc2c582db0ee61ab437986f10f920fa44038edb0b6a0ee445d8ffb0f5a1cdc43a85a9002a008c065881310a63f3c2898439070113660788db2885f25b416385f30d5a10bc4bd42c7858e06460a789430be6162c35683f5249e0eec48b882f032a0354242859d032223aa163c6ad0be60b1c16d89310d9224ac1dc856d150e225400e801507e6144c2fa42c78be6162c16d86ad07ea125c3648a1307721ecc48a89171232213c41787f3226213642d2848501aa0b1c7908a3e858f0b6c16387c9110d22569d88497093a2912443c93b092e29a2387c70f05c110967e58fc5084a3f1a3b7c3f3091e3e9c7cc84251f3d17ce16d8773136115a62c587ac885f15b468343f7876a3b6a1c0c80714d22a84505858b0edd0b6e16d8381085e0fdc4c885a30f1e007432583f5090a0464000902f0a2617cc2b44859823200023b7c81b0b5d10a62148a8f14161a3c534442f8ede053c16d86d705b60e044c8876f13320fdc28986ad0bba17541fa85a3090a035421786650236216450789c30ae24e6a217c9910b4610bc28985b70b460fd424288870236227a443c8c10fde22ec7ff80d50c7e1b9444387bf0ff1221e2c68195076e1efc44a442f87ea12144c885130b6e23043f7842f0236227c439c63f0dd510be06a85dd0baa1994443842f14791dbe1fb85c303620b6c2dfc7bf0c790e0616d83f7070216fc3b743818b320fd4242801d10e604642df8001070124b652a85b6924b15c44c848eb8ae22a1a16dc3f70b860b6a467c02d04e90b6e16d8991100e17742f186d911d60fdc28986ad0ff2233c474c3bb150d0b6e2f185dd05b6165c4c885870db20fdc28986ad0ae216cc45d8ffb11d623a2491c135015e061216dc5dd0bc61b641fa848501ea1e3416d902f0b0223ac0d548f3872638ba467c2c7154121962c5858d13b91176016837f06da09d2217c8c70fe622ec4268f43141d0fde21783f707ea169424281971d96053c013899107e6064422e845510ca3e9222ec02713220fdc21783f50b4a12140cb8ecb0322053c00e801507e6025c04a8453041208b40d8842f07ea169424281970bba178c47586d9029e009c4c882310f6e1efc46782c708b9233e7f48fe11f06233c79b442f804e17742ea83f3085e11542298667012606aa475c3f50b4a040c24248e99286493c4d8464b8c9624e424b8a60913f0fcc22b4899875a056a44aca130d162862325c4950c95221e08d885890f303c40d84877871614f243ac2c7143121ce2d1801d07ea008c859848290cb219449c849d14992196250849b125904065908495020121661f988591d8e1094219c4331d7521661f98fd1087e3f8a3b4c3cd0ed120fe23e83d89037484c45e476f82fa1dba409c2c7152d201e2b7856d14d11fe616389d88ee70fd4226c5a308991dc636c84868edf1e3c7e144c9a3de227c26447698d8e0a6a3b3d01b25351c6e1d7871a8cab0e6432a471b870a485496546ff87164882370cacd1ce91a5681b81868cab0aa41a282e48c9b0aa41a283bd0641192e25089308ad315a452f864d219917ce24b84950ad20fd44918999219a2cdc0a7923b0be6035435686fe8c930ee4543463d858e26a22f5c3af1e6110d624b85b48467426c2d74027804e10d4379831c83bf08cc0ef4027863a165c1fa84850c7a178c2ee85eb0db2040c01387cb0351009e1188027135118f621a85dd0baa0fcc33286670126115216dc01d002a0b6a2f5c78f086a17742ea83f30f8a17ac332866702fa115404981a8886b0fcc229842f846225ca214c42914c21a4c50244298d161a345004421877e42e2118c42f0842107c2ee85d508521994217841f046210843248428885f108421184351f3d10a61f984291faa11047e84429885e10a47ec442187e610847d0428d87920a32210cfa508423e6a2f8c11d04ed10c67f28431088e10f47ea44278846) (ReplayFast.packedGroup 6 0x1e443c6905b106600cc11581cb097a095415b87330c1a00f473f41b584323b443bc85f70c42443446988d1215e00240da8dd7042e37ca0dac5f7221a234c419822b04aa234485784d50a6a06d46d58da7042f04ac02185ac836b44946e48ed31b8d062e8a6805a80cf016c0c580670369084e16c8b64836b00c402d82d90c7e00b48ae818b806200b402d863f04720b640c5806f0132011c7478b64831700c402d837506f60c84016863f04720b642ac878f0abe06d404e850b0316334c64f8cc30e8a3a4c2208e90836b15643c7855f07fd062e3c78cb106ea0dec1908c9b0ab2157c285874b194d0486353910909c5020e74082bf1cb1016e72280310f261e443c6805b0316208409088b503da00b47188e010106363c71e8217036907b600a93cb25f506d664a842d1c710486018855f0f1a1e440c588210aa2048430484e11c82394471e80831c6a363c25f84431a41048600a802d0f261e44090418b802a00b43c9879106da0dec9dd8121824217b431a818b046e19b20c5c6590a1d04862ef8ed4810700b47188e01057e394203fc02d00fe380c70582c11ba101fe85b82bf05863762035c02d1c0236d412e8e4880b7391402d822d0136046c041405b806201ac090836d0f220dd42a8878d0f1e0dec2af818b06461cdc3b9816d0f2e23740418609277601fc06a805b036a18045f941b598d231749858c64809f013c71c418b86fe158c2ac83750f1a1e3c0c587cf0de60a5c86184888317099c03787930f2215643c6878f0abe062c008850702ed062e00a806f0132025c0d381a30fa205c432c865f27b10486016836d0aa20dec2af85c30e1e14e41718e3f09d2010c355406b806215641ba855106f6157c035915f0b861c3c29c8e3f09d2048419082670a210486038822d234901ae2ac855f00d614243b9406b80620dd41bd832500d618d4116931680d70dfc1b6802d006201ac139808300da046c04d80970412010c023855f0aa2138c016837b06da0b841ba83250f1a016c0c5883d024223146fe412182420bc417a8e2c831734746718d311a66062c69b41219bea373c7688dec81171bd4351407f904238fc270406b8ac61564020811d13ce025a032c02d1c1a0af46f0405d805a3802018c02d088a00c42fb8e008063048426687f900ca01ac2228d1303da384c02e82ed005a01fc04588d311a2235441990af0ff60fa40188f6b1c1900c6016878f0ec213b46a48e07006241ea045c623213e193a03fc445099a1fe403581211a2607b4709808b005a1e3c03f88d3083a1cf40da407f888e084c22284cd1c26188c0db883300fe2322223c06b12e1084e266806b088a048468981ed0f1e1ce43a18d5c80ff13343fc806500d611140908d1303da384c045802d0f1e01fc0dac23b196101fe311802d0f0a1cf432888d111aa403c3fd85c70d6a091c7468e090062072c0da807f071a14620f6c7f9099a01947268121088a01ac01681ed099a384a0f6c05d1c0218740f6900f11a2418c10941219b1e022e222806b0ff213340328447005a384c71e8e011c9a373409085f7041e0a14031808a888f046c036802d1c2638f470086230242083c109809711a6011c020905b1c6a129c6da44458ff23912035c7f910c901967228e3d00ca110422240659c8a00b47008e13041e1e4471c8447010a13b48de806500d5111e7228bef0f221e3c17688e31caa1db4222c0651c81019e0338445088e3a22266c79700ca157c72080830332133471c8229061e3b2c6c7890f1bd12196722842b9c7a10ac71c48138b86142a027ce131c7a39240278e34900f00b47098e01041a363a3fcc78d0f1e1e5c37987f88a1f143c33647f987d21f423b9c7910f1e18cc3ae476f99e21cf4671470f805a1e441b6878d06f6181c38788208dbb4a5c0c446c9896214ac270464b9fce400489840a3802a09e413a80a320cd060600a83c504920aa481092b903020dac629802927724a5231ec3c318dd098e1bb836905c1071e0e382628bc72d8c5b8833d16bd16fe00a86110009161e008911a88fb0cb492e43f586820f721f9c3891b7d0b6e39d9230802b005416d431d875e162c2b78876829f15c46e0847d004d00562d48015029e06c20c8c0f1079641820a7c191063a00540a781ac804f0e2430b401587ea161c01389910bc616fc43285b511763fec1f9864b002a064431e89dd1cfa478c4dc463d87ea161c01389910bc616fc43285b511763fec1f9863d12b239f44d8463d87ea161c01389910b7e005426289b08b0f009c49243f387e626621fac5e307e6009c4c8819107ea120c24385a30b3a03542c389d1152629dc49385711ffe22ec4ea8a8a8b0f009c4c884950c96064424380f501aa0fd424185a30b0e178c1f986c914da284c7fe89268bc7068432542c7877a0b1a2eec3451fd517562c58e7c8a53128421cc3b91e0d10d61df90488853148493c43f38f9218f21c0c58b086908ce1199190858f0d1479242318e763102105c3e91ea63acc10b8f8c83bb0fa412040d1a2260e041059118819b22dc28d91e8804703d414c401d81ea121a00ac0271322005400e88950ae20fd40c8848701aa120c2ce85a301ea053c01185370461008e5298c4f13862924528851b2541007600e8fa90bc6175435286f50bc6175401185290d49008e7d4801d80461a040c890f30046)) (q (ReplayFast.packedGroup 6 0x3d2203fc3bf00661a0402b901f07324104024844080670e641bd878d0f2200b417180330be61834395839906f600b417083bf06fe00cc1398c5305c617cc30681350e1200243c987910f1a1e3c26d84df028607ac3bc807f0f9e069409580fd13ae4c2454e412b80b618c422940338ede0e641bd802d05c204d417187090f260dfc3c8878d0f1e0efc09581a50f9a3304149872b028a050c019806b01fa33fc5728c4719ea4cac40e877485271e4c1bd8399005a0b8c3c6812b0f9a330417081350e121ca43a8806b0ee504ae3b780cf0f1a1e3c3e7839906f600b4170813505c61e443c6812b0086051439593bb0c1a4af412087ea82570efc1cc876f06f600b4170813505c61e442ac878d0f16050c09581ab0e56067c9dd860d00d61e5c14986f68f2f08e406887968f170efc3b7837f0ff206ac3fd86f100d61e2a3fdc29b196a03da3fcc39906f600b417082e30e5205223f5c06b0f2f320c64291e119011e2e01687930f2201fc0c586f3047203444ef4033806607ac3c2c07f05291de6016837f0be609cc37881ea8edf069c3b7477381fa2e323b7c5630ab21e343c7923b0f9d1d464d98c530f151d2e00b800d01951d0e0ac83330e7e0ecc80b47398a2e20b2399c87d03251c3e2bd80b909011b363c3857510b91af61d592428d2f0e247fa46958d2617d2328d2cb1c6e219a327cd19090e0544356872e8c47181c82e4113901a044a310c589099918763aa874f00b5186e9038ff3004d17de2c691428beb0e2c90c83da8bdb162c2b587eb1c9d16fe12485be8b8f092483085bf852a40fc2df82728b770e2434a80268b6304d461840c389ca030c27045ad896205e22a8c81f200a43248138798899315dc09f84c88a6b1b44365805a861f0c3c872426f84d609bc1c145278c661c0c02d451985ea0bc47be42f39e660bcc794450fa25e05e227ac727207245a2279d13b24d513561c593e0899b15ac2d944bf832a12ee86488111101129e2ca91da888f163441485b0888b168c23186cb0911110e02691150822184c3d44015802a452a220c01514c902a600a80a8885b0054894442b802a41a220ec0151f65105600a92c8881f00549d943ff802a4da21bac01513d50cc600a936285b300542dd42d7802a1b32161c0151d690afe00a8f3e852f00549a84267802a492a07bc01501ed08ae00a917e842f00548fa4213802a1d420f5c0150975077e00a840e800b005400241b5802a1a5a0c5c0150d79053600a928481c7005493d40b1802a48a2041c01521b901fe00a90ce80cf0054852405b802a17b2014c015005100ee02281de801300ec00440318ade162c79885b306aa35ca004c00900b618fc018802d047200c402d8009042501962b7858b0be900ce0248f5c8013016c31f8031005a0024120803300ca4a9c31c879680cb016c31f8031005a002412080330ac615641ba837b1b120172004c79700e2461c016837f06da1e3c3c980331e021bc413a86ad00760024289878d00d6335c6748cef19e215e41dc8a870b8633aa01ec11b032e4cca01dc42b00b500ce02d803303d60054018805b001218fc016803304824af40df85130f261e441b6878d0f1e0dec6568caf1962170c654856f0b1649e42d98c9b117a07f480285ed116e32549ed85388067016c004842b00e222d4289802d06fe0db41ba878d0f1e170c8c390f50a7209cc019811b03420a6c35686f100d633ac6778cf1187e15bc4744033802a0dfc1b6802d04e601c40df87930f2215443c7855f2332026c04b81f303de011c2f6875f09d218340358ced0ede0b5c674400980b600c4033803d006600c4016879106da1e341bd80090c263d7c170872c801300540198031031600b41bd836d05c6349403f805100ce06fc01d800900ee4022004c18b005a0dec1b6803105c634943c78d5d001215641ba855f00ca142c1928d531a6a1d141988e6080cb15643c780670f22157c83f403b802a00cc018818b005a0dec1b682e31a4a01fc02881350f1a356c3c78d5d0012019c0df805b0ab20dd42af801f00764d446338065016238dc40e90c880cb0dd40c585590f1e3574018837b0abe142c1928d53266234d202ed177064a07fa01dc2090c7e36a495e400980ce3904004855f0ac600b42ac85511c0a00ec018805b007a062c02e87370a0e354a02ec01500ce3904004855f0ac600b42ac85511c0a00ec02d8031007a062c0df87930f22383431d85ed0bde105201dc02d09da13cc27a8e0d029a378a004c0150062016c033803d0066062c0df802d0f261e441b685590f1e0dec2af85f70012184c7af85ed05c2186c31d86510a0e234c419805d192a349c69181cb03ee00ec68e87451bc1017600a805b0bee00c4033803d03161e443c981bf0066002430985ed1ebe18ec720805d00ca13cc20a40659cb20af46ed405d80ca3982004c02d06f60db401882e300b617dc033803d1c8200cc0c5805d010601fc310910d00a22344857800901c61aac6f540e3857e1aac6fb405d805a0dec1b6803105c6016c033803d03163492019ce410316019c02d803100ba38d40198e30807b1e442ac878f0abe41fc04e40338ef20864829803d0066149c71c40338bee1e346cb8da11d16443415b88d320b600cc25e86a6807b08642fb87910ab21e3c2af81b5007a234c071907f1d0900f68298e81007e) (q (ReplayFast.packedGroup 6 0x110220ac385070e27d21d2c58b0f650bce010891e839727dc50683a907121cf41ec85bb10ce14ec2464021807e0cb404583dd10d24014010894d134a48fc4bb4021820e10543c68021074241041d3808b129a490c4bb40c98f1e0f3c8204021804200fc035834c811701ac4b44021807e0d1c083841500d607040e181cb078e00843c7838303621ef41d240218bca177c179803f068e25340e5808b0db20f1c083841500d6004c0e08025038606f401087d50fa2166c2e1878d0192051c1c187a30f4e136c1bc90a109050de61bc897c89b73c2c767825d1e29022e0e583c7020e105403585d7002600942f481b10f8e170c2e081470e5a0e94820855f01163944272842685e7072c0e08814839701ac08381a8807f01ac4b482f327964ba410481bf037a26744b780930cc61144227891f132a136c0de8337067a14640e5803f1ea221047a641cb9f3621047cb403f8c0600fc0e58831106e403c43d90df1cc612647cf4519837e3dc424c897689b73e147c38f491ede3bd47c4436d8dfe0f62179d3cb083e4ba431f806b12d226744a6838706da136c4c685250a320bcc39b852312c60cdc6df86ff91f21e02291c737037e070c1908759074e26b46c28ef28a334f2c009801b083e025c08d86ff02da148c28c893e8dff258c1d483370a6f389c4bb452382a206fc0e1816d064624fc1d3939f0b71136e9e580130036025c08d85df25d2175c33281bf004a070c0d1893f075a136c0a881710a320c8c1e489ad273e45ca28cc5050eb2193c4d644db875a2674179873709b60cdc4b18759135a361470744db8e6e136c3ac89ad139a009a26dc5df0bd21f043af42f3837e0c9c179436d933a004c00d841f012e177c01285e9130a0db40d18173127e062c4b18763066e1cfc0ac8f3486db26744c2851d083e14dc4c68fa5091e25da179c2f312c50bf62c683951f990bce1b682fd05e63cb217ec2fd0a323dba1b6cf950a323cca035c3e300d50276292927880d7148c035878d02f601ac2eb85e90a461e343968e5081171e344d2406b813a148c1b6878d0bca175c0e181bd09b60d2c9e582e305c2022c38481350ab201ac07e8a0889b70274291836d0f1a0fa437f804f8bbe175c3c685e5037e06f4700880722de022c027409d8a460db43c6855b09b61bfc1a2809c8dff27bc2f9c1c3037a176617185cb88360b8226dc34b25d102764f6878f13e60db43c685df0bd2070c0de875f13c21cf41f48e9705c60b849a784db0139156e0df81bd1c8a38041078e128a47148c1f381c10036070c1c180010ab3004c010811d0191148e0e081c307ce0e0c1f481bd037e337c9e5894489bf109c54a8a270e2e29ca213c427143a1c44511420d9eb23dec1068eb6888303c414a44359e923aa41068f6e88630cfc4ce44278e261c6453844158026006c01080c900010dee0e081c307361d94954838286f304fc4ae42dd8736004c0e081bd00424d5216cc1bf003600940e181731a3605da165c32f07b90a4e0c681a884370eb41d789da8417163c9188361122107ae0d1891e83bf15f437f418b8bbe06fc2f481c306420c9c1e4875c82f726744ae8713134905d63ac909681f70cbc9ba407f839e08da01cc6c70f7100ce01c855b0aca0dac0bd803906d600cc1df92b904920e641bc8c5303d601fc17282e1039a1bec0ef8d3b037a060487d8e531b1a352c0ba86d701f6328c663873f19a505d62ad85610a0e170c41d40fba1f605f407d8c2f0e7a30d207dc6ad0ab61584397923d02a214440ba888501f632820baccc501f71c7c16c403980660efc12483992082407c07d821b077e0e6403f80fb04e20b9c1248e9d0c1a00e4050810302323d12050c29b000a0a5201cc0fb00fe062c01c827125ad00e61df839903161f2c05080fb0066408480f82491d3a410495c8ff7159a2a0c8b487a903b2012c0ba84110a9a152c0f5820b21d2068408e811901620a5403b84570a2200e4291853923da3ce20c5c0fb077e00cc80f8399208209240c5821b9fee076402584408417438c3a58204831701fc07d827105ce18343848681014202bc1df8033203e408412483991d3a4ae435085d90cea085416e81eb01aa04649a0804d1e46404c395818b016e06942e087c524fe1e745ab8bcf18561804998873d1afd062e0c581a50b821f1493f879d16762c3c10d8aca83171e7459840a181f602bc1df824907323a74019904125721f243e68efd031602dc87781eb02323a6c0508b310e121a043ce40fb806640841df901f04920e64819827303ae082c20a80fb0409086e30093310e7a2cba105c399049209cc1df80331dbe184474e904105b243bc03a843482eb4c5447a843480ff09240198399077e01fc949836b070501fe1df824900fe3fdc1cc803305960e0c2e585c880ff012401983bf257209240f583990d0219d402b8e9d00fe183c2e5878480ff00cc3408057204209c41df824900fe173c30285cb052a05d4105931708b204ac5b28219886227a463184271d71082e03f860502ea0efc791811d0492172c14a81f10092114c04b417584920efc03f85cb052a181434f85cf00661a0402b902100924ae40f586f104e21ab42e1814902ea3c8c08e92e10356029c3e785a701c905d62e18513262e115c0958175195632946548495125904ae105812b0432086a095cea3043a) (ReplayFast.packedGroup 6 0xb740d681b10026009410587d70fa60de42f880c905a6051a105c17d05ba251401081c10386082c934844086f30b740d681b1128a00842eb80130bd21f5c3e98811019210341cf872d0be20d3429b915f09ce0de426f8f168be3251401081bf037a08e411b86f50be10dee1c2825685bb0b740de8945038200841d1827319e6082c1bd832d0f96070c3b2868100ae11041d380af12d210544bb42dd928a008416e87d8902306fc0de866325310b760d382dc900f1fcc12f47fb848a33623fcc3a106a50c4e3e9831306a11fae2bc85f48fbf0f4c9da47d9807e25a23d3c6ad241d1e067fd8fff0b261e040c947a3873e3d1a3ced1ad13e11e5e0a88d468f1715bc2fa4785a3223fcc1f94781a43e383a285c4b10a56142a3bec3cb088110d60df81bd08691de60e88ef686370c6c18a83828ee7048c03087d8813f018404f87de87fb1e7c1fe4653855e4952236c46d19f21b7c32945098a9a4a3486688fb0a111dbe008800d02ed0bd609182f502b91d9e0228edc8ec705fc058836a8ebf0ebc2c593588b8f1254683405380a63d3a0fdc3c504920a540fd878d0746171c058817f250d171e1d1878d078a09241b5908d0b8d1d461c4853c8e730cf4279426f805a09ba27ac58309e90b6e2c582da8e3305f497f443f8c76423a21bc437087d1bfe1b78f628d9301c46d745278386149a253c0431e810f3629584a680730f3401c45dd877a177230dc57f0d91180e02486aa842f0dc410b403b8c1600ea0f3c1b703cd0c1e1e2830686fb0ec486b42f98f120be20cdc37d033517ce9e291dc88570afc21545b1870a47e22cdc38525150cc61e4833083d318140f44561872a4afa0e4c6050391085e1bf82168ab312742508caa8a4712c428cc52d1d9513ce41f85b2897f07040e1878f07860e0a220c78d26dd109e1e2938285ef0bdc94d44158af612021e8c5df0bae199a1bdc5df0bae4ba49e580930cc90d961bd806a8613403492842d98ae23b2210dc38919ed082e1d1869d0ec906ce03d80b683170e3c313417b8a5e14320b9c3890af6061a01fc03f031626940b981b3037e070c0de817b041617cc10d836506461d644d6421b837a082c10d89f7147210543e08a3084370e241d491c10612022a0bdc17b133a0cdc4b1417b837e070c0de85f306ca4c7c1918759043605ea0d9c9a5007e175c00980250bd206ca0b9c9a5007e175c00980250bd206cc4d28173031700fc2eb8013004a17a40c5872d028e2c641e889a4831700fc196838905b2269449f899d075a4a6c9d1808b10d225f4384818a85b30cb44d2857d0346247c279894d073e0b6406489ac84370ea41d7821b02da28e20f5c70909b506ce396814716320f420c5c81f0a3105ee2be838907b60c248254173873e17ca01fc9a5007e05cc064899d02f60cf44ae839f129a1f044ca8f5703d505ee4d2803f02e603242be818b02f60e7c4a681a309e6247a0c5cb15202905ce012801b02e60e240d9899d1236261449f83ad0b22062c213929b27461ccc15b886710d205540ab8fff103e12fa0c5c99d065a0cdc0c58962884f15f41c48427121605ec3cc442787121fcc94d893e882b2c5445c43d1884e0de407e43098e1221a42d882e684170ebc1c4857d04150b661d78389038606f42be808b22e216ea105c08b1b0e16ea01fc03f133a17a42ef875d037e082c19682d9064d082e4d683af0416186c53e420b935a0ebc2f485df0eba0e240df81c3037a15f4105808b0b761c243898135143e0ba41b2839f26fa280c27981a31265082e1d7861a807f0e240e181bd007e2a7453f8a3915320f441d483f30116219c43487090e263ffc40f8a29204a43244ed813505d20e7c5068f61034624f201fc389038606f41d7803f004e219c4348ffb103e4014184920714fa022c864888120761c2409a8a1f05d20e7c52d80c1140500fe4ce832d037a0cdc1a08a37145a278439d820b007d0f4651c833715310c2653c8def14650bde4338fff1ff609b2179c38b21161e620e9c38b067a1d9c45b41cba0aa27520b8c51b18110086010899c81170bdc1ec402180421c2401f832d00d6175c2f4808b0e5a0d1c4b489a512c60e2417b91c0819305f4064408b811600fc0e9834702e2072c03581ad130a257438d87bd1359074e0b8808b0396008401f806b0a460d34393893f12c626144be81590e7105c603581cb007e00840d6859501161e3419685df037e006c01285e90f461ef42e1821b03a60d1c0b8875f0a16158482083d107120f644338fff1ff626b449f826d924e333c92741d38396022c035803f004206b43de821b0b861e8c2ca85810f1a1c2419685d7037e070400d85e9037a1054398834d07b212c443587ed04da08ec2ac80012082074c2b3426d8c7e1df439b84a6839701ac4b482f3088225344aa86bd12ed008601083090396247c0d1898c839709b43c6830902fa166c1d09041074e070c0de82e9026a032401f8347133a022c19681cb070e0f6479e88688b3700fc035834d011610544ce85a9061200fc196806b036211042cd85710c0603cc6d9460393aa26122cdc8c70fe60f641d589548a6f0f1c0df81c302da3262136c06b0b5209b43eb44cd8a421332291c3ad075226ea184c08b007e0cb44a6893f075a14da0e9c30903a5146686484db826a2c62246c2851ee111060df81c10796)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269a218c4310f1226ba218c57b07120eb41f883ef10be21bc1ed4401858210042be84310d16136c29a8a6a89b7136c1d684310d160e2c3c386db07e20fbc7f3904b10ce21a43848861103e40142c8818714ba04d458c855a89b70eb452c84310d1627fc1c587870db60fc41f78a11245a24bc53188992096219c43487090e22218440f86a30b22061c26d8a5c88630eb42fa440187d60fbc4e089c509221002160c4311282068c16046cda0760cf458a42c1858224822f8c40524fd0b0616087c70be2265c26f89788d47295c26f8a6e85830b044d3466b82da1d649bb44df893211da20ec3eb07da119420e8fd3080a013a264c717099110d61f883ed0b1e1cec750920685830b0429885130be225fc27e899e8583248416089af12f21f0421a8996858317c426f89870afa0b0226fc43112821eac2f883d30f2a137c3e884b1075e267c2be88090116253c1a08337067a251c4b2895f0c3a05e433181cd2215137e2be85f1075e1eac21882c1133e137c335898689bf0ebc4e484df09f919ae3ca85f107a61f4430e816d12fe259419b93a28c3b3b2c96f8d19096e12e4379845301ee101c06442c1875e20241c5878707e20fbc2c7886110ba207443388ff1222432444083d91fce1e649669207015e0b0450b8681140e3b7c512408b875e0e2c2dd81eb011517c64b581a50862250221ac3eb07de12642004431886a1ef4218447787d60fbc96a857b08ed10c64d7843112f117a63e38996886310c42f4859307761e241f883ef0af62174488899f240e261a2f4c5930bcb0eec32780d50bc70654300882f0e6e245c8a0857791fa4d122bac38b2535137e1c5904b07b6130c64e4435934e178c1e9857512fe10d42c884df130d10d64d384350bc6267c2be85768aeb1e1c1f883ef0aea179443088ff1112267a2f2c3ad0b2616444d78987133e22249d1890b066e1fcc4b281751fce255a2f1c96b0bbf1f340d389970baf24848a289788aef0e2c3c383f107de218443388ff25361ddc975455b87164b342ad871114ae1a2c537455b95123d9c5314537896e084a29ac593097d11b6345890288031a2c200443588da261c4d3899f086a25ac27e84df12fd13f61f583f10e2215d485a888889bf25ac4d38595086212c426f89af0f82265c2be83ad0bea1a2c4bc44df934e25ac71b886704bd10d62ca899f08621f143e689af132e164c21a897f096238dc40e81a712424cbc7b08957247a253a25fc78707e20fbc403854888db267c4d3857d0b221e1c1f883ed07de217442f88691146242427e873b135e1f144b5844f87160eb454244318a2614bc2988987133e25fc2c88431134e10d62ba8434886316441f883ed089e13f445185770861113e39d842a886b0fac1f883ef0f0e1c4444e88ae88630fbc1f886cd134e0cc43c4842b8f7a26ba20ec5a123ed0ffe1cc90d087c3074432f8240816302c40cf43d1896a038a19dc33b0bc50e0616b8379a0ae062a1bac1cd26210d962bc838086630fbc1f8885c814b0e5c052432f8dd6237c9274313866e0ccc5d5430797720cbc5ef42dd80924cec0a442d78ada0e02169c2a9258d0b0e0788298857f1a2c3f54297894249ca133cbad027e2f9a0c1c675030507ee1128766800300040fd425d80021d8a109c0010a69083e000861c830300040c040a38002028a00ac001002902a600080a88417000421541c3800210720e0c00107fd06fe0008374837b000419841b580020b5a0a6c001058503de00082be81c7000414b40c98002099a058c00101ed01ae000821280cf00040da405b80021fa2027c001029900fe00080e28053000405840218002235a00dc00100cd004e000805a800700a4000c021041206f40df80130036000404a8d9307a2032403581c303620006169806b0386008410485df038206f400083d119ba1bcc1a98ff7009e000c0d6848b074203cc1894003800201ac010820907a21f1c01f400180060004064c7c700d600fe0e187d8800300842ad806b0412070c001835305a6070401f801b037a06fc6c980c90bca177c08d918900023d1c18386d90416083c12e8994841701ac0e1802104120d4c10585e50bae1a9212ec6df0dc63eea01fc06b004208240e183530bca175c1cf83a1007e1a8c4fc8a4114861a3410740038036008410481bd037e364c2ad82d300d6070c0019189000206b41e3904100d6070c01082090ff21f5a001c00304b90b5634092c084bb01ac010820903860d4c0de81bf1b26006c8c4894d041707040de9030800700840de81bf1b2601ac0e1811b035a00840de81bf1b26006c03582090ab6070c1a991890db6004c04c841f05a60bb40e0848b1b660b541d0800304161f4c18987ab0f6e1bc4107825d1dd21d1c77742d380d6070c010820906a1083e01081bf037a3ee47aa820f1eed01ae0df8021037a03442ef82090bae199c37a81c1133a0b4c1a0843112ba01ac4b442d38026006c0108209086a025408381bf037a03442ef85d70cd6113c20f86670de61bd47a48f8f1f123e442368f8480d73fdc03541c3804208242ef806b0736070c3b28cdd0ab5082e01081bf037a3d647bd820f1f79070e1f08364828f03cc0d840c9804206fc0de80259f4e3d3c1078f7080430b744a28021037e07040e181bd004a0e6c3b2868100ae12fc1f183e9088208e437a87ce804b) (ReplayFast.packedGroup 6 0x1e7c8e7412d84a2006a00fc01f025a3db2342c6850e6635e241bc2d1181d20ce4798b8490631f9c2e64817956e175c0d88bd910620ebc40b48318f7a305a098c13105291b761c486dc905b34ac8c88d1e9033207c96a4549911e15220aec15d0017206400548098ae22022050c103014120a634f869900251dfe384814d25a21dfa410c24b2481205e96e8bf68edb1cdc3b690a32181190e32186890dd920564e683f2902335f46bd8d3e8ce317e43384365a33a415c1b24807875e4b723b9c38f03111d961d787648ce31dcc3384801a22223ba3ffc56f0b6a415491f47f9903e3fe23facd811a8a0ccc69647eb872a12fa3edcd171a2a1cf440046f99ad2359c39e8d388bef16343fa85f68d0b128497145d7982a2adc27b85d717ee1f6c5a783ad130617a415f8c110f82305c2c983ad057e15e41c585f520960f6c348868510ce3fec918924f0c4a1ae637c86b88fb724045c285e9173a45149808c108d731ae446d87da8f231e4484647e9839a3fda3b9c8d90fb503b60768772813f03b404f44bb81da12ea040c0ed01011c36076870c8fcf03b43f341e781da079a005c0ed00151f6e07688b08b9b03b42e647d981da1f6a2ebc4f7156e2f642eb87cd18221f640d28b4f247a1fa23eccf571709175e5ec84f70bae2adc5ce8bf70fb2467440e8fff0f8644c460b45d7956e13dc5ec81a5169e175c3f4c7c5182d1f660d28b4e8eef1a2c9ab4767873e3da40e6814521cd1d961d58d168ec73c8c89c8347248913de0d88c0f182a13dc3e18ab7182245145fb44f7982e305455b858b182615bc27b836517ed13de45d88bd1ff6207c8029193219222dc80a8bc7026a13dc5d947338942125c6b246ff87223f32335c2a91bfd0a360f7828d01aa35d22ebcb9d265e30422adc2c7230617722a4c53b0a861c9c8b484e70d02462a12cd2430d1e0304733835d255e096229ac86907e513f61d78ff51cf9131e0e68360826304c422642d58ade019416a8a86897f46d482a84cc89270eac45244778262108437f844d80ee05da21ac0dd103e401420ec0ed072e15f486481891ece048c01a87fe85f70eec3c48fff1ff60bec42d43f185520d1c6fc43ef8716464c7f98dbe87d7206c719435f8af60eec20a8dd527a103f6076871300c240ec07e8909024604ec3f8815d1102413440b43319056244470791730e6e054416340ed81da267c2ad833106be1ddc07685130cd612c44cf844d12d625944bc8337075205e4387892101e61edc243435f897e14d407642c191fa3b5a076c99f097e1ddc9db82c101da11343eb40ed8eee1eec4cb83eb01da12fc23b835e81db0fbc076897f07e225c21f7c3eb097e10d44bc84950b6e231c3f983f307dd0fc63bb878f066205f42c1841c87df261c4b28331089a0b040a3c1471b650d7e1c484bf0ae20fc41f7889706be14f223bc589130d0fb640e88bb11fe220497c85b487d711344b540ed897e0fac1f68645093603b4224433186622502226c44d134e0cc426384fd128206842eb444d898e1d8a198c4bf0ae21d94198844d09250cc61988766889b1e1c4d3433186621e1c23b433187de0fc425f85710b1a217c484844d06621c2480a84778eca269a226c4bf0b1a1d9409a8477134d0cc63b28733097e15c42c683ef07e2144c8508331117a217c48487d90eca15244818a671c6611345464549897e15c42c683ef07e215244138189066222f42da847112f11f663b284bf0b1a131c2b883f107de2a7c3c383970a92217c1988827121222f40c485b525f229aa3bbc4c7135d1d9e29a84be8ecb063426382c1035a1d8e3df89ae8ab7156c25f47478a26155a399c397134d131e25f857107e20fbc94188bd1222267c4ea9191130e259439983bb077225042638dcb12ad1cce25f857107e20fbc3c4858b112e267c94188bd13aa261c289872d922215ca38bc4b126e511de1f883ef08ed1bae3d081be8dc70e240ac85910e651b7e25b91ca858b0a8c19982c48d471a7c3d4465188c61a6447846218962169c28845e987564b722efcffb0ae515de2d0804f033d155e2ab8f0c8ae71ecc3d886ad0e6e15da2adc51b130d14d64bf8521133d13f64d787c3132d13de384865489bf14b40bc44db8eb2144220eced70a5a1072263c16d128112fe160898e89270fc41f7858d112d03b62db888b117d03a607680e9000510d62c483eb07e215ac2668435092622f43b584c689270fc41f785b3092622ec1ad8860839715bc0e588b689270fc41f784f306be225a21ac3f107da4e1c82c8620858310d4160896a88ef43242be8ef8886b1f2c2ef89a683d7401440f90c903d64052160c2c112f110c62ca850a885713dc707408b8afa022a200c81f026a05ca160c401132e1f04200842b05821f1c54842c1885611dc2e1840105820ebc21884931496273c544843514ea12c425f9169144216541c28650897f1e7c30d8f2b1631124e3e3842a886310ac3e38430886b147421a442b885626bc4d384930b262502249c579097d10c616084011496068c218893688ef10ac4d7847712fe25042c983890ae61e2420083f107de218440e88ff02e6130c2f48799134d11de4bf899f09fa10042f489a68863124c23b442b8346248423b82c1092625c2200c42b031a1002215c94109be068c4904401880225e421889a70b2610aa218c4310f7a)) (q (ReplayFast.packedGroup 6 0x1f3c2cf895d126614b44af495d808225724afd0ab0a3d257600681cf11ee09dc9bd88e2840f16a4487820684d3160c3a9875b105222143d48317049a006a103c411276a45f4134852d12b2198c10349598a5a24ca4a8cc591896496462b470198c2496463d4269a76a16a441c93b5021245f44a8895721c20f8420684110b5204241f080090366433430187c909620f8c1cd84e90e024d241c1826903b9255e00681cf03ba4fcc11b495188224ed41f1917d0b52147c41d84b1129e1f3c2c1895092ab1684053856692a3167424389370cf63c0249dc00d039e24ec0ee8635046d253e2cf911f129b08fc78188849293003c03f911c928f00340e78820928b22043b98c5e92870ddc12683250ea6004a103c20703b920860ee82370cb641c203fc07f0aed19a60e687da8a070c9c19286350cd20ddc158882904e910a693c88511a01104620885a90a72140c33193b5128624d421440f7890e105c32f80f68a0716a4487851f085224d42d493b522fa104441d84290356140428188b50a720e6c41087bf1281250e6a881dc92834334243844311b218c422b48218f9e032c03fd24500fd136e2ce90cd090e44bc28884db0eb6236228fc59d090e44bc8a98510885310442d48539276a0424048882111d110462d4890f0a3e4ed449987c90f8645f468c8411008201bc04b86630a1e4c448088452882302bc2088d6127123e9431e858b085216d49a188bc8a3f042428f8091126616a449fc0f90355147e9da89330f9235843e193891f4a18f428f83b91db61ab4243441188aa116c0268661082124f60b38652826709dc13c81cd03a20ddc04188c9026524ee838888492671674243848511fa118c499493983d219d435087bf0db1221611f8885046d24de11f82370c16237213ec27d09d124d62ce848508ca4b82499c63721b5048609084e48197161406590e1235d24c62cf92b511ed21ee429887b04e924be93e8278887b3e947cc843d1d5d10ee7d2843b1f4d24b630688e29257114c22d804725f924a68ea8f40924b4dc477f49218b42040c61e88e8923f01d4036823e814f16840cf816b012e15dc05381089237073c11c4919809a101c4714207840e08fa487cdb30355081e2ce8459202212c48fb820702f123e60cb81aa91e315c446948ef994a32c41b28cae91d70ddc12593dc907306ac1f18c7682ff05fc41c48e983560f8c2bb48e3a30a09da46fc1cd239e40ca46dc5a1033e05ac46d823f0472073c04b48db8b424fb2100cb590bee2e9a0ffd253242207fc10091c28a3f2e6c28f8b968307234413c81830d41236633d86d891af2d0421c8b5291ab4f1c3d68c390bee324a469cb5d0bee2cf2468c2790c2209ca467c58b16b1157e2af93610705158e2b19344919312dc9b092c3002523160b38083063522c62508497196d197e32f936c81f72f4407d8c0c915f125421c414d890e433422286d1029a070c36f88289147114c023845a913f0b943d080d2913b0e7c0e6834725ca3cec309461983b2197430c489580f6475407c4613873e40aa2f9c4090c2617ca2a0c5410999222e388904a910f1d6428648858c1619923bec2490ef921f632f86f690f7012c87148779802062c5de4875896e082a07cc59d0c3a013c07c8c3c8ca30e8c2c184b10b3a1d3c3aa87b710521944432c01b0f51217e5968b2708722bc2420caed163a10e458b483f82fe379a12dc25b1569124e1c2849285e33e0c1788fc8907b0ddc051427b83ae4b9413d462b8b1a18aa21dc43b1f3118b67ed8f811d7618b47e244db8b3e136a416c4a1092e2fea183c3071059129625084a4860f0c1c5e6833d17510cae0cc832a906f09e413b824b03b2075c009804f096e1442416c307177d20465638e4f15850c4e4088ab4860f0c4c183432b85520caa408c521157915ae2b7856b165510de154875b0859044e08985b688673b1c21b84331fa102b60b5804f010602b2406c0c909723b2a02ac1cf00a91fd625c851081630f2c05847338b6e203408a45eba25e17aa37cc4b70e0d17ae76585110a261cdc2f5468581ce3b2a31ecc290a4230322b9c52d0ae510a66b08c0b179e10a461345fba422080431e4343964612545994049902e175c3e58c0f156e205c2eb87bf0f9201245c28343094235f425185fa868749cc166c58b182d012640b83e9009200cc2eb87bf0f962adc6078c1717660e045fb4049902e175c3e587c90f7e2adc0248c0f0d0a15c43998c1707022eca024cab7102e175c3e587bf0f9220f4024883b03560fa41f1839d0f1a0aa41ff824b27ba0d0c39b82cd058d0d0e15482511dde26f419082cd837e075c91987a08093175c40b87c90f7e1f2c55b8049181e1a142b88733059a0b5c60b42cd917622f47fd881f031620b46964049956e175c40b86f90e961f2c3df876110760fa41f1839d0f1a01243ed8271039a200c134916903fe0e0c29988371ee60b347da8f8b1f6e3c4c1a18eb08093205c2eb87cb0e9606ac1f182dd0092050c0bb80e28fb7098c8fd82e68df31f243df87cb0df2303c41e86850ae21d8477792c510221f6c21c87f4907b358c342857101721cca37cc7cb0f921a143df8761016e15c437c872722d21a0439980b91dde4b1477688110fb61dac4708d808e6735946b484391a1d1be63b08533106e3b9c7db80b90df109460e6903304ee) (q (ReplayFast.packedGroup 6 0x181430588c104ee202c057811081ff404448c908721cd029e9da83e900ea167400b839b0b524334243912f0212029c10e86f311ea22a431886fb01fe072430587a90f6e14449538211041a128424b84a51ade1c4c69440a780ea16742428465276a04241f18017073616a405380ff0f9206cc9a4845708b60134289852d0aee0c6c24b8cbb197a325c2f68cb281ff44bc2e4859d0f9e24cc2968940814f01d424386ad0b3a121423293b502120f8c00b87c3126622c428985b711e223042bb87ef16de0134439845680eb4ed42ac87c90202005c0538501276a15643e480ff07d2026c2ce807504221d6a1ffd1eb073623ec98e807307fe4d2c87c92048a034ed42ac80ff002e029c04d87c90b3a16a41f481970a021d6e9df86538b6e22ec7fd862196de2d742ea8b748ab34e242d493b5002e029c04d80ff0f9e06cc2ce83e90ab20c6c1088075833201d4887455987d216742d48197064214061088433a6724a0207fd3b5002e026c3df8017014e0bc49da87c30cda03fc2ac83e91d4903fe00b80a705e24ed41f480ff042223c2178c19927ad03fe1f487c3032e03fc17882110332391a178c5a9277e16dc45e881f0866221c0ff82f0886719b42ce8539096218843db8b371fda083c28090f30c1a183c2748433026a1dd4652450199a2467465b42f1910e3cdc1788b60882336cc97b8576814f005c04d80a686374f1c2b8831b0b6a22f4802841124b232442fb8c36882332242fb8c2c86432dcc5ba836516cd029e2d48321276a005c0539397269208761f48ea5121e07fa053c321276a0fa47c480a7043a4d247d340a786424d2400b857111a604249da83210f921f0c1f1859d002e23bc2428433009a029a190c101002e19b49da83e907c60c842d487cf0356042400485a902fa0f946d981ff1d4a4efc7d285b70a72140445d85831ff625540268433195a32c48c88c9a8643040400b866d276a0fa47d38f890642087610e8eae86434ed400b87bf11e215c408480af0cda4ed41f1859d277e16dc45e8485111e117c053804d086632ac657877719490c6e64785f7186909a60e79320805720a43e740178b5206ac2d4801700564ed41f1917d0b42065c18d826906ea038e04893b50b420e6c07184b9055e144419087530eb6089403390e686eb01b404b81cf008209dc34d841084d34ed418d87c90f86005c0cb85a10b5200ac03683e322fa194c33180910b42038c30e84b90a2614b428885710e6e0dd4134858b1e6221441aa83b51a06342425f8d0a84d315c4600849704d1194e04b81cf008209dc37a931125010c6e00b8197276a16a441d802b00da0f8c8be839b0636146418bc317012d17be3ad8326862f14642d080e309720abc3298ecb0a2243c419088b50a5a0c5c3e7814b11d6094228cc1cf008209cc13b837721e20c843e781f70d3e250a18dc02b0b524ed48be80170b42065c0f4809107c6038c25c8ecb0a22144c228873722a64c447f68571039a0744107831b07c3128424b84a51a7a49e46b8431b8ae209a62db88bd103e21dc7988851076a2e4a0f4c06d012e073c020827703d209a4987928084d3246c3379280826716741f0883b00120c6c208402b8b5206ac2d493b522fa005c0158269032e04cc296861c8a0730ac5de903b185104ce00b8197276a16848be85a9005609a41f0813308234a043a9875b041504ce00b93b522fa16a4015826912ae438c3e485710f864e240cb85a110760f8c1cd80ff03664a0439b874d047e1bd432c8133026a10442c585b5117622f47fd881f0f620d540c3441198562ef480e8c2884d306ac103c4b1032e14640cb85a110760f8c1cd8009014610441348503040d09a6004875904d21f3a208c19707c60e6c0ee823f039e07440fb90e312861e4413c83171052081e31087ce8147081c940402b8056005c9da83e322fa0e6c2d4883b08220f84331891f03ba08fc01685ef063607dc4a187910706019c15780a28bdf4ed401584110cc60774808917d047e005c48f93c8882316a40158017276a45f420881ab002320ec0b685a107c603fc00280e30972194c7658511029622d43a98f23039210da002c16d0b420f8c1cd8011039e077411b865b0cc2250c05187911052001495b87ce882316a40d593b522fa00ac00b88fb04fb16844a383e301c603fc25c88210a2207340e8874d22a6052c11f92551fda149a015c009002e45f49da85a9107614e4015827d03560f841cd831b08222032231c6f50cb2250c13c4411839e0774765865910e90c6e0398197214e4d2c18d86f5047d09f69da802b0b5214e441d801707c645f41cd88fb12ae20341f081b31d9623242af8659123e429a015c5a90a72005c8be93b509da040413e82ed11f23cbc00381ab21c6221c3e782510296194c06440078412095401581cf23d6077411b8f4f031a18d433285ef000e42b213ec8fb0a1a081e3a6823f0c66221200bc0171b663d1200bd3b50b5220e420885a9276a45f4103827d002e14b403790ab230e073c8b28276802f005c048893e802f0f8c2318097002e23a2231c4b1039e01040d582770dea236a13ec207082216a44b189330b3a20ec2c1878d0962159c29684b112be118c0e78041008e010c13e827692d3459c7af87a889c7011c02184e292c7081c20893b522fa16a44b1496580de47da4b1c39b07c6) (ReplayFast.packedGroup 6 0x4ed400283e907c616a441d817f03321f3c085878d063624ca085c78d0b3a0e6c75290fd268a121c59b855d07fe042c28841998b3a00140f481ff256e066431c92a700a507a69da87bf0b3a05fc065801707c60fa400285a903d2081c228821d044b014c106cecd01a1081e10e893283d33a9478186670c1607243038abd160608320bfc017000a2a92065c017062616a49da83e9000a19b404d85391f622a92055c3b915d5028e359864880ff2c3459a9279166501b63c98c72805b167c4a640078b92001a008d0811c3a09d2002c5a9000a06aa006c4870c72001e2ce8487219a44bc46c4005a76a0e6c2d4817d078201fc016834902da0014003806d062d001e0028017276a00b42b8816d069201fc2d4820700220c4c29c840b02023f5c443884110be0fec5594005805a05b49da834905da01fc1e0817d002e0e6c27685a9001a1464002820713c6040429c80071e6d00b603f93b5078216840be8209002e0e6c2d4917d032e15c406590e3014601b404b841f03d209e413988d12066157c016826f044a09f43df87a50ace02ac00185230a2205fc189825b0e6e0ad41a182dd10a249e457542dd966a125459242b59e123c6c78c91971e1d09f635085e10cee0ad441f85230b0907a6036809706ee020c29184b924aa1444765814b0e9a114495d40a38b524ed42d0807f22fa065c051820704f9032e065809103d1032e4a380a280ff4ed42d4807f0b4236cc1f483e111d20f040cf816502fa0e6c06587bf088202b42328f0d0896454416e866905690f861cd82690a3d032e1e085a1033e0fa46d9817d07361f3c3c7838307c223a405684651e1a1b4449c8acd0abe032c49a8959129d0f86134894880ff4ed41e085a1033e05ac0b283e9073616a4126808300fe1efc1f0451f928e24ea1f0c1cf0a3e08dc02083e104ed147e780848687c3246c1f0848680ff16840cf816502d6020c1258db30f9e257403f45018a262a1a26dc1130cc9129e2ce89bd229d0f8633a86310dde1b62190c60d05d10b9e2d492810a0e0544289844683fb2edc5e582c5180d07762cf87b70a2100ae1f48db302da07740fe8067005507f60fe85ee83bb09241cd887a80e701cc83740178b5206ac00b93b507d200cc2d4883b05ce16741df824907364c04492810326e2372c2ff87cf0abe0594356878d08820c6486584a702f2144c2b883e10b3a0e6c86684850f5211943408577039e02440ee863f0b6e22f4460881f0fde1b9419044a7802e372c0b29371276a0fa401983bf049216a441d82e726021f3c22082b50ba60e6c2ff892511ba24840e7826903b90b9e00b82490b52232c0d54121896204840bc420185ce0802225c78d089512963ac85dc8897160c76b442996ce2dbc8a28b72822f3c0c08b432197f621dc1c08bb685e330a45d1843918410b9e29093ad0bee2e6a100d3ad0bee2e8a0c1cb7323622da2056c3e502ca15dc23280ac82570fa44df8c450255045e33381138c0a488a085c63321b21a8c33340ff89d6200c17340a78b3e4ada03ac45b08aa182447a40538b92044a00bc075002e4ed41cd85a9014e03fc029806d26a6200c037837f04e5014e9da80530f921f0c05383e300ea167400b8487225e4d2435686f1022e060c289852d07ca14446b087370216125c1008d11241631b2100ca8710a20eec628410b8b6e22ec7fd8569040101be03683e307d20e6c41d810b0636200c1ff845104e603441bb805c80a716a49da801700ea029c07f882d07d201bc10e87cf0f1a01b41f4880306361144029421d85e21e3c03683e910060c6c22880d080df1724499845100a6200c037811389b6147a07fd3b501fe1f243e18017064103fe00b88b10226029c07f93b500ea005c2d487cf0f1a0874228831b80da0f8c41d83ff0216200c96f850d1c4609da10ec0a701fe01d400b806d276a0f8c04a91eb043a24aa089c0a701fe01b49da83e30b3a01d400b81131e06199c302860b021609da089c06d01aa01e404a91eb1256144c08940ff814e4ed41f180750b3a005c243912f0d5a03fc3e193490de215c408b851303060f9428893c70e6e16cc45d8ffb11aa1eb424b8cbc830745ac4568f40822f24a468c40ff802e24cc45885130b6e22ec7fd8621002e01d44588933014e1144296912f090e4ed41f4859d07361efc3db851122d63d042538183008a098c5b886a71f5d029e9da83e307d201d400b85a9014e03fc18d844b0f9206cc08b849702561bcc32e865704164d142b2855d0ac616749da83ff0a464b7c2888d6118022ff428987370ea610a21ffc19707fd04ae1f48457110604aa225c0ff014e4ed41f48075002e20b408bc211137e115c22d811700a50c6e07f80a7276a0f8c1f480750b3a005c3e187bf05e204241088ea50a5a3c0c33386070c16083424b84a11ade12943888d5e81ff029c9da8075002e16a407f844b0f9206cc18d84971976325c6468cbd197249641c8858b077223fc25f8ffb0ae632ca18dc5a903661f2418d81970a4618742898b7316ea2da42f68b5e889703fc0538075002e22c47a281970a02112c10e84548897112c30488f525bd140622d821d8a26194a07fd3b5002e1f0c45880170ae203fc46941098b3a116c22a8f03230103fe9da87bf0f86029c06a83e300ea167400b839b032e148c07f845508ae144c78186670b6e)))) (q (q (ReplayFast.packedGroup 6 0x95e2d487d2843b1ffc91f86930a864632084c0970b521f5c07bc6c51b75025e07b8109012e4ed40798db30a9e2e9c0a6cba3172615c439e8b1282972af455680e3154d03de9da8097021203dc16c81338296300207bc0f31b66042404b83a3075615c41c4814d0d3a095c6008bd118520cdc09984810b064ffc05787a9069a047c13b871d149e03dc441414d8b521f52099c3f310ce21bc7fd8893232218f42db410982124ed40798db3012e04cc5bb8b99277a2e4a099c0f31b660f3c09980ad17462e4c1f9886910de207c4498ff10b6e04d42928521172e2e6c86685f082134ed404b810901e636cc3dd8389029a21bc44985b70a2624ca0a6c3ab03320f645bd83371715042607981091b6605f4225865111fa144c0a685b7060e04ba084c0f3079e04cc056861f1b660eac3dd838904b604d41038307069a0f6410e886f112616dc2898adf04ce023c084425b8756086a04bc097172908e62c58233903616d204bc20d276a03cc6d98bd517c615b41dc8096841b08345ca422d8c1e1a92103c133079e03cc05681d7040d08363dd8bd517ba0834112c8f316f908361e785a1276a04cc079861f1b6602b488f8bbf041a0c1c1a6821d24562d8a10ec08d1291083609983cf01e602b41d181d704e609dc126869f041e1e7c86086df0425081e1d1827304ee0ddc3cf82e88407162c3ff41e98d261e2a0e4cb770c5e2e920cfcba508da2e820ccc3ab1aed05fe7338b7682971af45c74133879e031c06281190aed04ae049876281f31a3c37440e3866e46447f9838707ad032e0148278819303cc07c93491145026e2c58232812f2c4c5df873d17bd02165c5919116f501be4808c2a80870cdc5c94041957e2b0455388cd156500ae365919f0385005e83886c1090d003e01883bf073609243c8802a800b003c00285a9260206aa007c00f276a00141df82490b52005c0198345069641ac3e7878d0aa61a0402b9029059213d2018c05713ca0daa00bc0050b524ed400781ab09620efc124839b02fa249408191a31b9617fc1f486d50d9e1f3c225801b0b0611943d480c30aee1a7c29681cf04d21994120400fa76a00141248017006200cc1a2834b062641ac3618b1f001e010456040318b5200c40d54041898a0212018c017062600c400293710bfe15c407186ad001e16dc1fb88bd15f64c8c5854031a76a00141248017119648bc0ba87bf06262af406a8b03157600c424a8ab2806315ac2db88bd200a0324315835507661e645874021957a49e4556400580de00c402084b1276a00141cd859d00f6010c296852302f2259488786f10de61b0435d86192696114c00990cd00421d4c83684e480874ccc04d81cd0696010c04b8071269208e2055d005019501be0188041276a001403d806f0a5a0032037c3c1013607341a5804307a205ac04b400d896201ec44a80f90de60032018cf45008201bc0b685230b524ed41cd80050082168403783e9015636cc0b680170f921f0c560857113c610cc193873710a200c457a8af70e262ba2055c16d0a4636cc0b685a106ea04ca037d3b5000a01041e080ab00de042e296852311f64d24495406fa76a0f04055806f000a0d3c00b87c30ae2278c04d8b0704222a92055c10b002e4ed400287c3158202ac2b88a871e621cdc02084b109be1ab42d485a1090e065c940410ba76a00148be80170a26278c07c809112ad03fe39b8b1281c72ce45968b05058a2c42055c3b5015501be929806e810b2b2493c8ac4808316a40d593b5078216840be8085008200143e4801707360fa455280ff0dea072422e80e3275e188c541872b25860e0c25b824b0a2220dc629804e81c74ed40028041010a0fa41e085a101c601ea07fd3b507d20f04002807b267e16840cf806f0419038e98c80fe819320445654085a76a00143e48017025501060208f44806321440188af680834ed4002810b0f9216a402085390cc602142d0801707d204ac03d809101c6105c987848711f61fd406440e3a76a0f04002816d01c504ae3538abd04b6052c5818f16810b107c9da801709da0824189856b07d208e40e68ac10d4e2af412d814b160649e478880851e3901069da87c9002e0fa409581cd00f60104038822d112a025c021c04304c64d02020c017276a1f24095807b07d205fc32f86f50cb2082c25b92e50c2601040698eca82570c4c095417f86260fa411c81cd02571a9c55e825b02962c0c78f410ba76a1f0c002407f849a2192007c34305ba49e403f84951611003659b84e2800b00149da85a9001a003c258883b07c604143e7878d0b0601b4780810b0a4614b483981788217167441d848707fe10ca082c1ff0b3a4adc31c92a703b9032e8ff87f8801f00342d493b507d2001400b859d001e032c0858ea501a2026c0828802821720ec3e7878d07c619b4291852d07fe24ca065cad7159e2b5456d80958ada22ba007c59d276a0f8c1f4809501963a9404d800f020b14b44b240cb8b3a19b478186670a4614b40e481130806181c30184e6812b005c552406f9b664c34208400f9006462408b80d0801b0014037800d00e2080c04a8639001e121c83a84a70209003603785a903321f3c3c680cb02fe20ec9da83e3000a00341ff812a801b20ec006406f8b5206643e7878d02fe032c41d93b507c60fa4002810b03d21144037822483d3) (ReplayFast.packedGroup 6 0x1f240054101972e14945d1406d903616ca005c06d067615b40058513062a12c40fe810105ba0bc61dc8b130b3a1cdc283410182022e5a16ecbf302031494178400b85ba01b4005810108a10b76036800b02020b742db88bd103e001406786a906fd0b76036800b020216dc45e881f000a15b416e43178b5214e47d2400b80da07f42b6800b0056068418b8b530b1616cc185c30b11750c5e2b681a108720c5a0edc029105209e413b824d0106076c00943178ada135c5a0400b86762e9c612833b00da0fec18b802b03420e74276800a85cf0edc17342f59cce339a005c3fb0b6e22fc3f688c10fde22f440f85830ada2fcc1788b59135619141db92a1088e037c06e8c750d021ea48b48709177a1dec3c1877313a602f417a813700150fee24784951ab10c5e19d8c250b6e22f440f806d0b5214e401581a10b3a0cec2b68bf305e22d645d38c0d0c8a16341db92a118120fac8f7831707f603540a88bbd0d0a17cc94090ff0cde3f72225d3ed1d950b7621c817e859f49ac93988230a86224423d868f184901b601587c900d90836289863d0bca4eb20f4ce67189101b60f4830f059e15b42c585b511760c2c0f48005098607a4002802b05ba144c036820c86173fec7ff859d061645cc2258e0e89af162c2da88bb1ffe16741858c4122e6112e2ae879685bb15b4167858b0b6a22f440f81e9000a05fc2b682cf0772214476d87370d5a0b721bfce6715c10b762ce8487268a15740cb8510859f0cec0f484d7092e0b72036c4b102f2148c2c1839d0f1a05f41e0816502da112c036846504a6013c1c1840506fe47cc16784e089af07a4228c00506761144240c0cf1dc907a619d802b0342120426f849509ae144c0f4800689bf162c0d0856d0b6a22ec1f088d683d303540f483b9077631520f4c51303d1135e24a858b034215b42d988bb07c22d4a261c56d0b1616d445e881f094e10e41f58c3a894f399c62144818676120424dc4951849120601581a1067615b424085230a5a054449980d527ce2d62240c33b174e0cec01581a10ada18f45ac8375876e0dd222bc03f2395114605c80c115cd0f761dc8b4086ff160c2f8433b8f7e00aa18acadf17de14845f3430f892a125c55d420d841a2e6c2908ba2841b08342908c2111e62e2a106cc0711e62e0a064c5130bbd00ae106802b01920e242b88bff17320c3c600831516961cd42058e190a26207c3cc81870e12130c09a8bf509ce1c5c476908110ce06641b08b80862b00ac06493b5061e30042c5820d17fe03cc6d98bc307de2ff2187c30f0b520f740d6430f80560b162d487d680a301444b442b587661b8a12dc69b10f908a61e9833a83370c549bc4181800a01220a7c229061d042608392ee81c70dfc0cd4097873e0602015c0c917fa025c10680c900562f945a585250ae20e2439a409781c600ac064820d012e1eec5f28bfd180212742928ab301e636cc5e18337029d038e04b80c9005601365f2849b17f500ae064820d00562d2c5fe8b99075616342b883890a7a0f6c290886717ea3ffc084402b841a03245fe8b9900561eec600804d000a2e040718199178621bc0b688930a463d2c5fa404d8f7630042b8804c805708340648bfd1732025c5fd84a1156603cc6d98bc304b60fcc09a88671ff61754600802b12662ebc29682c517e908b62e2840a83fb12542478bec83d32d4c612858d0bc5001e24380070c6e143a0e1c3a9179500ae079861f0b3a1214232804f011e121c3688445219a081c01581c3045a115a084c1090b71032606488aa8297301c084c1510a4503262b68097092e123c106810901920f740a5858b03d203cc0268db317de2fc41f78bc083d3001455f8aa703d22aa2026c3af0b3a03cc24384850bd61ab4232804f150e023c2898455009a047a0a5cc2b18522b040798db317a2171429a40c98212025c24b848f041a1eec0648ab117de2fcc0798db30f0a2f0207dcff323210326084856d012e125c10680fb0b1603245d18aa901e636cc2438b930d5a0e2419b8cbe8193162c1d780c9000a2a9c0a5838702da14f4291831281f71eec5d38ac101e636cc866848702661aec36083a30d3a070c3d48bbd0e12006c07d4109812e125424b848f041a2aec5d08bed01e636cc5e581091846104415a410981e636cc5e58ba11842083408483f304b6219c09a8ffb23223094103895903f910ce1d583af1a21105e2b8838909e510462e2886888171634488882b117a383c9279173124e16cc39b86ad02a203543a3420d97aa025c106848f17a50f861dd83e087bb03dc9da420d841a353404b8bd517c20d0c24b8aaf172a2f7c2e289111056102c5a383dd0b1a0edc36292cf0329102e07b80f317c636cc8c88bbe87ff0e5c26b88bc841b083445543e18b3a3ffc7fd8195032603540a88487225e1ab43da851087bb2e545a38be3077223b49c883d7a5420b261648a86841b2f5404b820d07ae123c24b856d172a2f8c5578bd301930ee407984870d5a1404064420d841a22aa1ebc343012d0dd660492a102a20354029434397aa12545ee431b9cce2e3a18bcb8908722e3a164c6ad259d0ad67f383dd066e309a13ec123013d07a61d581e884d31a2c3c54267873e0d8413380aa812f025c455420395ba2bbc1018af8812f025c9da4267839a0d42084cbfb0d7a2e2204bc109012e)) (q (ReplayFast.packedGroup 6 0x16dc45e900516ae0e5c7b38b52805b00b42b6858d0b6a22f480280170016067a016c02d0ada16342da88bb1ffe0edc31580d5032600f60a8807a805b005c2b68374802f002c0158017005a017200bc02b001600b42b68017007a06843e18b58807b144c2c583b90b6a177c45d40178056002c01680cb0b6e22ec7fd802b00160024016858b07721ecc35680170342162c2db88bb1ff60ee43d986ad0ada2c4c39b802d007a05bc0b383e900ce15cc2c585b711763fec3d986ad0ada2c4c45e9005103e13b40128b570d4e25142438361072e240c075811b21120b5423991330cc64a9c316403d8b3a453a016c03d007600b4289856d0b1a16d445d8ffb1ffe45cc70781510e6e1432016c03d005a00ee3e18ba6805b00f4038856d0b1a16d445d8ffb1c1e1cdc7ff917302a2249c06a83bb007a22f4163881f174a0e5c440802d06c20b54057803b023d00f62b6858d0b6a22ec7ff83b70c56064c06a8151007a01ee2898d1880bb06845a0402596ae48fc59f4009804a15b401587c3001218a42c585b5117601ec0d0805c80f718a418a85130e2d0026004802b004a1f0c005808d00f6026c0d08c5a813715b40d08c4d0136315a03dc02b00160094004807b011a032e06581a1073216dc45e881f0f8631f40f483e90155032e2db88bd200a1f0c281407b811a15b41dc8a870d5a005e065807b24ca046c00b80d08197032c0d08b56819715b41dc8a870d5a214439b85b7117a401491f81a107ce0fa480a8397167e1c2403282d524ca1a04065825b0cb2082c83882b30df220f406840cb84a607fc068811b042102363e1803d174e00f4038c3bb029900f62db88bd200a1f0c01e83e707d2140c6159005247e02ac5c7403d8ada0edc164862a801300ac01287c30ada06840048513020218a42c583b9162616d439b88bb007a01765aa8525169100f67ff917302a21432004c0e50b6e22f440f802b034200943e1800b001200f402e8399068a0414033c56d07722a1c35691d100f501762db88bd200a06843e1856d16ae48fc59f8701072e0e6c42883b9150e1cdc356926507d20b5437a892f253a477a01ec00901ca16dc45e9005005600943e1800b0ada4fac0a8803d0a060c2c2db403d877a0d14154931f00ba01c403d400981ca16dc45e9005005606841de80250f86002c2b6834900ce03e45ab923f202a1c2459f839b0e02002442883b9150e1cdc065816f02ce0974014803d0336231437c92c3011a073c0f68240807b477c13c86f500aa00f411f40cb864a0c9c1bb82af056207dc0fa80ca81f30d2440f81a10f860e6407c810583d202ac63e40f9877a0d242b6885107722a1c39b86ad0bba3c940fa81670b3a01ec046811b2256000a033c02b00160094072856d27d6054407c85b7117a40143e1850300560f9c005802501ca15b49f5815101f20edc31585b711760d247fd8893117a0ef43c4924f1ad61e04356828305420abc15881f703ea0d8c082825b00ce00a423186f6820b207c7338397071e338207cc349077a16a41cc82a9263e01ec0fd82e105c646547d240e58056068401287c300560fa42db88bd200a002c0158ba701ca16342db88bd103e22ec7fd802b077a002c2d483bb1c1e35ac3c0873703361434940802d0a7215542a58ba515a60d84864870921024d92072c95118b20e6433540cb80ce032a016c5b7117a207c0bf4025801615b401585a90f9e00942898315005a19b49df81050bf603940a881a101f103962cf913d0f6e0392082c4b10b3e1d64283402d804a002c01640f981f214945a485e7178103e65aa85e7179900b62d48513062a00ac080802d0b521f3c3db859f0a26476c18a402d89621f3c1e180a712620fa4016811b01a33eac02ac48d1e09009601581a101a2015418b800b00560fa42d487cf096203e42fd82dd0b521f3c3db866d0962167c08280250422011419481dc820b12c42db88bd200a15b4173820e81f316a43e787b70d5a16dc45e900507860cec0cf810507d216dc45e90050ada0c9c8ef832302a205bc0b3836727d603e4107802904e60844933827886770f0c19d42eb8c724a9a107cc3708da30ca068c5a900161f3c0158055014e17ec33685b7117a40142b6820f04a60d3c068425396e22d7c45b8b72841f16a400587cf062e00ac1f483c30b3e1ee425892651f4a14147f68b37090612d410784650e5226d400140e587d203460688ea5008a499404c4055805606840158317096216dc45e90050b52002c3e7859f001215b4129819f1f4a0fec35687b705ce03e45ab90150e120fa41cd84b103ba0f0c2cf82eb08fe03bc01e811910b200b44a7856701ca2314268805485d70f0c25881dd0da2167c866848508ca0bac49c894f223a04743558277210213a2175c16f02ce00a4175800287f70f0c2cf80a724ca23dc24383e9023600b2175c08d023d094e0158317096216a400587cf0786167c004839906963e941fd86cb03ba0bac043811b011a172424284650006103c9b38252888f073401492e5125a237a175c3fb07860d2c1cc859f005a253c0cd807702ce111c23f80eb10b2000c26582ea888f121408f8465005226ca1fdc3c30696167c053926511ee474401640f98b6e23043f788bd103e129c07c8b3e86ff1a2c3478b8c867712941a28f250da24a9a16ec5b7117a40140cf400b8056) (q (ReplayFast.packedGroup 6 0x2e0d087c90f86005c6008bfd002e2d2c1dd858d17fe15c400485b5162622f439e9005178649645d788bd11760d1492e800b18d5019e1e580f118ee05ac0b28db3049200a405683a320ca1b0a00bc017001201ec033928d061d019e00b800902ce026c03d8067020a02ec2b682cf013601ec03381050b1649ca082cabb020a2b0204dc01700124dc403d80050ada2dec5c783b516261cf45c540678012005c03d816f033602ec03385a903621f24523809a833715b411c8ac082df4dc40028aa7171e0b5c45d8ffb010901ee00b8009079603c46d98c77034205940b5807b091e12540b7809d01f20d0c0688c250386007440e858b0f4d05be07883cb26022fb412480290296081203dc01700120f2c0788c7702d605940a881a11b6615b404e816f00f615b40cd81dd103616d42c58259184907765bd8b8f07120ea41fb87890b162ca435685b5053622f446382430fe61f84177802683372f8c5be810517b905be916906102de1ab45f183f7177d05be12490610052081414a86ad2066078c6838bbd0b362f420b3c6d70206121a0a6c4070122198422c414b8126047a09dc38724860d74006410b9cce2cfa00bc5a9002e06aa064c7bf16ad005e004807b01922d642c58017000a2a8c59f8101892e49ca00bc0c916b2002404e8101002e032459f80c916a604162c583ea802f2d645aa801711763fec8c8805f16890406064809d16a612545ab868b16ae2d642c580a481933d1407c80c881ff2f7461083f3179503e603d800881cb399c5c540d19cce2e22064c0c91155032e61192cd17b903260648f450b1a032c6128e33117a207c18d800904920e6c2c680cb184a38cc45e9005103e12541df856d08da30ac02f8bd10766179c315815101aa034425b80e50dfa1c0c91b844081cb167428840d1884243bc31c824907360efc2df8829015e1dcc5de85530065032e06588bb001222f440f83bf265609247fd8fff124e45cc083856d04fe399c707873702a2252c04282c716f21dcc4e9813b026e027a065c58d0ada00242d9851301ea193a064cf45013b0174004409b8ada08ca046c3c521a101ce2759120802f15b403980170b16125463c407b8dae0072039ce3316a501c624a868f2401017e07a800080bb03d48e3403d872e15b41f6402b877e09249304015892a125c579400d9cce0304180400980122e642b8800d000a00240158ab3170200545fd8529180200ee7ab805c802b00240068005156600ac3e18c0107722e042c5926b24ea032440e400d80122e642b8802b034200245a5803b005606842ce800d001216341db8c0117f61e3c1e18bfd007a144c292852117ca2fd425887bf0a46141c5ff81510eb21d3c3aa8193223a20ac8029259021e2ebc00a8b80807b00ac01d8009180200f402ec7bf17fd00f62c685b3117a401440f939b01be03749f58009001a2fec4ba8107021e107200ac03d01d603bc039801504ba10b4201872909cd00f62ce84b10a0e1d3c24390cd0426100c39484e0807715c401581a100122d2c006800917f6175448b882f112600f2006c02b0f860024600800d005600243e48bfe801b00ac004856f03422ff45a5840b103e401492c8baf0ade432480a91b1026a1c245fa865511da2f0c04e8be480170e641a2866a8013003401d8009092e002c02e403d8b1a0edc0ca81930b66035401e404180f60f5a01dc009092e0104006c009092a00345d0800d005600ec015800b001200340d08b4100e22e92006c00d00121254005802b1846068424a8b53092a16341db81fd184217141cb882b097e052c0c9400d8056002c004848f0ada003402f87c31855017e0d0805f16ae2fc403dc58b0f5601ea02fcb5707720f5a006c05f034200342d587c316b218a431e83b70a4617140a89328801b1f0c5ac856d0b1a003202fc05f0a260ee42c585c50e5901ee476820c80e315b4116405f8b1615b4006c3ff0b650026005800d00be002405d8ba500cf15b410e400980be0034004800b0c5e2bda02fc00d001200145bb400d80160024006805f00ce495c4798c2280cf017c0028b8d228a2e2202fc04100bb18bc55f4041800a2a9a006c00d005600ec0068009000a002c3d5858b008201743ff8ba480bb0d9466d404184062bda016ce67154d00360048005001615b401585a90b3a1f0c016805d0782010402f80670c5218f429184b1089605b447c850907d24d24085800d03c2030a033c56d07720b5c58988bb117a230439b8ffb103e202c038926b0109017e2ce8313158212c41dc80ff0a0d010602e802b0f860024005804080bb00b401587c3001215b402e805f040217dc25882f116b1017e4f18313154623b4560405d80561f0c0048005001615b402e85f700be2cfa016c02b0f8600240058513005a01062db88bd103e00142b6804100ce49ac7ba40678b6e230440588bd103e15b4428873700e249ac033407182da36cc16380d5212601c41c08ce080e3207c8ce40678ada0d94672927919f90106002804080bf495c5ab405d801200140058040805b00247a24017919e16d2004c05f005a005c004800b005601740d085130ada4eb42588b5316ae11b41cb868b120e24247e6817911221fc42a190c908ea04d41fc927f09ce43ec59b405f805a005c005802b0342017c3ac805d0a2616b49d6405d8056068401680170016) (ReplayFast.packedGroup 6 0x15fc29885910242305204bcbff0af60e241d68c2707b621a440f8187026a0624057886d0fde219c7ff83c90b3238ec2e185c11f4a025c0658bbb23de302c0938c150b2214740ca8bf101aa052a093c78f0eb20b0204bcc2316e6191c81e8fa70d5a044c9a6405997c201641208c2317c22ffc04b80db971a0dfc09d409797c22f3c1d48389012e0f6c4338fff204a30545ff857b17c20e245e783a907b621a440f8187026a062405780db177647bc605857f0a56048206dcbe1179e309c19b8ba501962dcc0ff83512455032e1cf81cd20664b9447183770641025e5f0922d00b32f3c1d4820d17fd00b63eb81e50fa21e3c01680cb17f6036c5fe8233075a049c1d68975071615f40e98baf05520e7c04b8b991fce219c434886d11163ffc40f8dff02ca21145fa8187065a0d1c0e281eb16ce2fdc32385910442064c0ca805904b7048c25d4097873e243404b8869065a15d206dc23317860ea406d8127970215f452c40db8afa2f0c1c58bfd1b7e074c143886881971f440f2802d01b6032c093825a85670cf45c8425b834618bc59f4127a45a049c6108ba116a60eac12d8bb7051b1c4c19e81de84b70eac154820110d20a32093c38b1ece242c3f98fe704b9032e2bc83ad01960afc34a8b8881970eb42bc838b0f0e096c4c98c2103a62edc154828d10ce21a47ff881f200a061c0c480cb236a11ac60381eb182216444308193032a049c0ab84ba851b0e7c1c583d907ea0cb45b78e75039a172a06dc7d103ca00b406d821117960ea461080ff066e21a415a93a3182207ac60341758c5e2e2206dc57907163d9c484890b0fe21fcc7f380db02ea09760d18b4082eb068c5a283a9238235dc19a9107167e2cf41cf81cd2492421206dc90b0fe61352016c38b005a2fec559828d17fa05d45cc8fe70756219c4348fff200a46d45fa80db169609745fe82010565036e06d92b3031e2fdc0a88759086105d6016828d17f62acc12e8bfd0f1e05d45a5817d20420ace3668bae82eb05d45fb859120060354917428d805a2fec559825d07162f0c1d483db10d22ff4366828784ce2eba12ecf57170104260f58bf4805b1e3c0168abb12022e2412e8bcb079230840848b53050e05f48108bb7243a4b52084c901171215e40e98bb70552042480f82878bd22e8212ecc2107520cdc387402d87163d9c484890b0fe21fcc7f3802d050e4b54554402d87163d9c48487f104ba00b2143c25b04ba468c551425d87163d9c48487f125a9096e1d682be83cb1f445ed8bd517ba4514557823917aa15e41cb846d12121fc40c389070fde24143f688ff1ffe1a2c41a80b5017a02bc8a28aaf0c5e2df448585990f0e48b45ca83b703ca2f7c12d849108d22f4c12e8b630126047c06a8195031e16440a88bd90eb205ea12ec3c9076e3ffc4b386470dce1ab405387b917b21cdc2c88193032a21840aa80ed050612ac278880f10c6050415d877a84b72f7c1db920116c6096c5ec8591050e065212dcbdf014e1ab4372863f0c8a096c5e941e597aa4514557868b08da23fc3178b7d120a241c3f7922d172a0edc4218fff106a02bc5df902517b22f7c12e849117a614bc0f28093023e115422d80d50c12063c0a892df0a6e3b2a0f2cbdf177e2e545b181ff06a20ce40f286471efe087c73786e684bb11b48a28aaf120e1fbc345920104ba2d8a143c0d518ea434c08f425d98ea1bb45e9863f04b7170c129c09308b509060d18b568473068c5a3423383462d2a116cb4112a608768b9827d124d08460d18b52841f1cec666420da5ba2afa105cc2b26622f3a101c32d0efd06f638e87230379080615480fb073e05920fed1690e4e19e4171826f20ed07b62c18727050d07a61a3931e83c3169c01c86c701e20b0c18f861e83bb0f3c098861e83af0d1c33441c3879e05f43c78249257203c4810861f089a0a520e0c43f239906fe1cd80fb068a45ea0cdc39b01f60d148db416f86aa189a0b5c3c30519059e07a81ef0539041607d810481f30aa41e4834701f103f6154872701fa0ba20b2d005103e4bc207dc1cd01f504163c7839f0916092c1e482a902fa4b0c07e82e90e421ca4216806b0d7e430207ec145028606fc074861e81f71e3c1cf848b04960f24154817d258607640eb806b037e4304195861e81f339d401f875703ee3faa077c69f0f3e1a640e0917503790276340889c809b0b1c2ee858700ee44044734041820611dc6e5403b8fb2201200bc0ef0112047a005c73b10a100262b8801700162f54026800517020e1c5598041001202745fd84a11d0600ea04ed3b70081013607c8041802e002c5ea8c01075e01040028ab310122e02020c0171802005c5fe800b17aa0e24020804d1785010600484d90081026e1d783ad18d9013607d8dbe8083002c455403b82ce2d2a005c017009a00145c08ab300823004005803b17f5013600b804101f23002020c01700162fec2c58041000a2acc14b8b808083005c00481a116960eec083858b001625d413f8571008213142da862b170222ec45e83931ffe207c0c3818922e600d413e4041802e2d2c020804c8017005c004800b251a2d2a005c0170f8630042c5800b013a2acc24e8be507c222ec5fe858b002e23b42668bf480f740ec47f8fff22e603f4493404187760102005c7c3002e30042c5800b000a005c5c092731565))))) (q (q (q (ReplayFast.packedGroup 6 0xcf419b8bb7011a2f2a028c02d0f7a006c5ea8c01075e0e241ed88671ff62ff49038bf700a22d2c2ff93710d5a4c1c5e14051a6ba383c39e8bc2809700b43de81a3009601445ee8c2516a62dbc6108341004e219c7fd90791c1e1cf45e5404b805a068c3de805b184a012c5a9405b805a068c12487bd00362f546008b4b17fa109c5e1873d102901460d18249005a1ef400d8bd518022d2c04d838907b6219c07a8fff1ff64cac1368291090d012e610935d17964d7c07f40238b86094c008401b849200b402c80110b0216f42e1801b035205f41e580510152012c04882490746196c011805b0f3e101403f404b815209240d483cb0096024698a88f5053d012e124817d079611041d1865b00461a64414852702c21e4438284550a0e024499280b08047092477b903f0096089c011405183520f2c2298051125501fe34c869f04920e8c3c68829045612cc0b0909880a309241e583a3014e016c202845b00a21e7c2ff86d50d320f2c0be878d105208ac25980c31b950146124903f04ea1b24011d0e30529006e2e185bd049200b402c8011074616040d1805100fe02a404c91f10046196c00e82490746006c3cf8829096603d4213811f015e09c40898295046e0dbc1d3832d0e0e06948e4864f082a2d1a089c24903e20a440b0802880474c5447a8022803709241d187a9207e09d400d84cf0232089c33d8373052902a61d1869f0c0e1ea204cc3a308aa01fe08d811d012640fc089931511520a62028c02d00a2114a02dc3a323e2110c468405184920e8c3c688a308b6046c08e80930112016c000903f04e6480c0ba82050f3e40441b782e520da48d4054404797c617a456040118132170c0088121025a025c7d2804700a2191428e8fa7102e4254304866f079901465ef85e91579011e7cc84231f3d00462e18099034604ec24880110b9e011c063811d081a10f2023c5cf0922170c2de83a30b0201fc8408051081a102413b80470f3e428411a84830c723e742178fad16e101fe248807f0c62474421e407f892210ea008c1a30276170c1d1858102ca047421e801123a601fc8414165834e136c0b2813a834f0e8c840805104ee1e7c41493272789059610c811b02ca09343b84165874609e434c877082772f4c5f98b49172e02861c4859309f9026604c812d0b860282053c3a3039d02861d18249002206a41e580a70bb6173c050874b1b5a086431a86312091028612483cb0746028481f40a7879600c41d182490022029c3a58dad03a20862096cbd317e6201c55840a7849211041d1878d207e234434c882904560ac4183834d014d02662e181a3025a03d409d80f500020264057811d034e05920e8c66d0cca073e34f8778834f0e8c1248011092210f20d2c41517c5026607a800107460924008878d207e09cc1b588d1023e0ff433281fb008a0a541b781a502ea480c04c902305c9069607a811f03f60924819822f060e06945e98bf316920e2417b41a5892210920bac353011a0d42096c3a3049200442c080f5025a04ee36a8486825b0e8c09d812d0f5105965e98bf316920d7c5e0413b8f3e4274414412189221264558411798520d045ba40eb972a2e8c1a08b5c812f2e545d383af012d032e5ca82b31745010e5ca80431745029e7c28f8908de3b8a04bcb9525ba2aa202cc7bd005b01645fc8c1d014e00b402c8c1d17f230648a28ab90196307c9c29145012d032e02c802d18360f0c60e8c1917f211b448487f1219204d434591451572015c48387ef106a02bc47f839707361e1c0d083e916a2045c0908b9f0b46032c5b686470dce31d43568beb0f72005c8bb9347179203ac5da8ea70e260cfc7c940eb9e8e09ac13140cb98360f0c09a8bf9183a306434580cb176a3a9c389805718ea3e4c5f582bd0666024c00b8f591792047c13781cf055e03ac001412180b230745fc8c19228a48b455c411798360f0c02b8fff07363064429827904ee2e7c12183b710b6168c0908b6d0c8e045c7dc4121849a0ddc3c792e503a2073c5da82a3179201ac8ef832503ea054446281930b22303a053c62f170d025e91e809680b300b402c80a702422fec5c0868d034e049e3fe8ab2824300b4053805902ea016405381a70d16030441a40db9296041c13f81a3043a2cfa060c0b901822a9a053c059034e029c06d81a51695036e5598bfb0f8a300491e932f1731029e0d380a700b22aec8ce881d1ffe036c0d28b5281b72aec3e28c25247a44c45d040a780b2069c09080db00b2069c0539145012d036e02c81a701b604860d291451545036e02c923d034e0164053c7c5228a2b0204bc5930d160e5c2368835208a23fc48480bd12a63ffc3f89173124e09f4864405997fe308c02c8b8d034e2afc24c80bb090101663e28c2b1846069c02c8bff157e4cbc5d283bf04924cac40e83e90066062c5dd4059834a2d5a016c7d10f1e00b45ff8c2317c2307402c8c27012e2afc0538b5701b604842f48ba4824305f48108bbb25aa0cf489d40a7812e2afc5ff83ad25b9025e6118bff01b609045ff8c23012e12445f883890af60eb4613922d174a0f6c434881f031211a42388187026a02bc43687ef10ce3ffc1e48599002e04845b9864706821b9c35680a70f72391c60a87370b220db40ca8193050a13c4708885c8243032c0498bbb023e47bc06a8c0b032a) (ReplayFast.packedGroup 6 0xccc57e8bc8804702ec3478023108d0146900884b038d007600d81a1000e00b400d8bf916a2306c60c8051170e1efc60f801d077e03d40008bc921da2ed402cc3e90065007660f83bb0af6306c1ce8c19173e494435989111226245448b872f103e215c42787ef105e054449380d501be037400e8bb5073a0fa41f1805917921cf41be8b6d04a2248c3344059855219340f1828904860d642208189015e0daa00ec81f0d661e242bd898b071e274c3b987e7015e007434086890d0611c413c86410486173415287e0803b31d4373801d17d50146347839311e6399c0068b9f103a090c1df80f505361b5c9958c1e8037001c00d81b0809704c4220401b8036001c5fc8c19005a01445ed83891836012c60f83af1fea2f6c1d79207181e019c0a3925f173d012e1e78bdb071215ec60d922d173e0eac1ed886910da207c3f793d102e602bc09a804b040e303c02c868108e245a49728c0516da285428b8647207a4b4c1b64059a45a03cc60d8c7517d6121c35686e70c7e191c0958b6c80970e249168b9f07560f6c434881f0af64f44057886d0fde219c42a80f307ca05442d383a30f1a2ed48f78c050b06012c34087a90e3a1c8c10990c10e6e0c64461824d037a2f22025cc7517d6012c2434051800e06b2025c6ad0dce0076323814b16d9006e0038bdb18322e1c12c8bf8800f00b43e5802d000e1ef400d8bdd184a0ebc5c4924317f5006e00e801b17aa08945ca40238a76238200dc01d00362e045cc8023048a0e1c27e86b30332164c2c7886716962fdc42682f90ff64a7c5e140238f7a300200dc01d04b22ddc3de83ab07120f6c4338ffb0bd22a9c5c792510346006a00ec02317aa2df4347801d155e126405d8e6707262074411800d1ff6202c44887ef06ba045423c807907f21ef45f18bdf240e31d440b804b17a5007601181a3168e2f543de8b7d07261a3c006835d1cce20747fd8be30b261ecc356801c80471ef4011838917022ff460083af07b6219c4348ffb103e481c5fb8051156649ac29d829324622d2c39e9371178501463de802318020ebc5fe838907b6219c7fd920717ee3ffc0d180f5169645cc9278e0f02a21ab439b85c30aad008e0288023075e056c0608869103e014e2bd93d080a3068c00d80231132219c4348fff103e0e242bd8e6702e6062401a80da804709645c7401b96b22cfc008c3af2485001e016801b000e00445fd87bd184a2e846108bdd16de0fd44338ffb0756481c434881f1ffe0d044c985e9082a05cc55d80bd016a084400bd173124e383c09180df0e7a0572008c007003600b41d1801717aa2e545b18059002215ec5f186b317be191c0118b4703462abc24c8fab21fa3e9a011cb6317be191c5ca8be307721acc3c48581265e49442c9872f065e2abc4888913122a245c3f687ef105e1b9c028868108ce2f643d4885d0e761c24278877a802f001c00d802d0f7a005c5b38bfd1732300421983f506820e2435988670612402c7fd8b4b17ee491c3d78bc30e6e05b42e1850c802f1ef4008801700a6016c011807500fb068c5aa407587561a5c35983ab240e1ebc39b807503462d3a03ac52f126623f408d80752689016e02381a316b1014e00b80a1002e0eac20f89ab18522dd40238117034a17a41fa8647017a02d4433886910da3ffc40f88450fde05cc0288c170b2206540c980df01da1fdc03e821f050a1b9c238903c80a314bc49980d50236063c03a815125bd005e5d3809701d6041c03f825c800f006c016800717f630845ee8ba10f7a30942f48abb04220e241d583db0b2e164c1d588671ffe3fec49391730f6648c499680d502a21ab439b8c1101ce204a003c01b005a001c5cc8bd507562ff41c483db10ce21b47fd87ef0f7a300435992512606491c3d78b4b17ee2f0c39b81a302da2acc0bd849f17c9001e00d802d00b2005c5f18b9512ce08241d185810f1a004420f857b00a22d1c0d18aaf093202e447086810f52001c02493031222245440f880b0eea062c08881151756036406b802f0e4e2f5c09c8080800f05f42978007032e067440692df02f6148c0a6915122a610dc3984051972a1acc1d1932f24a21cbc5578911122e0544049881f105e249c06a8053023e2f640579331030a1dcc5df813503ae2eaa025c52f08a9005e0088017012e011c011c5e901421acc1d58aa3071213f41ed858f10ce205c7fd852f0f5e001c39b819702f5005e00883a3012601441d7805b03462d5400b833d07120cb41ed8b4310d21004334401780220144049805b075e0e8c5a08b550d6615ec1c485bb004e1054805813510ce02bc5a78ffb002e14bc92387af00462d1439b865b127a012c0bc405b820e01fc19680a100b501fe0c683af061215ec2dd8027082a219c05e8fff0459016e065804300b60aa4913824d1cea07dc01f405b865a032c02182a905bd0146008809307462e9c2bd838907560f6c43388691ffe207c0c480af023e170c0d1802301aa2d6432d8195031e005c2c88151182e3b2c25c804b896e076a00dc02d0096006c55d8bdd0f7a30941d792dd17f5006e028804b005a1ef400d8bd518022d9c5fe83af07ea0d044338ffb10aa481c5fb805b05262d2a02dc24902fa0f2c9b88dcb08822f0c0a882a123cd0146025802d006201445fd8bdd157630841d187bd184a0ebc124878d0e1e)) (q (ReplayFast.packedGroup 6 0x68c59e4051875e009c034841510d21a04057847106c201fc1a98883149d008e1d787890b26019c2bc838b00462e8c70c80510f36220412f846b0b2e219c7ff8ffb10c2170c8b987b1095213e471b8c12804715e41d781d3004603ac5c88415015e01fa011c59307de0e2c2bc8e1900a21e640b98709026a008c196834104520b4c5b040238716014444080af0af2074c1d7802300fe256a033cba5184e268c5b983410045014e033807d0f8e019c120825d0f8e0eac146806f010202bc0298415104e0d0408b833712162cf45b08105030502061d5828d00de023403fc39f051a0e2c3c393a300d2077c20a83d90d021c2c05e886904f2207c133824302e60bb403f406780ce1f0461440678f8e019c1d68081015e023420a40818af2074c1c5806f0102099c4348dbf07ea2d82040c39f05da0204046c7c1022d02062bc81d307161e1c1d693a300d2077c20a85750d021c2c05e886904f2207c121817300ff1f8409282a70fca0502037c7c11779019e3e08c2a8037006c033807d0f8e019c120838b0af20ebc146807f015e014c41a8415104e1a04196890b0f321c24370806e80ff1f1c0338241075e0a3403792e500ea1a04196806880eb073481988df0836098a037c1a31685019e1d787890f8e00742bc838b00ce2e8c70c80510f321e6c44081730d0202bc9728bb904be4bd415d8867249e216c7ff8283124d019e2bc8067015e014c40e881f104e3fec434890b089e383a033c59307de15e40e9806717262e441a382a9073e07342e588de80cf15e40e9838b1c3201443cc879b111205cc3848681026a4b945d8820f16322eca00ecba5184e268c00e838917760e7c0e68023065a0cdc5e782a905c204d40b98051875e4a5a011c57b075e105405e80b5004e16ec4338fff1ff6005e996801680371f1c3e08ba7185230ac1d58fe7051a21a42638bbc801b003c003800d00a22f543e08c01075e2e0400d8ab31aee21a440f8f6100450146028801b0f82019c5c78807154d019e3e3801b0f8200440378ac08037006c5c087c11802068c5a5859317aa026c5fe87c717fe0fbc5e1820f17ee16540338bf5096214ac71b939c80cf22249d1847d11fd006e00d805196fa1f1c016c62f17c1006e0d187c100362e3c59f857b0f8e2e345c58593075e074c1f78b7916f60fc45ad8341274615d45c1886710d207ac7fd92071709006e00887c11cce209c48587c7247e30aa006c00f000e006c0068bd517022e6455987c7104a2ffa006c7c1001a2e545bb8011174d00360168b7d048a1f1c5f08395001900b6015823d0bd22a9a015c5e90f8e2afa00dc00f000e006c3e0802b17aa2e6460084331fce219c4348ffb17fa4014903888902122fda015c007001e006c0d187c1005615e40168b7d171e2cfc5c58e1911124bac5c1820f170a022c0f5876b0e2900b63c383950d26091411e8967168e2f7c5f183b7247e23fc4838fff1ff60bec42d884922e6249c90382650252037c06e80bf02b900ae3178b768037003c0d1800f000e006c011c7c717fd006e3e38be1171a2d5c1d69242801f001c011801b2602001c0078023003600ac0d5401b801e2fe400d8c1d00a2306c0d08ab9016e00b45da4051973e2fe400d8c1d001e001c011805118362d445da80671792262c3e18c1f24361cf448889170c02207c802882f01be45cc0a991b10975019e1cd83450f86307c055833080a32e7c5a883910af2306c0288bc905460ccc3e18c1f050242fa028cc1b0e260e442bc898b05da1f0c60f879d00f50036349800c80472e1c5fc80230037003c3e48006801f2fe40038c1b001e2ae405b8bb500363074016c579116e24243f8818a8037006c5ed8c1b000e2fe40078ab9016e2ed419e802d0f76307c1d7871b02be303c433885526e22f24151873d060500b60038bf9001e06ba00dcbf9000e003c55c80b7176a2f6c1c28b9f0756306c19e83d510d2207c0c5400f8036003c98081ac801f2e1c00780238c5e3072007cbdb170e006c0d687bb01e2307c1d7800f183636cc6078e670fba481a00dcbdb173e0eac0d6801b170e00b460e8579004601443e9405b997e244419680aa8047306c5ed8bc91ef2008c9c082f280a3306c5ed838b051a2ed4100839f0552041407d8869180a0f648f0832d266d00b600d8b87035a2f6c5cf83ab18360e8c34e857b07121eec60f802d17923de46df84150b76219c05781351ff60a0413c932d05460dc46078bb501e609ec056402d983606b400d8b870f76307c5cf802d176a4ffc60283c701e6051c1f28c0f02a21cec2c7932d114e48e2016cbdb0e36051c607402398362f6c1c58bc91b7e099c434401d8af60eac19e871b02be10542dd8867017a02d47ff8ffb002d006e5cf86bd17b5003e7bc8e26800f006c0038bf9005a306c00e8ab9016e2ed43df8c1f0f12008c0288b9f077e092401884410542016c5a8800f17920ed4199838f03160bfc40e400f800e00b45fc801b003a2ae43df8c1f004601445cf803100b62d441df82490882003c020405b877e092405b8bb5265620740c540518036001c60d802d003a2ae43df8c1f18321acc1dc80b7176a2fe424c83e903164b9c7c440238036001c60c8c1b003a2ae45fc8499016e2ed45c3868f017601445b6802d0f7e307c1c68023173e0fa4067857b07be003477180d50486) (q (ReplayFast.packedGroup 6 0x343df93b7011a2e3461188f317fd02362d483970122002441684f70b12146c0468e6b012f3f345c0409383aa4f6a048cc211eae2e2a047c0d117f5023693a8b888113146c5ef40758a3601d2043c58b097d02060878aa680df2f348d88bc4801b003401d806e80f337bc5df406f80de00242b881a117be002c5ec406f83422f8a006c03b001a020403780790f922aba03cc58b001201e40c08bf702022e1203cc0810b52021c28d8bfd092e02e416b88c1101601e2043c0810b1615c42d488510b661cec460880b17fa125c05c8079822a01e40d9406f8102162c00485d700de2acc55f803d1ff64cb455e406f810e146c037836517f9021e36d83b9001215c454388510d6a1adc3a080170b1615c42d988bd103e49d48ce808881030ee4004857101022fec55d8c11092e021c58940818a5210e41878ab2801b00242b88ac118022f8c60b84970b1216d445e881f233a30ac3e48ac11802002460b85890ae2125c2da88bd103e1dd409a919d1856189c1ad88c10fde202c9398b8f01721694612887f01aa023460684ab0102003444b408d873245a434083e9185248043348b748113162c2b885b3117a40145438789072e01943cc84c10ce1021e39d8c2081031454606406f8a36309a01dc03b172202041d5803b00122ecc2c4851b00dd002e28d800a810300ec5dc4063891213bc912403b8076018c0be800900fe2e745cc8db7117622f445f88c71ff6207c3f687f305b605fc7f883f3174e0e7c09a8b93079e0aa410080fb25862e948bd82e901f21eec196870916ba49345d0407f8a362e72031cba300771f7c01d808100c60eac1c4807f0742021c1548089011a03ec10d83db026a21ac8bd82e90fda080a046c00907120eac1ed806f10d2162440f808b97ee399c5c2408982fa0e847a3800905a2022c07d824b01f9021e0048089010e16245fb8bc71822125450d83f2811300242b883ab0a26146c25182d117ee2f1c24a83f304362b4443481350a9102069db806387a616a43ea808101124ffc00482d10ae21a741d083ab011a305c2c48417066e045c0318bd0811b002442892790e7601145e3408981160224099408b8012146c9c786bd17ed02262c58087875601ba040c3d304ad00ee01d808707561eec004857117fa30840408c12810f4edc03fc3d3058900ee3ef803b0b520f4c03f87d481070eac0048c01182e30942b68081892a1624568407f80b630a49ff85710d3a0e840048c1305a221443a280451799016e5c586bd17f900ee01d83ab001230046158c170b12014e1c4857100a617d423888a4807700ec3ef8c2701e60e242c5839f0756121c356805b074900ee3ef8389020e03cc5c585a50ae20eac0c682450d7a066410d886710d2213440f93d1006a02cc03f803b0d5a12240048bff17ee117c6008787063a33342c484ef10c100ee144828b036e00ea03fc12510b61e243c38c2a80fb14cc1688fa480eb1cec798406f8ae21d42001c08f0112000a034c727039a0e8c819837705d205140a180e90106440c08f4013874607341a582510fb6031c00982ab00d1004e1a58251039a39d416f871f0e4a0934009811d2122489a034c14922d21c9c1288e7500520ab4043882903f2489a02bc3a30e4e45a4171868100ae09ba031c69d0fd209341b893ff0d3a4b940e68347018e184c8e780d3007e07dc0f4403b80c600ec0704045878e03cc033816902c600a413b8279023e0114041406781e60f9202ec34505524eec33393150c661772029c57b0db901462c187a9037a013e126867e808f0f247f58f2505d61ee2021c24b246900ae23086af0d06091c3394027837206ec42d402387760f7200ec71307221e72007c7451799003622f8484800f003400787cd000d006e5c5873b1709005e613873b18290036003800d002e4c0402e81a8802f003c00380170f8e2ffc5cc8bfd17aa0eac7f3886710d23fec802888917ea1f04600920703d62fda00bc00f000e003400d801d002e2d1c0be8bdf155e1f1c5f08579172a1f045f183b90172467441a881d104e1a047fd890b08ba481c45b91b1202a205c5d58bd70e1215fc29584b11dae186c23286b1009e3b2a00ec239002f2e543e38be10f822f8c5ef8593077215e43c38967003a165c00b8bd70afe00ac40f8027110214c423591a9004500ae488882b240e383c8b98bd90e6e05442854027872e15e440f900506c2061c3cc9081026a1c242e184e680470e5c2a84017872e47848da813d11fe3ffc7fd892701ba005a00ec3970af21e6c41a88ff121202f405a8fff1ff61fc400b81868037003c003800d0036011c1d7801d004e03ac0114027805615e42f4838b075e2af455283411116402c55a808b102d007602383af0f8e00740138ba517462aa405c828d0e1e20d45c8809d0085009e1d7802b25ba0e2c1d78abd15460a34555839f039a0d844888869240e36fc0138817155a0cb46d982a921ee01d200ec593003a2e945d1857903a60fbc5c88b93073e073415483470bb1007600e85790716192c70c8abd116e22243cd879915562ad434087090ecd011e028804717462d7455483f5103221a2028c7c7008e2e945d18aa90af20e2c05c92d5106a207c413868110d2242c6df88b7172622745c840478f82011a011c70f1551006e0078007001a1f1c00d80530046090403e80510682) (ReplayFast.packedGroup 6 0xf2c0be87cf0ec21e34393838305ca17f40a18419042e05dc01c81f3126e4562023c34b07320aa43f181ef15fa0a6412791e50dd500e60f9865b047d00de6e58013056e003401984ed05a216a42998399079600dc154805d116619f40398c531f624c4c55240378ede19f400fc3770261004e00981a100120122009c2b7001a4ed4009800917ee007c5ec8c17075e4c049218b84803f03c42d381e10ed21b1c01c861f06ee0da414c88e50c7601dc83e82e906220b92009c2c5056e00349da80f100122fdc2b88bd91822125412c8b85000206440e18bc70d5a0fdc60b400d801a028c2c48015001601bc1de82a9068a011c00987c9003e15c41db8037097a015c4ea8c2718522ff46b5803c80af22ec45e8fff1ad6207c0c99051135630ac0ab8155097500de05888bb117a35ac04c401f96aa2d5c0468b58802716a43e7834505520e6427680130e4e45a432a82e30c22156c00f86a5021a17843ae401f868a0aa41de8056802713b41de83450102021c1db858905a2004c45d8db680271e341a282a9077a0e642768fff0326054432682c70c7646843ae865505c61e842f08019006e05248bb8013003d020615480bd010222ec06140819ffe35ac9598ac0808f00343e1806f001a028c2c484ed002a002c3df8081016e15c4023806b8b6627542518e3317f9011e03583b7068a0aa41cc8589117622f446088bf1ffe1fbc3f6819302a2193425a8dff068a0e646118c2717fe146c4798495171a02445b98647008e4802048c1f5088d01ae1db834505520e6427682d10ae23024950815101aa1934163938d026a006404891770e120b8c0ea844500d502061a282a90732162404d88bb117a3ffc05983b701024acc0c9905104aa247455d8abf02ae10d2059cdff16ad026e2c484ed013602fc059409b8b6616dc2b780c6810322ec45e8fff200a4acc55d8081157d01be00680a3002a002c05d80cb01360edc105856f00de12f405a933102b205c4614409b96aa2d145ab8b590762026a065c7c9010e15c4065851b179a4cc461440cb876e16242d98c09117605647fd8bcb26062f42043cb5316aa2d6428d8086818f308c2508abe8187162427685711b6e16d405fc4a30942134a05ecb5316aa2a8c5ac84a10a3627f498140bb801a1f0c00680a309da005400587bf0ae202dc1db806f097a02d40ac8c090bce146c251849517f902de2c48b5316ae02945a540b592c22f345e7851b0ade0182037c4ed05a202c42b88c09117a0564802806f179d02ce2c491d70b6a15bc61340b199aa162427682d10b6615bc60540ad97be1eec5f18bd5015715b403a40a997864cc460040a38012002c00a800d01461f0c63887c9169e0edc5fb8c151826305c01e8fff1ff6064c707921b02a21cdc1638bc6814f2fdc5c2862f1829028e00a800b001a00245a7858d01462fdc6088c15014b125434580a481472fdc60880950f7e305a050c09d1066304204ec00917ed02668028c2b181a46c46144067967e2d5c5a6806716b1021e2b880a280ff0914400810e80c30e5c2c692a1181216cc82b804f80c2096c0c340478d020aa42d180470e6e1dec38482e3009e0764035403b8006047a00ac00b174615c400a8ba7004600ea00ac00d0f86002c5d18015174e008c2b8803b80ea00245ce4015801600345a0858d17422e6404c8e32801b22ac005c03b001600340d08b94801b002c043800d00fe00245cc8b9d15522e9c5d1856d002a162428d85af117622f47fd881f02de481a03fcaa917422e8c250800917322e7403f856d0b1216bc04cc8bd200a1efc0cf4087a76e021c0d0800c810f002c0068b9915522e9c1b287c91749019e1ca8086801b002c01d8b948017002c0d0800d00762eaa017c571005d002e0068aab001a00ec0058bab0f862edc5d791450f7e2eea005c00d0076019c0c08099160a15c40058b008133060404c8bbd077202742b88528813b028469740998302027404c40a18ae201d2033c00d00ce2ef4555858b176e0a5c5bc4067801a00ec033809d8f922eaa04dc56f00e902665dc8bbd1776023628d873b0c2901a65db8b791eae2eea033cbaf17762aac1b28bbc805f12841ef400d801a00ec01783cf034215c45ef93b700ce2f740a8809916fa00245ec85890112275445d88bd1182228444790050fde2f5424a846d17c2023427f8aff0a8e2f5c8b48681240211ec5b180af00d1023639b873f21822efc35686cb01f2023204cc1a1276e2f744798bd4811b40f45b1402f811a00349da802f276e2aec2b881810b12001426985b3117a401404c87bf157d02662368ab2805f02340c093b5000a00341cc83cf02fa00bc3df82a9068a1e8c0df819b026a1c24048814509ba038c1e840918b120b442b885b3117a226c6ff8c27205a302a017c1810b124edc048882d0132146c3df8c23179e15c45ff85b507621cfc05c88bb117a2304938873310aa2284015881f0fde035406b86270eea190c30f8357005e054427f8305095e12b40f340998f7e309a048d3b7030216243ca856f105a16d445e88bf103e40143f6919d1102432480a890317f62ff45e180af026a1c24340851b0e7e2b642148339242d023600693b7276a0e643df83e9011a2aec55f8aa7021e1e1c1cb8245120e242448588490fe2158486481c5026a45ec1708aad05420ec4431408da76a)))) (q (q (ReplayFast.packedGroup 6 0xb424a82cb0822308a041c589070a01ac45e88c7103e1fcc8f782cb0106022c249802d17f9020e5c980511735018e5cc803b97421bfc5d240378076013401b8bd5172a02545ee404d80122e746088095013900de01d8571006d00ee0418ba6806f16241c2804d06f600b45cc84fd17f500b602180f3092a123c5e5803b17d9003e0098009001e00b45d58baf17664c045bc862f1cce2eec40e87bb1ff62ef416d8bb8805b03c498080370d8e07843dd861f058600b40a881e30b362dec5e1862f179d0176600871b17f900de980803717aa02645be8e67103e22f40448db6806f15c400485a52476117c02d805d010e399c01b871b18010176004881f117a017460b89d51851017640f88bd10d220747fd87890b16057c7798dc110c213bc609405b970a2e3c38d8b8a808b30043af8bfe801f15c400480ad001e01141c780a7005a014c02ac1c9173100b65ea802d16f9011600787bb0ae20024058804501322f8c1dc807517bd01162b88009008a0e14029c08b00b5011604e86bd1709003e07b800e80532e745d281cb1745003e007800901e61694022805500522f6460a809d0eca305c2c5805280531694079838f0ae216240148bd517c62f842e2803d0f120ee448888bd074a1ec42d986ad00c500a62c48571075600a46008053185500a62c485a501e61e24026802925ea028c3af8ef30b661ab4277848908be4a0c430886901520f62014c04301e62ffc5e7848f078e00a45f8403b878e00a61f2816902c600a401d40558ae2002402a8bd9182a1d9460b80a327f9015607985a5008a0e3c2b885890b6a22ec45e8ffb103e01745f18be1007e06241dc8edb051e0f1c05780551f120f940a7811e80bb15c42c48492808b15c40048b99173a2e545d38ba500ba16241d7875f0f124bd401e85b30d5a018c779400f802600243dd83a30d3a01141a68307001e2f6460b8c130f0a2f1a007c0090f760e8c34e80450ec2003c7ca405d918e1fcc45e838f172a2e9c02e8ba481632e745ca8ba70e362e8a041c08317c5012e1248001009502b6006800b168502a640e88ff19f63fc2051c38f117a21c446340678b1a15c424a8e3300ce18aa04fc5710a3627549508067917a035440f8067023d022e1d5808a80a303bc1d18050813700245a7409980122f62023c047000d024e0be877c812315c4003400d856e0032021c0c50085023624a823080f73fbc03d40778b1a01dc2d9406d8b1a15b4036408b8b12146c39c4061892e0182013cc750c8a11cc22484fb08261c343bd40259ffe1e241dd8027004901e640e806f9ffe3fec215917280cf02bc3b9406186f216d202ec28f0c2d016625082d8809f47bc40f88bd0a421504264404d9bde3fcc165404991fe24247ff87f103263ffc3c38195004e013a01cc3bb00e900968b9809f124d006e0ac93310936179a009c04d00260adc02c800c802701249db8012802f2ffc7338b8c80270024009938f00ba005c28d8038802f017403740138012004c6388017097a0adc03c80670ae216cc45d88bd1ff6207c8028025003600dc03789f100c101e6009808a802f01249db800905a20adc006827f0026012436d801700cf00240098c71009215c42d988bd103e021c04087c900f20eb401b807506363002030c57118562f8c4d583ad00c1006e2b8834505520adc00683990b1a16cc45d88bd24ba37fc61540178ae2019c63885b3011a22f43c483bb200a2a1c7988625002e006c1ca80650f32130434385f90d7102366148c2b171e1fac606406780ce2d5203cc013168e2f6405683bb17c5017602487c90099015e00480a917ed013600988aa8093004c2d481ad011a15c4009809100d622f403c8589200a009445d8ffb103e023c02b80e513e201247ff90250126174400482b7001a0e641a2816b009a01743db90f281272f0c5bd923f179d00960128b4a812300245a78bf718222e1417e8c1480d71624004806a811b004c45582b7001a0efc1d080090026023415483450f7e31c403e8571012216cc16880f522d207b410a80930d4902460048c71117622f440f808f0102497460083eb171d022e2b8800918e2022c2d9408d8012004c3df8c710ae2022c2d984a31c662fdc0548b4a811722ec45e8fff1ff6207c0408087001e02a48128e0f05e9021e004808a8103042c5a5404d85520e64026407d8b52004c0d54079903e4014047849500ad01de77588bc80e709645c2404980922e3a037c009014d015e5c088b917fd012660087ff185500fe03c8be280732ff43178c26801f43ac0078c28806f03945fe401380260adc946800c80672d9c7338b5a8033309c6108fcd17f9004e01985a90092004c27682b7001a00e43eb87d510f20e841e5817d0c3e00dc38c853f070600fc02b834700de0c341748177264a006403b91590476467c8b4406f868e00fc0ea82230d4a0a647df91c90da606d42a6845680af0e840fe889e80730adc0068103056e0034019834b0342011c1cc801309da00e430f8037212e070414e4047861e20b455940398b520d2c1cc83cb1b96011c00f80390b5201f2019c2b7001a040c15b800d0066187c84b9073053900de1bb82a903b900ce2d487d507d216a43e787d5056e0034019803703da0ddc15486c2806f0adc00681a1006d00fe392871f007e06d43a440498f1e1e343e740398126) (ReplayFast.packedGroup 6 0x2c1e280050492214c139932b006209bc0208018802b162c2d988bb001609fc0128aa3002a0304559401580160014008c0410125002e00a801f0016004200ac0011552002e00a81070036007c1dc801d0016008c0048381004e1f242eb40278ae201d45fe4023802a007c00e800b0ae20e042948bfa803716a49798015803e0ee4006801b0012005455b401f803a002c001c571001a006c0048c011582000c030401d80023d1200ccb4b07022d0a00bc00d0039005655e80ab1565004600a83811731003600093b5000200343df80110f86005c0098068802f004c55580118f7e0044006cf4523460032008c7c3002200242eb40118b12005c00f8297171a072c5c5400d8f7e00340d08011000a00343e18023004e12842b885d70b12002c1c78029019a0062014c4a10b1215c42da88bd103e062c5ff4027801a002c00880050051008e00880050bae003400587c3002f005c611400d8b5247140068011004600040c040238002007c555401180221f0c011802717422ddc7ab81a11551009e00881a10022002c011802700562a9c8a28b80805700440058023004e1a3403f80c1024d00a600f85d6804f1f0c5c4802703422aea013c7c324121c4c61040238022002c3e18c23171a2e9401181a1157d008e122838d005e0a5c93b80d50a8a162440e861f182a463c0b68bce80231f0c011801100a9008e0098b5516862d5c0e5809a802315c4009858d076e008c1cb801116f22ee45db88b9097e0122008c023072e16340088097171100463c383b70b1a15c412280110d1a043c47f89071212216c42487f104c20ae44e940119842072c00840238b1a008c5ff401f957e072c55e400f80fa2aaa001c5890599000600480010b1a003c001809d182a007c0528c108007000c0098baf001e0142001c01f0026003c000858d00062eec0528bb6800700042c6801f004e003c001801b245a008a001c0010b1a007c007803b0006009e37f801783963082001c001076e163400f800f012201ac45d8fff032a03740c9815702a2409445f87ed11821fbc44688bd103e268c6138c23002e2f3c027877313a6146c24a802b0086302c09a87e7004e2fc4001809e803f006c3e1801e8037000400d800f0012305c0048013176630544c1807b1825008e5c683eb1845006e0098091000200b400f8029077e003c000801301221634011801b003a09241dd8075265600f46134029802602440008029005b2ef41dd8075177100a60078001002602442c680090052006c1db801d00ea309c4cd8397007a3ffc7fd806f124e493c707806500ee037c06e86b70d6a1d043488830803b30ac0e58c28803702445d78c0117fe00745fe400f803e1efc00f800f006600042c680090036027460b8c11182615b41dd8e33092a22ec46084c516263ffc7fd87ef170a1cf41368071178e07bc5b5401b8066000401b93ef00ae15b400d802c806f0004011805f001f00cc01b8009001d00de0068033000200dc2b6801b007201145e8803f179900de0008571006d011601980010b1a15b401c806b076e22ec45e88c1117e3ffc7fd881f111a1fbc3f68193032a01146128c290056008c28d8033184a12540068bbd1356000406e815702a20edc2b6804323de274c3b987e7181a04d40138bf300ce000e9068002808b4cb404a8c20807f15b499682311226125442b8bb70e862f2a01cc56d174e2e8c0468ba080671f2400f40238ae200dc0198c291716008c0724037980200e45fe40338a36275445d8ffb13e201b45c7402d97a201d45e6402380f201b200fd0c5000300240098001003e2d2c5a78b430b1200b45a986ff16ae008c3df8b588047007c5a58009169e16240168b531c6622f440f88bb1ff6004c5a186ff16ae008c6f78b4500be0202016c01f00262d0c0048b4f005a2d5c0e58b54805b1f240004023803e2d040048b4f0b122d2c0098b430002008c5a980950dfe03245ac402380021f0c00f8b4b0ada00245a78b59004601d45aa401f83420002008c0091822011404e400f809a305a000c5a9035a15c4009800902fa003c01b83cb01e200045d58bb7175e2ecc1c4849504b216245bc8fcd03222eec356804b1a0e187c5de400181e20f2c004801117aa02645ee85890dfe38cc1f58be111762df400080931ff6007c30f803e802300240168011182201cc04e4011805a00cc008405197fe072c5fe4033806603c430f81510ae2425c39b80510b62059c5e140338b12014c71983eb117a231c40f87f305962dec5c583f502ce00ca029c571011e207c45e806a802300b402e85890012014c7198c2500222e22029c8bd103e399c02d402da34600b2022c6ff182900b60c886ad0ae200240168c11013a171c60b402d83221ab42b8858900a601140168d07184a1bfc6154053879603c40be80090096372a01bc00f015a00dc0298bd516fa2e544798bdc80a700dc004805301422e72029c385006e15c42c4805317322e841f58b7680a3004c0358229025d00de2b88013006e0f3c0318bd501322e545ee84950b1216d437f88bb117a2f8442a881f23de2f7c5eb80f307ca01440a88307177e0ec480c4063879e15c4004838501e60f940a88063173a304404e83ab092a09a41ed821b182a21b4437813f0fde224c6018c130b6e01443b685b1178d018e1c285890106018c0458018805b)) (q (ReplayFast.packedGroup 3 0x128414b805916f22eac00284c500222d0a004c00d177a000e0008017002a000c00480190bad005e00080170f92000c2c5801b030200240238ab724e62e1200dc003002a13b400cc51b09a60e045fe401780024ed200ac001002a4ed41c785710016006400b858b00ca16cc34088bd103e40143b988b7015e2af442992751715005e00b8181001a2b046149105171d00662b880190b1616cc45e881f0ee62afc05c8bfe8033003461540158006162c00a85710b6622ec7fd802124ea0e0404281811bde2f0a00ac0030b164ed42b8838f0b6622f440f877313a602bc01a8137002a0e042c592750ae216cc45d8b81073a) (q (ReplayFast.packedGroup 1 0x40018009000a003c1b28bae800b000c9da80050f922eea002c009000a002c1b28003175d002e001800e800b15c4004858b0006002c5db8bbb001e) (ReplayFast.packedGroup 0 0x70026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35177 : (runProg 6 (evenMask 217) (s35177,get4 s35177 0) p35177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h64 h76 h78 h80 h88 h99 h102 h103 h104 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z984,(R Z4336 u102 102),Z984,Z984⟩,⟨Z1736,(R (R (R Z5028 u12 12) u76 76) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2531 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3644,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1161,Z4692,Z1161,Z1161⟩,⟨(R u103 Z2023 103),Z5320,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2734,(R Z6592 u99 99),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z345 103),Z3874,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1382,(R Z4835 u124 124),Z1382,Z1382⟩,⟨Z2219,(R Z5523 u102 102),Z2219,Z2219⟩,⟨(R u113 Z2928 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4096 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R (R (R Z4957 u12 12) u76 76) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),(R Z5861 u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3077 u64 64),(R Z7589 u104 104),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1015 u24 24),Z4455,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1819,(R (R (R Z5051 u12 12) u76 76) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z6424,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3716,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨Z2050,Z5361,Z2050,Z2050⟩,⟨(R Z2781 u102 102),(R Z6770 u99 99),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z406,(R (R Z3975 u12 12) u76 76),Z406,Z406⟩,⟨Z1407,(R Z4872 u102 102),Z1407,Z1407⟩,⟨Z2254,Z5610,Z2254,Z2254⟩,⟨Z2982,(R (R Z7308 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z811 80),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1533 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z6020,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3196 128),(R (R (R Z7653 u24 24) u88 88) u99 99),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),Z4538,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1835,Z5217,Z1835,Z1835⟩,⟨Z2633,(R (R Z6468 u24 24) u88 88),Z2633,Z2633⟩⟩,⟨⟨(R u14 Z267 14),Z3761,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1323,(R (R Z4750 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2151,Z5403,Z2151,Z2151⟩,⟨(R u103 Z2819 103),(R (R Z6848 u99 99) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4055 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1431,(R (R Z4923 u12 12) u76 76),Z1431,Z1431⟩,⟨(R u45 Z2302 45),(R Z5695 u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3011,Z7494,Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4215,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6078,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3298 128),(R (R Z7680 u24 24) u88 88),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3595,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),(R Z4608 u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z1879 45),Z5246,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2670,Z6528,Z2670,Z2670⟩⟩,⟨⟨(R Z322 u39 39),Z3827,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1354,Z4809,Z1354,Z1354⟩,⟨Z2183,Z5441,Z2183,Z2183⟩,⟨Z2846,Z6957,Z2846,Z2846⟩⟩,⟨⟨Z538,(R (R Z4073 u12 12) u76 76),Z538,Z538⟩,⟨(R u29 Z1477 29),(R (R Z4940 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R Z5800 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3048 u124 124),Z7529,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z934,Z4266,Z934,Z934⟩,⟨(R u128 Z1639 128),(R (R Z5010 u12 12) u76 76),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2515 113),Z6228,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3323,(R (R Z7769 u99 99) u104 104),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3393,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,Z4362,Z989,Z989⟩,⟨(R Z1759 u102 102),(R (R (R Z5039 u12 12) u76 76) u124 124),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2551 113),Z6388,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z174,Z3651,Z174,Z174⟩,⟨(R Z1170 u24 24),(R Z4711 u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5327,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2746,(R Z6604 u104 104),Z2746,Z2746⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨Z1390,(R Z4840 u102 102),Z1390,Z1390⟩,⟨(R Z2237 u99 99),(R Z5529 u124 124),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2946,(R Z7180 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4100 u12 12) u76 76),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z4962 u12 12) u76 76),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2383 45),(R (R Z5907 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7635 u24 24) u88 88) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z4466,Z1023,Z1023⟩,⟨Z1823,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2588 49),Z6436,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3725,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R (R Z4737 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z5377,Z2083,Z2083⟩,⟨(R Z2785 u102 102),(R (R Z6818 u24 24) u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u1 Z420 1),Z3992,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1411,(R Z4886 u124 124),Z1411,Z1411⟩,⟨(R Z2268 u12 12),(R Z5621 u102 102),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2992,(R (R Z7320 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z4116 u12 12) u76 76),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6038,Z2435,Z2435⟩,⟨Z3209,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z4568,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1839,Z5221,Z1839,Z1839⟩,⟨Z2647,(R (R Z6476 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z294 u78 78),Z3767,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1336,(R Z4781 u124 124),Z1336,Z1336⟩,⟨Z2159,Z5408,Z2159,Z2159⟩,⟨(R u103 Z2823 103),Z6863,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4060 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1444,(R (R Z4927 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5699 u124 124),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3022,(R (R Z7501 u24 24) u88 88),Z3022,Z3022⟩⟩,⟨⟨Z906,Z4227,Z906,Z906⟩,⟨(R u93 Z1592 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),Z6108,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3305 128),(R Z7705 u104 104),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1127,(R Z4616 u102 102),Z1127,Z1127⟩,⟨Z1928,Z5275,Z1928,Z1928⟩,⟨Z2677,(R Z6540 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z328,Z3843,Z328,Z328⟩,⟨Z1358,Z4813,Z1358,Z1358⟩,⟨Z2187,(R Z5464 u102 102),Z2187,Z2187⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6976 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4078 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1486 93),(R (R Z4945 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z5806 u102 102),Z2329,Z2329⟩,⟨Z3054,Z7550,Z3054,Z3054⟩⟩,⟨⟨Z954,Z4286,Z954,Z954⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5015 u12 12) u76 76),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2519 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R Z7801 u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,(R Z4387 u102 102),Z997,Z997⟩,⟨(R Z1763 u102 102),(R (R Z5043 u12 12) u76 76),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2555 113),(R (R Z6403 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z183,Z3675,Z183,Z183⟩,⟨Z1192,Z4719,Z1192,Z1192⟩,⟨Z2042,Z5338,Z2042,Z2042⟩,⟨Z2751,(R Z6624 u104 104),Z2751,Z2751⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3882,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1395,Z4848,Z1395,Z1395⟩,⟨(R Z2241 u99 99),(R Z5558 u102 102),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2958,Z7224,Z2958,Z2958⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4104 u12 12) u76 76),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2395 45),Z5988,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7639 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,Z4498,Z1030,Z1030⟩,⟨Z1827,Z5198,Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R (R Z6452 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z251,Z3735,Z251,Z251⟩,⟨(R u93 Z1293 93),(R (R Z4741 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),Z5381,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2794,(R (R Z6822 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z446 65),(R Z4016 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1415,Z4896,Z1415,Z1415⟩,⟨Z2279,(R Z5663 u102 102),Z2279,Z2279⟩,⟨(R Z2996 u124 124),(R (R Z7336 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z4120 u12 12) u76 76),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u29 Z1564 29),(R (R Z4984 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),Z6052,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3234 u64 64),(R (R Z7667 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R Z4580 u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,(R Z5226 u102 102),Z1864,Z1864⟩,⟨Z2652,(R (R Z6484 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3793,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1344,Z4787,Z1344,Z1344⟩,⟨Z2173,Z5413,Z2173,Z2173⟩,⟨(R u103 Z2830 103),Z6918,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z512,(R (R Z4064 u12 12) u76 76),Z512,Z512⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z4932 u12 12) u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2316 109),(R Z5759 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,(R (R Z7505 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z922,Z4240,Z922,Z922⟩,⟨Z1604,(R (R Z5001 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u113 Z2507 113),Z6180,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R Z3312 u124 124) 128),(R (R Z7733 u99 99) u104 104),(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R Z4662 u124 124),Z1140,Z1140⟩,⟨Z1940,Z5302,Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6552,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,Z3855,Z334,Z334⟩,⟨Z1368,Z4819,Z1368,Z1368⟩,⟨Z2193,Z5472,Z2193,Z2193⟩,⟨(R u128 Z2868 128),(R Z7011 u104 104),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4083 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z4949 u12 12) u76 76) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5813 u102 102),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3062,(R (R (R Z7570 u24 24) u88 88) u104 104),Z3062,Z3062⟩⟩,⟨⟨Z968,Z4308,Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5019 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6260 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z4416,Z1004,Z1004⟩,⟨(R Z1788 u39 39),(R (R Z5047 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,(R Z6414 u99 99),Z2574,Z2574⟩⟩,⟨⟨(R Z191 u76 76),Z3691,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1197 u88 88),(R Z4726 u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2046,Z5345,Z2046,Z2046⟩,⟨Z2769,Z6704,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z381 80),Z3886,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1402,(R Z4865 u124 124),Z1402,Z1402⟩,⟨Z2247,(R Z5578 u124 124),Z2247,Z2247⟩,⟨Z2965,(R Z7240 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4108 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z4970 u12 12) u76 76) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),(R Z5998 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3181 u64 64),(R (R (R Z7644 u24 24) u88 88) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),Z4510,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1831,Z5207,Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R (R (R Z6460 u24 24) u88 88) u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3756,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1315,(R (R Z4746 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u109 Z2122 109),(R (R Z5387 u102 102) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2810 u39 39),(R Z6839 u99 99),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u14 Z466 14),Z4036,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1422,(R Z4902 u124 124),Z1422,Z1422⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5674 u102 102),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3003,Z7377,Z3003,Z3003⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4200,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6064,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3263,(R (R Z7673 u24 24) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3581,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,(R Z4596 u102 102),Z1102,Z1102⟩,⟨(R Z1868 u99 99),Z5233,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2661,(R Z6500 u99 99),Z2661,Z2661⟩⟩,⟨⟨Z306,Z3813,Z306,Z306⟩,⟨Z1348,(R Z4796 u124 124),Z1348,Z1348⟩,⟨Z2177,Z5426,Z2177,Z2177⟩,⟨Z2835,Z6949,Z2835,Z2835⟩⟩,⟨⟨Z531,(R (R Z4068 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1470 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z5785,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,(R (R Z7509 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z927,Z4248,Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5006 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6192,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,(R Z7742 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨(R Z1145 u88 88),(R Z4682 u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1947,Z5309,Z1947,Z1947⟩,⟨(R u113 Z2714 113),(R Z6574 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3864,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1375,Z4825,Z1375,Z1375⟩,⟨Z2205,Z5499,Z2205,Z2205⟩,⟨(R u49 Z2895 49),(R Z7086 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4087 u12 12) u76 76) u102 102),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z5853,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3072,(R (R Z7574 u24 24) u88 88),Z3072,Z3072⟩⟩,⟨⟨Z972,Z4326,Z972,Z972⟩,⟨Z1712,(R (R (R Z5024 u12 12) u76 76) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6286,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z985,Z4346,Z985,Z985⟩,⟨Z1752,(R (R Z5036 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u49 Z2532 49),Z6360,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3645,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1164,Z4694,Z1164,Z1164⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z5324 u124 124),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2737,(R Z6594 u99 99),Z2737,Z2737⟩⟩,⟨⟨(R u103 Z346 103),Z3875,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1383,Z4836,Z1383,Z1383⟩,⟨Z2222,Z5525,Z2222,Z2222⟩,⟨(R u113 Z2934 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4097 u12 12) u76 76),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),(R Z5863 u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3078 u64 64),(R Z7605 u104 104),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1017,(R Z4458 u124 124),Z1017,Z1017⟩,⟨Z1820,(R (R Z5052 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2579 49),Z6426,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R Z4734 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2052 u39 39),Z5362,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2782,(R (R Z6794 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3976 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,(R (R Z4873 u102 102) u124 124),Z1408,Z1408⟩,⟨Z2256,Z5611,Z2256,Z2256⟩,⟨Z2989,Z7310,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4113 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6024,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u128 Z3197 128),(R (R (R Z7654 u24 24) u88 88) u99 99),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3510,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z4546,Z1042,Z1042⟩,⟨Z1836,Z5218,Z1836,Z1836⟩,⟨Z2639,(R (R Z6470 u24 24) u88 88),Z2639,Z2639⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨Z1327,Z4771,Z1327,Z1327⟩,⟨Z2152,(R Z5405 u124 124),Z2152,Z2152⟩,⟨Z2820,(R Z6849 u99 99),Z2820,Z2820⟩⟩,⟨⟨Z495,(R (R Z4056 u12 12) u76 76),Z495,Z495⟩,⟨(R Z1437 u12 12),(R (R Z4924 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2303 45),Z5696,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3012,Z7495,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4216,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),(R (R (R Z4993 u12 12) u76 76) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6080,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3299 128),(R (R Z7683 u24 24) u88 88),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1118 u24 24),(R (R Z4611 u102 102) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5253,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2673,(R Z6534 u99 99),Z2673,Z2673⟩⟩,⟨⟨(R Z323 u39 39),Z3829,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1355,(R Z4810 u124 124),Z1355,Z1355⟩,⟨Z2184,Z5444,Z2184,Z2184⟩,⟨Z2852,(R (R Z6971 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z550,(R (R Z4074 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4941 u12 12) u76 76),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2325 109),(R Z5802 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3049 u124 124),(R Z7532 u99 99),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z936,Z4270,Z936,Z936⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5011 u12 12) u76 76),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2516 113),Z6240,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,(R (R Z7770 u99 99) u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,Z4364,Z991,Z991⟩,⟨(R Z1760 u102 102),(R (R Z5040 u12 12) u76 76),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2552 113),Z6392,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z177,Z3654,Z177,Z177⟩,⟨(R Z1172 u24 24),(R Z4712 u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5329,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2748,(R Z6606 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z357,Z3879,Z357,Z357⟩,⟨Z1392,Z4842,Z1392,Z1392⟩,⟨Z2238,Z5530,Z2238,Z2238⟩,⟨Z2947,(R (R Z7203 u24 24) u88 88),Z2947,Z2947⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4101 u12 12) u76 76),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1504 29),(R (R (R Z4963 u12 12) u76 76) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2385 45),Z5980,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7636 u24 24) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z35,Z35⟩,⟨Z1024,Z4476,Z1024,Z1024⟩,⟨Z1824,(R (R Z5056 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u49 Z2589 49),Z6440,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3726,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R (R Z4738 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z5378,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2786 u102 102),(R (R Z6819 u24 24) u88 88),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3996,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z4887,Z1412,Z1412⟩,⟨Z2269,(R Z5640 u124 124),Z2269,Z2269⟩,⟨(R Z2993 u124 124),(R Z7323 u99 99),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z4117 u12 12) u76 76),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u29 Z1555 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2440,Z6040,Z2440,Z2440⟩,⟨Z3211,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3534,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z4575,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,Z5222,Z1858,Z1858⟩,⟨Z2648,(R (R Z6478 u24 24) u88 88),Z2648,Z2648⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3769,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1341,Z4782,Z1341,Z1341⟩,⟨Z2165,(R Z5409 u124 124),Z2165,Z2165⟩,⟨(R u103 Z2827 103),(R (R Z6889 u24 24) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4061 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1450,(R (R (R Z4928 u12 12) u76 76) u102 102),Z1450,Z1450⟩,⟨(R u109 Z2313 109),Z5701,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3023,(R (R Z7502 u24 24) u88 88),Z3023,Z3023⟩⟩,⟨⟨Z907,Z4232,Z907,Z907⟩,⟨(R u93 Z1593 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2499 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u128 Z3306 128),(R Z7706 u104 104),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1128,(R Z4619 u102 102),Z1128,Z1128⟩,⟨Z1934,(R Z5283 u102 102),Z1934,Z1934⟩,⟨(R Z2678 u124 124),Z6542,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z3849,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1359,Z4814,Z1359,Z1359⟩,⟨Z2188,Z5468,Z2188,Z2188⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6977 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z556,(R (R Z4079 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1487 93),(R (R Z4946 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R Z5810 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3056,Z7555,Z3056,Z3056⟩⟩,⟨⟨Z959,Z4296,Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5016 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2520 113),Z6252,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3331,(R Z7806 u104 104),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,(R Z4388 u102 102),Z998,Z998⟩,⟨Z1773,(R (R (R Z5044 u12 12) u76 76) u124 124),Z1773,Z1773⟩,⟨(R u113 Z2556 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z186,Z3677,Z186,Z186⟩,⟨Z1193,Z4720,Z1193,Z1193⟩,⟨Z2043,Z5339,Z2043,Z2043⟩,⟨Z2754,Z6648,Z2754,Z2754⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3883,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1396,(R Z4859 u102 102),Z1396,Z1396⟩,⟨Z2242,Z5567,Z2242,Z2242⟩,⟨Z2959,(R (R Z7231 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4105 u12 12) u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z4967 u12 12) u76 76),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2398 45),Z5990,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7640 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R Z4502 u124 124),Z1031,Z1031⟩,⟨Z1828,Z5204,Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3737,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1299 93),(R (R (R Z4742 u12 12) u76 76) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),(R Z5383 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2796,(R (R Z6823 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨Z455,Z4026,Z455,Z455⟩,⟨Z1417,(R Z4898 u124 124),Z1417,Z1417⟩,⟨(R (R Z2291 u76 76) u124 124),Z5665,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2997,(R (R Z7341 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z830,Z4190,Z830,Z830⟩,⟨(R u29 Z1565 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6054 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z7669 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,Z4588,Z1091,Z1091⟩,⟨(R (R Z1865 u99 99) u104 104),Z5230,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2653,(R (R Z6486 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3794,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1345,Z4789,Z1345,Z1345⟩,⟨Z2174,(R Z5416 u124 124),Z2174,Z2174⟩,⟨Z2831,Z6946,Z2831,Z2831⟩⟩,⟨⟨Z524,(R (R Z4065 u12 12) u76 76),Z524,Z524⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z4933 u12 12) u76 76),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2317 109),(R Z5776 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3041,(R (R Z7506 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z923,(R Z4242 u124 124),Z923,Z923⟩,⟨Z1606,(R (R Z5002 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6184,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R Z7734 u99 99),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z4666,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z5303,Z1943,Z1943⟩,⟨Z2705,Z6564,Z2705,Z2705⟩⟩,⟨⟨(R u103 Z335 103),Z3857,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1369,Z4822,Z1369,Z1369⟩,⟨Z2197,(R Z5476 u102 102),Z2197,Z2197⟩,⟨(R u128 Z2871 128),Z7082,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4084 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z4950 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z5816 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3066,(R (R Z7571 u24 24) u88 88),Z3066,Z3066⟩⟩,⟨⟨Z969,Z4310,Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5020 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6264 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3430,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z4420,Z1005,Z1005⟩,⟨Z1789,(R (R (R Z5048 u12 12) u76 76) u124 124),Z1789,Z1789⟩,⟨Z2575,(R Z6416 u99 99),Z2575,Z2575⟩⟩,⟨⟨(R Z192 u76 76),Z3708,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1198 u88 88),(R Z4728 u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2047,Z5353,Z2047,Z2047⟩,⟨Z2773,(R (R Z6719 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z3899 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1403,Z4866,Z1403,Z1403⟩,⟨Z2248,Z5580,Z2248,Z2248⟩,⟨Z2970,(R (R Z7257 u99 99) u104 104),Z2970,Z2970⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1528 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R Z6000 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3182 u64 64),(R (R Z7645 u24 24) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),Z4512,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1832,Z5208,Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,Z3758,Z263,Z263⟩,⟨Z1317,(R (R Z4747 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u109 Z2128 109),(R Z5388 u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2816 103),(R Z6840 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u14 Z476 14),Z4044,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1424,Z4903,Z1424,Z1424⟩,⟨(R u45 Z2297 45),(R Z5675 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3005,(R (R Z7489 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4206,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2468 80),(R Z6066 u99 99),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u128 Z3292 128),(R (R Z7674 u24 24) u88 88),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1112,(R Z4598 u102 102),Z1112,Z1112⟩,⟨(R (R Z1869 u99 99) u104 104),Z5234,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2664,(R Z6504 u104 104),Z2664,Z2664⟩⟩,⟨⟨Z308,Z3821,Z308,Z308⟩,⟨Z1349,Z4798,Z1349,Z1349⟩,⟨Z2178,Z5429,Z2178,Z2178⟩,⟨Z2840,(R Z6950 u99 99),Z2840,Z2840⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4069 u12 12) u76 76),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1472 29),(R (R Z4937 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R Z5786 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3045,(R (R Z7510 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z928,Z4250,Z928,Z928⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5007 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6200 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,(R Z7745 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z160,Z3639,Z160,Z160⟩,⟨Z1146,(R Z4684 u124 124),Z1146,Z1146⟩,⟨Z1948,(R Z5311 u124 124),Z1948,Z1948⟩,⟨(R u113 Z2719 113),(R Z6576 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3866,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1376,Z4826,Z1376,Z1376⟩,⟨Z2209,Z5502,Z2209,Z2209⟩,⟨(R u49 Z2907 49),Z7088,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z564,(R (R (R Z4088 u12 12) u76 76) u102 102),Z564,Z564⟩,⟨(R u93 Z1495 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5857 u124 124),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3073 u64 64),(R (R Z7575 u24 24) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z979,Z4332,Z979,Z979⟩,⟨Z1723,(R (R (R Z5025 u12 12) u76 76) u102 102),Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6288,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3384,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z986,Z4356,Z986,Z986⟩,⟨Z1753,(R (R Z5037 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u113 Z2549 113),(R Z6366 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3647,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1167,Z4696,Z1167,Z1167⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5325,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2742,(R Z6596 u99 99),Z2742,Z2742⟩⟩,⟨⟨Z347,Z3876,Z347,Z347⟩,⟨Z1386,Z4837,Z1386,Z1386⟩,⟨Z2225,Z5526,Z2225,Z2225⟩,⟨(R u113 Z2939 113),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4098 u12 12) u76 76),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5865,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3105,(R (R Z7633 u24 24) u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R Z4459 u124 124),Z1018,Z1018⟩,⟨Z1821,(R (R Z5053 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z6432,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1261 29),(R (R Z4735 u12 12) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2053 u39 39),(R Z5373 u102 102),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2783 u102 102),(R (R Z6806 u24 24) u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3984,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1409,(R Z4875 u102 102),Z1409,Z1409⟩,⟨Z2259,(R Z5614 u124 124),Z2259,Z2259⟩,⟨Z2990,(R Z7311 u99 99),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4114 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1552 u78 78),(R (R Z4977 u12 12) u76 76),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6034,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u128 Z3198 128),(R (R (R Z7660 u24 24) u88 88) u104 104),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R Z4556 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R Z5219 u124 124),Z1837,Z1837⟩,⟨Z2645,(R (R Z6472 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨Z276,Z3763,Z276,Z276⟩,⟨Z1330,Z4772,Z1330,Z1330⟩,⟨Z2156,Z5406,Z2156,Z2156⟩,⟨(R u103 Z2821 103),(R Z6856 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z505,(R (R Z4058 u12 12) u76 76),Z505,Z505⟩,⟨Z1440,(R (R Z4925 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u45 Z2304 45),Z5697,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3018,Z7498,Z3018,Z3018⟩⟩,⟨⟨Z883,(R Z4219 u102 102),Z883,Z883⟩,⟨(R u93 Z1590 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6096,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3300 128),(R Z7689 u104 104),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),(R (R Z4612 u102 102) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5270,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2675 u124 124),(R Z6536 u99 99),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z324 u39 39),Z3830,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1356,Z4811,Z1356,Z1356⟩,⟨Z2185,Z5452,Z2185,Z2185⟩,⟨(R Z2861 u64 64),(R (R (R Z6974 u24 24) u88 88) u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z551,(R (R Z4075 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1484 93),(R (R Z4942 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R Z5803 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3050 u124 124),(R Z7533 u99 99),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z941,Z4274,Z941,Z941⟩,⟨(R u128 Z1645 128),(R (R (R Z5012 u12 12) u76 76) u102 102),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2517 113),Z6244,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3326,(R Z7776 u99 99),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z4366,Z992,Z992⟩,⟨(R Z1761 u102 102),(R (R Z5041 u12 12) u76 76),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2553 113),Z6396,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z179,Z3656,Z179,Z179⟩,⟨Z1187,Z4715,Z1187,Z1187⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5331 u102 102),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2749,(R Z6616 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨Z1393,Z4845,Z1393,Z1393⟩,⟨(R Z2239 u99 99),Z5531,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2950,Z7213,Z2950,Z2950⟩⟩,⟨⟨Z724,(R (R Z4102 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1505 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),(R (R Z5982 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7637 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z4490,Z1025,Z1025⟩,⟨Z1825,Z5195,Z1825,Z1825⟩,⟨(R u49 Z2590 49),Z6444,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z3729,Z244,Z244⟩,⟨(R u93 Z1287 93),(R (R Z4739 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2095 45),(R Z5379 u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2787,(R (R (R Z6820 u24 24) u88 88) u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,Z4888,Z1413,Z1413⟩,⟨Z2270,Z5642,Z2270,Z2270⟩,⟨(R Z2994 u124 124),(R (R Z7332 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4118 u12 12) u76 76),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2446,Z6047,Z2446,Z2446⟩,⟨(R Z3232 u64 64),(R (R (R Z7664 u24 24) u88 88) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z4576,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,Z5223,Z1859,Z1859⟩,⟨Z2649,(R (R Z6480 u24 24) u88 88),Z2649,Z2649⟩⟩,⟨⟨(R Z296 u102 102),Z3773,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1342,Z4784,Z1342,Z1342⟩,⟨Z2166,Z5410,Z2166,Z2166⟩,⟨Z2828,Z6903,Z2828,Z2828⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4062 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4930 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),(R Z5723 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3024,(R (R (R Z7503 u24 24) u88 88) u99 99),Z3024,Z3024⟩⟩,⟨⟨Z920,Z4236,Z920,Z920⟩,⟨(R u93 Z1594 93),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3310 128),(R Z7707 u104 104),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,(R Z4620 u102 102),Z1131,Z1131⟩,⟨Z1936,(R Z5284 u102 102),Z1936,Z1936⟩,⟨(R Z2679 u124 124),Z6544,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z331,Z3850,Z331,Z331⟩,⟨Z1360,Z4816,Z1360,Z1360⟩,⟨Z2189,(R Z5470 u124 124),Z2189,Z2189⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6979 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4080 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1488 93),(R (R Z4947 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R (R Z5811 u102 102) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3060,Z7564,Z3060,Z3060⟩⟩,⟨⟨Z960,(R Z4302 u124 124),Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5017 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6256,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z4404,Z999,Z999⟩,⟨(R Z1786 u39 39),(R (R Z5045 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),Z6408,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3689,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1195 u88 88),(R Z4722 u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2044,Z5342,Z2044,Z2044⟩,⟨Z2757,Z6656,Z2757,Z2757⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3884,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1400,Z4861,Z1400,Z1400⟩,⟨Z2243,(R Z5574 u124 124),Z2243,Z2243⟩,⟨Z2961,(R (R Z7233 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4106 u12 12) u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z5992,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3158,(R (R Z7641 u24 24) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1035,(R Z4504 u124 124),Z1035,Z1035⟩,⟨Z1829,(R Z5205 u124 124),Z1829,Z1829⟩,⟨(R u113 Z2605 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3739,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1304,(R (R Z4744 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u109 Z2116 109),(R Z5385 u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2802,(R (R Z6825 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,⟨Z1418,Z4900,Z1418,Z1418⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z5669 u124 124),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),Z7351,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4194,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6056 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3237,(R (R Z7670 u24 24) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z87,Z3572,Z87,Z87⟩,⟨Z1095,(R Z4594 u102 102),Z1095,Z1095⟩,⟨(R (R Z1866 u99 99) u104 104),Z5231,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2654,(R (R Z6488 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨Z1346,(R Z4790 u102 102),Z1346,Z1346⟩,⟨Z2175,Z5417,Z2175,Z2175⟩,⟨(R u103 Z2832 103),(R (R Z6947 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z525,(R (R Z4066 u12 12) u76 76),Z525,Z525⟩,⟨(R u29 Z1468 29),(R (R (R Z4934 u12 12) u76 76) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z5779,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,(R (R Z7507 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z924,(R Z4244 u124 124),Z924,Z924⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5003 u12 12) u76 76) u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2509 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 (R Z3315 u124 124) 128),(R Z7735 u99 99),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z4679,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,(R Z5304 u124 124),Z1945,Z1945⟩,⟨(R u113 Z2708 113),(R (R Z6570 u99 99) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3860,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1370,(R Z4823 u124 124),Z1370,Z1370⟩,⟨Z2198,(R Z5479 u102 102),Z2198,Z2198⟩,⟨(R u128 Z2877 128),(R (R Z7083 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4085 u12 12) u76 76) u102 102),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z4951 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),Z5843,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3067,(R (R Z7572 u24 24) u88 88),Z3067,Z3067⟩⟩,⟨⟨Z970,Z4318,Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5022 u12 12) u76 76) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6268,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,Z4442,Z1009,Z1009⟩,⟨(R Z1791 u39 39),(R (R Z5049 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),(R Z6418 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3710,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1199 u88 88),Z4730,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2048,(R Z5354 u102 102),Z2048,Z2048⟩,⟨Z2775,(R (R Z6736 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z3973 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1404,Z4867,Z1404,Z1404⟩,⟨Z2250,Z5588,Z2250,Z2250⟩,⟨Z2978,(R Z7262 u99 99),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4110 u12 12) u76 76) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1530 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6004,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3183,(R (R Z7646 u24 24) u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1039,Z4516,Z1039,Z1039⟩,⟨Z1833,Z5210,Z1833,Z1833⟩,⟨(R Z2626 u99 99),(R (R (R Z6464 u24 24) u88 88) u104 104),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u14 Z265 14),Z3759,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1321,(R (R (R Z4748 u12 12) u76 76) u124 124),Z1321,Z1321⟩,⟨Z2136,(R Z5389 u102 102),Z2136,Z2136⟩,⟨Z2817,Z6841,Z2817,Z2817⟩⟩,⟨⟨(R u14 Z477 14),Z4046,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1426,(R (R Z4921 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u45 Z2299 45),(R Z5676 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3006,Z7490,Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4208,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6070 u104 104),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3293 128),(R (R Z7675 u24 24) u88 88),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R Z4599 u102 102),Z1114,Z1114⟩,⟨(R Z1870 u104 104),Z5237,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2666,Z6508,Z2666,Z2666⟩⟩,⟨⟨Z314,Z3823,Z314,Z314⟩,⟨Z1352,Z4799,Z1352,Z1352⟩,⟨Z2181,(R Z5434 u102 102),Z2181,Z2181⟩,⟨Z2841,Z6952,Z2841,Z2841⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4070 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1474 29),(R (R Z4938 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R Z5787 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3046 u124 124),(R Z7522 u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z932,Z4252,Z932,Z932⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5008 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6204 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,Z7748,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3641,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1147 u88 88),Z4686,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1950,Z5312,Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R Z6578 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨Z1380,(R Z4829 u102 102),Z1380,Z1380⟩,⟨Z2210,(R Z5506 u124 124),Z2210,Z2210⟩,⟨(R u113 Z2921 113),Z7092,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4094 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5859,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3074 u64 64),(R (R Z7576 u24 24) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z980,(R Z4334 u102 102),Z980,Z980⟩,⟨Z1734,(R (R (R (R Z5026 u12 12) u76 76) u102 102) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2529 49),Z6352,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z988,(R Z4359 u124 124),Z988,Z988⟩,⟨Z1754,(R (R Z5038 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z6368 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z173,Z3649,Z173,Z173⟩,⟨(R Z1169 u24 24),Z4708,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5326,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2743,(R Z6602 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z353,Z3877,Z353,Z353⟩,⟨Z1388,Z4839,Z1388,Z1388⟩,⟨(R Z2236 u99 99),Z5527,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2942,(R (R Z7111 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4099 u12 12) u76 76),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R Z5867 u124 124),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7634 u24 24) u88 88) u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z4462,Z1019,Z1019⟩,⟨Z1822,(R (R (R Z5054 u12 12) u76 76) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z6434,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1278,(R (R Z4736 u12 12) u76 76),Z1278,Z1278⟩,⟨(R Z2055 u39 39),Z5376,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2784 u102 102),(R Z6809 u99 99),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3986,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,Z4885,Z1410,Z1410⟩,⟨Z2263,Z5616,Z2263,Z2263⟩,⟨Z2991,Z7318,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4115 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1553,(R (R Z4978 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z6036,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3199 128),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1057 29),Z4562,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1838,Z5220,Z1838,Z1838⟩,⟨Z2646,(R (R Z6474 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨Z285,Z3764,Z285,Z285⟩,⟨Z1335,Z4777,Z1335,Z1335⟩,⟨Z2157,Z5407,Z2157,Z2157⟩,⟨Z2822,(R Z6857 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4059 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1441,(R (R Z4926 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u45 Z2306 45),Z5698,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3021,Z7499,Z3021,Z3021⟩⟩,⟨⟨Z894,(R Z4220 u102 102),Z894,Z894⟩,⟨(R u93 Z1591 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z6104,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 Z3304 128),(R (R Z7697 u99 99) u104 104),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1121 u24 24),(R Z4615 u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1927,(R Z5274 u124 124),Z1927,Z1927⟩,⟨(R Z2676 u124 124),(R Z6538 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z325 u39 39),Z3832,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1357,Z4812,Z1357,Z1357⟩,⟨Z2186,Z5453,Z2186,Z2186⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6975 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z554,(R (R Z4077 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1485 93),(R (R (R Z4943 u12 12) u76 76) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R (R Z5804 u102 102) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3051,Z7546,Z3051,Z3051⟩⟩,⟨⟨Z953,(R Z4280 u102 102),Z953,Z953⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5014 u12 12) u76 76),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2518 113),(R (R Z6246 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,(R Z7797 u104 104),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,Z4384,Z993,Z993⟩,⟨Z1762,(R (R Z5042 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u113 Z2554 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z180,Z3672,Z180,Z180⟩,⟨Z1190,Z4716,Z1190,Z1190⟩,⟨Z2041,(R Z5337 u124 124),Z2041,Z2041⟩,⟨Z2750,(R Z6620 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z366,Z3881,Z366,Z366⟩,⟨Z1394,Z4847,Z1394,Z1394⟩,⟨(R Z2240 u99 99),(R Z5553 u102 102),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2953,(R Z7219 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4103 u12 12) u76 76),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z4965 u12 12) u76 76),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2394 45),(R (R Z5984 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7638 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,Z4492,Z1029,Z1029⟩,⟨Z1826,Z5196,Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R (R Z6450 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u93 Z1292 93),(R (R Z4740 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2096 45),Z5380,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2791,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z441 65),(R Z4015 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R Z4891 u124 124),Z1414,Z1414⟩,⟨Z2273,(R Z5647 u124 124),Z2273,Z2273⟩,⟨(R Z2995 u124 124),(R (R (R Z7335 u24 24) u88 88) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4119 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z4982 u12 12) u76 76) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2456 u64 64),Z6050,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3233 u64 64),(R (R (R Z7665 u24 24) u88 88) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R Z4578 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5225,Z1860,Z1860⟩,⟨Z2651,(R (R Z6482 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3774,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1343,Z4785,Z1343,Z1343⟩,⟨Z2170,Z5411,Z2170,Z2170⟩,⟨(R u103 Z2829 103),(R (R Z6905 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4063 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z4931 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2315 109),(R Z5757 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z921,Z4239,Z921,Z921⟩,⟨(R u93 Z1595 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z6172,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7710 u104 104),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,Z4659,Z1139,Z1139⟩,⟨Z1937,Z5293,Z1937,Z1937⟩,⟨(R Z2680 u124 124),Z6546,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 Z333 103),Z3854,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1364,(R Z4817 u102 102),Z1364,Z1364⟩,⟨Z2192,Z5471,Z2192,Z2192⟩,⟨Z2867,(R (R Z6980 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z558,(R (R Z4082 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1489 93),(R (R Z4948 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R Z5812 u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3061,(R (R Z7567 u24 24) u88 88),Z3061,Z3061⟩⟩,⟨⟨Z967,Z4306,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R Z6258 u99 99),Z2522,Z2522⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3424,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R Z4411 u124 124),Z1003,Z1003⟩,⟨(R Z1787 u39 39),(R (R Z5046 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),Z6412,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3690,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1196 u88 88),(R Z4724 u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2045,(R Z5343 u102 102),Z2045,Z2045⟩,⟨Z2764,Z6668,Z2764,Z2764⟩⟩,⟨⟨Z380,Z3885,Z380,Z380⟩,⟨Z1401,Z4864,Z1401,Z1401⟩,⟨Z2245,Z5576,Z2245,Z2245⟩,⟨Z2962,(R (R Z7235 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4107 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z4969 u12 12) u76 76),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5996 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7643 u24 24) u88 88) u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),Z4506,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1830,Z5206,Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R (R (R Z6458 u24 24) u88 88) u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3741,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1307,(R (R Z4745 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u109 Z2121 109),(R Z5386 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2805,(R (R Z6826 u24 24) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u14 Z465 14),Z4035,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1420,(R Z4901 u124 124),Z1420,Z1420⟩,⟨(R (R Z2293 u76 76) u124 124),Z5670,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2999,(R Z7370 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4196,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z4987 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6062,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 Z3242 128),(R (R Z7671 u24 24) u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨Z1101,(R Z4595 u102 102),Z1101,Z1101⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5232 u124 124),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2660,Z6496,Z2660,Z2660⟩⟩,⟨⟨Z303,Z3801,Z303,Z303⟩,⟨Z1347,Z4795,Z1347,Z1347⟩,⟨Z2176,Z5421,Z2176,Z2176⟩,⟨(R u103 Z2833 103),Z6948,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z530,(R (R Z4067 u12 12) u76 76),Z530,Z530⟩,⟨(R u29 Z1469 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R Z5780 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,(R (R Z7508 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z926,Z4246,Z926,Z926⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5005 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 (R Z3316 u124 124) 128),(R Z7741 u104 104),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z4680,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,Z5306,Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R (R Z6572 u99 99) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z3861,Z340,Z340⟩,⟨Z1374,Z4824,Z1374,Z1374⟩,⟨Z2199,(R Z5480 u102 102),Z2199,Z2199⟩,⟨(R (R Z2889 u88 88) u104 104),Z7084,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4086 u12 12) u76 76) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5846,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3068,(R (R Z7573 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z971,Z4322,Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6284,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1014 u24 24),Z4446,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1818,(R (R Z5050 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2577 49),(R Z6420 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,Z4731,Z1200,Z1200⟩,⟨Z2049,(R Z5360 u124 124),Z2049,Z2049⟩,⟨Z2778,Z6766,Z2778,Z2778⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z3974 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1406,(R Z4869 u102 102),Z1406,Z1406⟩,⟨Z2253,Z5592,Z2253,Z2253⟩,⟨Z2979,Z7275,Z2979,Z2979⟩⟩,⟨⟨Z776,(R (R (R Z4111 u12 12) u76 76) u124 124),Z776,Z776⟩,⟨(R u93 Z1531 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6008,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3195 128),(R (R (R (R Z7652 u24 24) u88 88) u99 99) u104 104),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),(R Z4520 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1834,Z5212,Z1834,Z1834⟩,⟨Z2628,(R (R Z6466 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z266,Z3760,Z266,Z266⟩,⟨Z1322,(R (R Z4749 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2150,Z5398,Z2150,Z2150⟩,⟨Z2818,Z6842,Z2818,Z2818⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4054 u12 12) u76 76),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1428,(R (R Z4922 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u45 Z2300 45),Z5694,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3009,Z7491,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4210,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2474 80),Z6074,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 Z3294 128),(R (R Z7676 u24 24) u88 88),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),(R Z4604 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1871,Z5245,Z1871,Z1871⟩,⟨Z2667,Z6524,Z2667,Z2667⟩⟩,⟨⟨Z317,Z3826,Z317,Z317⟩,⟨Z1353,Z4806,Z1353,Z1353⟩,⟨Z2182,Z5436,Z2182,Z2182⟩,⟨Z2843,Z6953,Z2843,Z2843⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4071 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1476 29),(R (R Z4939 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),(R Z5798 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3047 u124 124),Z7524,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z933,Z4254,Z933,Z933⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5009 u12 12) u76 76) u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z6224,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3321,Z7760,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z164,Z3642,Z164,Z164⟩,⟨Z1148,Z4690,Z1148,Z1148⟩,⟨(R u103 Z2019 103),(R Z5318 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2731,(R Z6584 u99 99),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z344 103),Z3873,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1381,Z4831,Z1381,Z1381⟩,⟨Z2212,Z5508,Z2212,Z2212⟩,⟨(R u113 Z2927 113),Z7093,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4095 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z5860 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3075 u64 64),(R Z7579 u99 99),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z983,(R Z4335 u102 102),Z983,Z983⟩,⟨Z1735,(R (R (R Z5027 u12 12) u76 76) u102 102),Z1735,Z1735⟩,⟨(R u49 Z2530 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35177 ok35177)
